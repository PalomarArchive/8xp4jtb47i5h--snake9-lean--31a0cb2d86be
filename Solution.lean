module

public import Snake9

public section

/-! # Proved solution

The statements of `Challenge.lean`, proved in `Snake9/Proof.lean`. -/

namespace SnakeInBox

/--
The best length found so far for dimension nine is 190.
-/
theorem snake_dim_nine_lower_bound : 190 ≤ LongestSnakeInTheBox 9 :=
  Snake9Proof.snake_dim_nine_lower_bound

/--
The 9-dimensional hypercube contains a snake (an induced path) of length 191. This is the record
of Orland, Fagan, Tarquini, Passaro, Manko, Heyes, Gruen, Butbaia, Tan and Gukov
(arXiv:2607.15270, 2026), which improved Wynn's record of 190 from 2012.
-/
theorem snake_dim_nine_ge_191 : 191 ≤ LongestSnakeInTheBox 9 :=
  Snake9Proof.snake_dim_nine_ge_191

end SnakeInBox
