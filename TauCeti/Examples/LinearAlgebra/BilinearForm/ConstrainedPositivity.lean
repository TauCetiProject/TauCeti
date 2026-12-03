/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.ConstrainedPositivity
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski

/-!
# Examples of constrained positivity

Let `E` be a real inner product space of any dimension. The Minkowski form
`B((t, x), (s, y)) = -t s + ⟪x, y⟫` on `ℝ × E` has trivial radical, and it is nonnegative on the
orthogonal complement `0 × E` of the vector `e = (1, 0)`, which has `B e e = -1`. For a unit
vector `x` of `E`, the sign of `B h h` decides the sign of `B` on the kernel of `B h`:

* `h = (1, 0)` has `B h h = -1`, and `B` is positive on the kernel of `B h` away from `0`;
* `h = (1, x)` has `B h h = 0`, and the null vectors of `B` in the kernel of `B h` are the
  multiples of `h`;
* `h = (0, x)` has `B h h = 1`, and `B` is negative at the vector `(1, 0)` of the kernel of `B h`.

For `E = ℝ` this is the form `-a² + b²` on `ℝ²` with `h = (1, 0)`, `(1, 1)` and `(0, 1)`. There
the kernels of `B h` are the lines through `(0, 1)`, `(1, 1)` and `(1, 0)`, and the form is
positive, zero and negative on them.
-/

public section

open LinearMap.BilinForm
open scoped InnerProductSpace

namespace TauCeti.ConstrainedPositivityExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Minkowski form has trivial radical, in every dimension. -/
theorem ker_minkowskiForm : LinearMap.ker (minkowskiForm E) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  have hv' := LinearMap.mem_ker.mp hv
  have h1 : v.1 = 0 := by simpa using congr($hv' (1, 0))
  have h2 : v.2 = 0 := by simpa using congr($hv' (0, v.2))
  exact Prod.ext h1 h2

/-- The Minkowski form is nonnegative on the orthogonal complement `0 × E` of `(1, 0)`. -/
theorem minkowskiForm_apply_self_nonneg {q : ℝ × E} (hq : minkowskiForm E (1, 0) q = 0) :
    0 ≤ minkowskiForm E q q := by
  have hq1 : q.1 = 0 := by simpa using hq
  rw [minkowskiForm_apply_self, hq1]
  positivity

/-- For `h = (1, 0)`, with `B h h = -1`, the Minkowski form is positive on the kernel of `B h`
away from `0`. -/
theorem minkowskiForm_apply_self_pos {f : ℝ × E} (hf : minkowskiForm E (1, 0) f = 0)
    (hf0 : f ≠ 0) : 0 < minkowskiForm E f f := by
  have he : minkowskiForm E (1, 0) (1, 0) < 0 := by simp
  refine lt_of_le_of_ne (apply_self_nonneg_of_apply_eq_zero isSymm_minkowskiForm
    (fun _ ↦ minkowskiForm_apply_self_nonneg) he.le (by simp [ker_minkowskiForm]) hf) ?_
  rw [ne_comm, Ne, apply_self_eq_zero_iff_mem_ker_of_apply_self_neg isSymm_minkowskiForm
    (fun _ ↦ minkowskiForm_apply_self_nonneg) he hf, ker_minkowskiForm]
  exact hf0

/-- For `h = (1, x)` with `‖x‖ = 1`, which has `B h h = 0`, the null vectors of the Minkowski form
in the kernel of `B h` are the multiples of `h`. -/
theorem minkowskiForm_apply_self_eq_zero_iff {x : E} (hx : ‖x‖ = 1) {f : ℝ × E}
    (hf : minkowskiForm E (1, x) f = 0) :
    minkowskiForm E f f = 0 ↔ f ∈ ℝ ∙ ((1, x) : ℝ × E) := by
  have hh : minkowskiForm E (1, x) (1, x) = 0 := by simp [hx]
  rw [apply_self_eq_zero_iff_mem_ker_sup_span_of_apply_self_eq_zero isSymm_minkowskiForm
    (fun _ ↦ minkowskiForm_apply_self_nonneg) hh (by simp [ker_minkowskiForm]) hf,
    ker_minkowskiForm, bot_sup_eq]

/-- For `h = (0, x)` with `‖x‖ = 1`, which has `B h h = 1`, the Minkowski form takes a negative
value on the kernel of `B h`. -/
theorem exists_minkowskiForm_apply_self_neg {x : E} (hx : ‖x‖ = 1) :
    ∃ f, minkowskiForm E (0, x) f = 0 ∧ minkowskiForm E f f < 0 :=
  exists_apply_eq_zero_and_apply_self_neg isSymm_minkowskiForm (e := (1, 0)) (by simp)
    (by simp [hx])

end TauCeti.ConstrainedPositivityExamples
