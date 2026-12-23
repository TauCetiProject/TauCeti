/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Second derivative of a composed square

For `q` twice differentiable at `0`, the second derivative of `w ↦ q (w ^ 2)` at `0` is
`2 * deriv q 0`. This is the second-order chain rule applied to the squaring map, together with
`iteratedDeriv_fun_pow_zero`.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The second derivative of `w ↦ q (w ^ 2)` at `0` is `2 * deriv q 0`, by the second-order chain
rule and `iteratedDeriv_fun_pow_zero`. -/
theorem iteratedDeriv_two_comp_square {q : 𝕜 → 𝕜} (hq : ContDiffAt 𝕜 2 q 0) :
    iteratedDeriv 2 (fun w : 𝕜 => q (w ^ 2)) 0 = 2 * deriv q 0 := by
  have hsq : ContDiffAt 𝕜 2 (fun w : 𝕜 => w ^ 2) 0 := by fun_prop
  have hcomp := iteratedDeriv_comp_two (f := fun w : 𝕜 => w ^ 2) (g := q) (x := 0)
    (by simpa using hq) hsq
  have hderiv_sq : deriv (fun w : 𝕜 => w ^ 2) 0 = 0 := by
    simp
  rw [show (fun w : 𝕜 => q (w ^ 2)) = q ∘ fun w : 𝕜 => w ^ 2 from rfl, hcomp]
  simp [hderiv_sq]
  ring

end TauCeti

end
