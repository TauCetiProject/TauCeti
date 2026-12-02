/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# Frame comass of alternating forms

The seminorm `ContinuousLinearEquiv.frameComass` measures the operator norm of the pullback of a
real `k`-form along a continuous linear equivalence. The identity frame recovers the reference
norm, and a change of frame distorts this seminorm by at most the `k`-th power of its operator norm.
When the reference norm comes from a real inner product, this pulled-back operator norm is
Federer's comass for the transported Euclidean norm. No such identification is asserted for
an arbitrary normed space.

## References

* H. Federer, *Geometric Measure Theory*, §1.8.1 (comass).
-/

public section
noncomputable section

open ContinuousAlternatingMap

namespace ContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

local notation "Form" => E [⋀^Fin k]→L[ℝ] ℝ

/-- The pullback operator norm `φ ↦ ‖φ ∘ A‖` as a seminorm on alternating forms.
If the reference norm is Euclidean and `A` identifies its unit ball with the unit ball of a
new norm, this is Federer's comass for that transported Euclidean norm. For a general normed
space it is only the pulled-back operator norm. -/
def frameComass (A : E ≃L[ℝ] E) : Seminorm ℝ Form :=
  (normSeminorm ℝ Form).comp (compContinuousLinearMapCLM A.toContinuousLinearMap).toLinearMap

@[simp] theorem frameComass_apply (A : E ≃L[ℝ] E) (φ : Form) :
    frameComass A φ = ‖φ.compContinuousLinearMap A.toContinuousLinearMap‖ := (rfl)

/-- The identity frame gives the reference operator-norm seminorm. -/
@[simp] theorem frameComass_refl :
    frameComass (k := k) (ContinuousLinearEquiv.refl ℝ E) = normSeminorm ℝ Form := by
  ext φ
  rw [frameComass_apply, coe_normSeminorm]
  have hφ : φ.compContinuousLinearMap
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap = φ := by
    ext v
    simp [compContinuousLinearMap_apply]
  exact congrArg norm hφ

/-- The operator norm of the change of frame controls its action on the comass of `k`-forms
by its `k`-th power. -/
theorem frameComass_le_mul_of_norm_comp_le (A B : E ≃L[ℝ] E) (φ : Form)
    {c : ℝ} (h : ‖A.symm.toContinuousLinearMap.comp B.toContinuousLinearMap‖ ≤ c) :
    frameComass B φ ≤ c ^ k * frameComass A φ := by
  have heq : φ.compContinuousLinearMap B.toContinuousLinearMap =
      (φ.compContinuousLinearMap A.toContinuousLinearMap).compContinuousLinearMap
        (A.symm.toContinuousLinearMap.comp B.toContinuousLinearMap) := by
    ext v
    simp [compContinuousLinearMap_apply, Function.comp_def]
  rw [frameComass_apply, frameComass_apply, heq, mul_comm]
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  simpa only [Fintype.card_fin] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h k) (norm_nonneg _)

end ContinuousLinearEquiv
