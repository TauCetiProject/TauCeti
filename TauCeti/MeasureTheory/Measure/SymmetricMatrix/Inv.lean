/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Inversion

/-!
# Inversion and the change of variables on the positive-definite cone

Matrix inversion is a self-map `TauCeti.symmetricInv` of the symmetric subspace, and an
involution of the positive-definite cone. Its derivative at an invertible `A` is `H ↦ -A⁻¹ H A⁻¹`,
that is, minus the congruence by `A⁻¹`, whose determinant
`Matrix.det_symmetricCongruenceLinearMap` already computes. Hence the absolute Jacobian of
inversion is `|det A| ^ (-(p + 1))`, and `TauCeti.map_symmetricInv_symmetricLebesgue` records the
resulting change of variables: inversion carries `TauCeti.symmetricLebesgue` restricted to the cone
to the same restriction weighted by `(det B) ^ (-(p + 1))`.

The results are the real case of `TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Inversion`,
which treats self-adjoint matrices over `ℝ` and `ℂ` together, in the notation of symmetric
matrices.

This is the change of variables behind the inverse-Wishart density: it reads the density of the
image of a Wishart law under inversion off the density of the law itself.

## Main declarations

* `TauCeti.symmetricInv` — matrix inversion as a self-map of the symmetric subspace.
* `TauCeti.bijOn_symmetricInv` — inversion is a bijection of the positive-definite cone onto
  itself.
* `TauCeti.measurable_symmetricInv` — inversion is measurable.
* `TauCeti.hasFDerivAt_symmetricInv` — its derivative at an invertible matrix is minus the
  congruence by the inverse.
* `TauCeti.abs_det_fderiv_symmetricInv` — the absolute Jacobian of inversion.
* `TauCeti.map_symmetricInv_symmetricLebesgue` — the change of variables on the
  positive-definite cone.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, chapter 2
  (the Jacobian of symmetric inversion and the inverse-Wishart density).
-/

public section

noncomputable section

open MeasureTheory Module

open scoped Matrix ENNReal

namespace TauCeti

variable {p : ℕ}

/-! ### Inversion on the symmetric subspace -/

/-- Matrix inversion as a self-map of the symmetric subspace. Mathlib's totalized inverse is zero
on singular matrices and that value is kept here; on the positive-definite cone, where the
Wishart laws live, the map is an involution. -/
def symmetricInv (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  SelfAdjointMatrix.hermInv A

/-- The underlying matrix of the inverse is the inverse of the underlying matrix. -/
@[simp]
theorem coe_symmetricInv (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    (symmetricInv A : Matrix (Fin p) (Fin p) ℝ) = (A : Matrix (Fin p) (Fin p) ℝ)⁻¹ :=
  SelfAdjointMatrix.coe_hermInv A

/-- Inversion is an involution at an invertible matrix. -/
@[simp]
theorem symmetricInv_symmetricInv {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hA : (A : Matrix (Fin p) (Fin p) ℝ).det ≠ 0) : symmetricInv (symmetricInv A) = A :=
  SelfAdjointMatrix.hermInv_hermInv hA

/-- Inversion is a bijection of the positive-definite cone onto itself: it maps the cone into
itself and is its own inverse there. -/
theorem bijOn_symmetricInv (p : ℕ) :
    Set.BijOn symmetricInv
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosDef}
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  rw [← SelfAdjointMatrix.posCone_def]
  exact SelfAdjointMatrix.bijOn_hermInv

/-! ### Measurability of inversion -/

/-- Inversion is measurable, being a rational expression in the entries: Mathlib's totalized
inverse is `(det A)⁻¹ • adjugate A` everywhere. -/
@[fun_prop]
theorem measurable_symmetricInv : Measurable (symmetricInv (p := p)) :=
  SelfAdjointMatrix.measurable_hermInv

/-! ### The derivative of inversion -/

/-- The derivative of inversion at an invertible symmetric matrix `A` is `H ↦ -A⁻¹ H A⁻¹`, minus
the congruence by `A⁻¹`. -/
theorem hasFDerivAt_symmetricInv {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hA : IsUnit (A : Matrix (Fin p) (Fin p) ℝ).det) :
    HasFDerivAt symmetricInv
      (-(Matrix.symmetricCongruenceLinearMap
        ((A : Matrix (Fin p) (Fin p) ℝ)⁻¹)).toContinuousLinearMap) A := by
  refine (SelfAdjointMatrix.hasFDerivAt_hermInv hA.ne_zero).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ Subtype.ext ?_)
  simp [Matrix.transpose_nonsing_inv, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The absolute Jacobian of inversion at an invertible symmetric matrix `A` is
`|det A| ^ (-(p + 1))`. -/
theorem abs_det_fderiv_symmetricInv {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hA : IsUnit (A : Matrix (Fin p) (Fin p) ℝ).det) :
    |(fderiv ℝ symmetricInv A).det| = |(A : Matrix (Fin p) (Fin p) ℝ).det| ^ (-((p : ℝ) + 1)) := by
  have hexp : -((p : ℝ) + 1) = -(2 * SelfAdjointMatrix.dimDivRank ℝ p) := by
    rw [SelfAdjointMatrix.dimDivRank_def, SelfAdjointMatrix.theta_real]
    ring
  rw [hexp, ← Real.norm_eq_abs (Matrix.det _)]
  exact SelfAdjointMatrix.abs_det_fderiv_hermInv hA.ne_zero

/-! ### The change of variables -/

/-- **The change of variables for inversion on the positive-definite cone.** The pushforward of
`TauCeti.symmetricLebesgue` restricted to the cone under inversion is the same restriction
weighted by `(det B) ^ (-(p + 1))`. This is what turns the Wishart density into the
inverse-Wishart density. -/
theorem map_symmetricInv_symmetricLebesgue (p : ℕ) :
    ((symmetricLebesgue p).restrict
        {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
          (A : Matrix (Fin p) (Fin p) ℝ).PosDef}).map symmetricInv =
      ((symmetricLebesgue p).restrict
        {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
          (A : Matrix (Fin p) (Fin p) ℝ).PosDef}).withDensity
        fun B => ENNReal.ofReal ((B : Matrix (Fin p) (Fin p) ℝ).det ^ (-((p : ℝ) + 1))) := by
  have hexp : -(2 * SelfAdjointMatrix.dimDivRank ℝ p) = -((p : ℝ) + 1) := by
    rw [SelfAdjointMatrix.dimDivRank_def, SelfAdjointMatrix.theta_real]
    ring
  have hg : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ENNReal.ofReal ((B : Matrix (Fin p) (Fin p) ℝ).det ^ (-((p : ℝ) + 1))) :=
    (continuous_subtypeVal.matrix_det.measurable.pow_const _).ennreal_ofReal
  rw [← SelfAdjointMatrix.posCone_def]
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_symmetricInv, lintegral_withDensity_eq_lintegral_mul _ hg hf]
  refine (SelfAdjointMatrix.lintegral_posCone_comp_hermInv (symmetricLebesgue p) f).trans
    (setLIntegral_congr_fun SelfAdjointMatrix.measurableSet_posCone fun A _ ↦ ?_)
  simp only [hexp, SelfAdjointMatrix.hdet_def, RCLike.re_to_real, Pi.mul_apply]

end TauCeti
