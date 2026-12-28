/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Inversion

/-!
# Inversion and the change of variables on the positive-definite cone

Matrix inversion `TauCeti.SelfAdjointMatrix.hermInv` is an involution of the cone
`TauCeti.SelfAdjointMatrix.posCone ℝ p` of positive-definite real symmetric matrices, with
absolute Jacobian `|det A| ^ (-(p + 1))` (`TauCeti.SelfAdjointMatrix.abs_det_fderiv_hermInv` at
`𝕜 = ℝ`). This file records the resulting change of variables for the coordinate Lebesgue measure
`TauCeti.symmetricLebesgue`: inversion carries its restriction to the cone to the same restriction
weighted by `(det B) ^ (-(p + 1))`.

This is the change of variables behind the inverse-Wishart density: it reads the density of the
image of a Wishart law under inversion off the density of the law itself.

## Main declarations

* `TauCeti.map_hermInv_symmetricLebesgue` — the change of variables on the positive-definite
  cone.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, chapter 2
  (the Jacobian of symmetric inversion and the inverse-Wishart density).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

/-- **The change of variables for inversion on the positive-definite cone.** The pushforward of
`TauCeti.symmetricLebesgue` restricted to the cone under inversion is the same restriction
weighted by `(det B) ^ (-(p + 1))`. This is what turns the Wishart density into the
inverse-Wishart density. -/
theorem map_hermInv_symmetricLebesgue (p : ℕ) :
    ((symmetricLebesgue p).restrict (SelfAdjointMatrix.posCone ℝ p)).map
        SelfAdjointMatrix.hermInv =
      ((symmetricLebesgue p).restrict (SelfAdjointMatrix.posCone ℝ p)).withDensity
        fun B ↦ ENNReal.ofReal ((B : Matrix (Fin p) (Fin p) ℝ).det ^ (-((p : ℝ) + 1))) := by
  have hg : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ENNReal.ofReal ((B : Matrix (Fin p) (Fin p) ℝ).det ^ (-((p : ℝ) + 1))) :=
    (continuous_subtypeVal.matrix_det.measurable.pow_const _).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf SelfAdjointMatrix.measurable_hermInv,
    lintegral_withDensity_eq_lintegral_mul _ hg hf]
  refine (SelfAdjointMatrix.lintegral_posCone_comp_hermInv (symmetricLebesgue p) f).trans
    (setLIntegral_congr_fun SelfAdjointMatrix.measurableSet_posCone fun A _ ↦ ?_)
  have hexp : 2 * SelfAdjointMatrix.dimDivRank ℝ p = p + 1 := by
    rw [SelfAdjointMatrix.dimDivRank_real]
    ring
  simp only [hexp, SelfAdjointMatrix.hdet_def,
    RCLike.re_to_real, Pi.mul_apply]

end TauCeti
