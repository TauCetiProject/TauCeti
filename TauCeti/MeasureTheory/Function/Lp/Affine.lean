/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Measure.Haar.Affine
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Affine changes of variables in `Lᵖ`

Combining the restricted Haar measure bound with `eLpNorm_comp_le_of_map_le_smul` controls
affine pullback followed by a bounded linear map on the values for every exponent `p`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearEquiv

/-- If `v x = T (u (B x + b))` almost everywhere on `U` and the affine map takes `U` into `V`,
the `Lᵖ` norm on `U` is bounded by the norm on `V` times the operator and determinant factors.
For `p = ∞` the determinant factor is one. -/
theorem norm_le_of_ae_eq_affine_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (B : E ≃L[ℝ] E) (b : E) {U V : Set E}
    (hUV : Set.MapsTo (fun x ↦ B x + b) U V)
    {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {T : F →L[𝕜] G} {K : ℝ} (hT : ‖T‖ ≤ K) {u : Lp F p (μ.restrict V)}
    {v : Lp G p (μ.restrict U)} (he : v =ᵐ[μ.restrict U] fun x ↦ T (u (B x + b))) :
    ‖v‖ ≤ K * |(B : E →L[ℝ] E).det| ^ (-1 / p.toReal) * ‖u‖ := by
  have hm := μ.map_restrict_affine_le B b hUV
  have hcomp := eLpNorm_comp_le_of_map_le_smul (g := u) (by fun_prop) hm p
  have hK : ‖T‖ₑ ≤ ENNReal.ofReal K := by simpa using ENNReal.ofReal_le_ofReal hT
  have hle := T.eLpNorm_comp_le.trans (mul_le_mul' hK hcomp)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      ENNReal.ofReal_ne_top) (Lp.eLpNorm_ne_top u))) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((norm_nonneg T).trans hT),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
    Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)] at hreal
  rw [Lp.norm_def, eLpNorm_congr_ae he, Lp.norm_def, mul_assoc]
  simpa [neg_div] using hreal

end ContinuousLinearEquiv
