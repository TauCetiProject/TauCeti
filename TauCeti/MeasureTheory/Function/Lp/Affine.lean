/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Measure.Haar.Affine

/-!
# Affine changes of variables in `Lᵖ`

Combining the restricted Haar measure bound with `Lp.norm_compOfMapLeSmul_le` controls the
norm of an affine pullback followed by a bounded linear map on the values.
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
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (B : E ≃L[ℝ] E) (b : E) {U V : Set E}
    (hUV : Set.MapsTo (fun x ↦ B x + b) U V)
    {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {T : F →L[𝕜] G} {K : ℝ} (hT : ‖T‖ ≤ K) {u : Lp F p (μ.restrict V)}
    {v : Lp G p (μ.restrict U)} (he : v =ᵐ[μ.restrict U] fun x ↦ T (u (B x + b))) :
    ‖v‖ ≤ K * |(B : E →L[ℝ] E).det| ^ (-1 / p.toReal) * ‖u‖ := by
  have hm := μ.map_restrict_affine_le B b hUV
  have hle := Lp.norm_compOfMapLeSmul_le (𝕜 := 𝕜) (by fun_prop) ENNReal.ofReal_ne_top hm u
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
    Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)] at hle
  rw [mul_assoc]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul ?_).trans
    (mul_le_mul_of_nonneg_left (by simpa [neg_div] using hle) ((norm_nonneg T).trans hT))
  filter_upwards [he, Lp.coeFn_compOfMapLeSmul (𝕜 := 𝕜) (by fun_prop)
    ENNReal.ofReal_ne_top hm u] with x hx hy
  rw [hx, hy]
  exact T.le_of_opNorm_le hT _

end ContinuousLinearEquiv
