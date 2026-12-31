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
functions dominated almost everywhere by a multiple of an affine pullback for every exponent `p`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearEquiv

/-- If `‖v x‖ ≤ K * ‖u (B x + b)‖` almost everywhere on `U` and the affine map takes `U` into `V`,
the `Lᵖ` norm of `v` is bounded by that of `u` times `K` and the determinant factor.
For `p = ∞` the determinant factor is one. -/
theorem norm_le_of_ae_le_mul_affine_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (B : E ≃L[ℝ] E) (b : E) {U V : Set E}
    (hUV : Set.MapsTo (fun x ↦ B x + b) U V)
    {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {K : ℝ} (hK : 0 ≤ K) {u : Lp F p (μ.restrict V)} {v : Lp G p (μ.restrict U)}
    (h : ∀ᵐ x ∂μ.restrict U, ‖v x‖ ≤ K * ‖u (B x + b)‖) :
    ‖v‖ ≤ K * |(B : E →L[ℝ] E).det| ^ (-1 / p.toReal) * ‖u‖ := by
  have hm := μ.map_restrict_affine_le B b hUV
  have hcomp := eLpNorm_comp_le_of_map_le_smul (g := u) (by fun_prop) hm p
  have hle := (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := u ∘ fun x ↦ B x + b)
    (Lp.aestronglyMeasurable v) h p).trans (mul_le_mul' le_rfl hcomp)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      ENNReal.ofReal_ne_top) (Lp.eLpNorm_ne_top u))) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
    Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)] at hreal
  rw [Lp.norm_def, Lp.norm_def, mul_assoc]
  simpa [neg_div] using hreal

end ContinuousLinearEquiv
