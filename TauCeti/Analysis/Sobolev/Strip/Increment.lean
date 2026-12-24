/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Translation increments of maps on the strip in `W^{1,p}`

Let `u` be a map of class `C²` on the plane, with jet `(u, ∂s u, ∂t u)`
(`TauCeti.StripSobolev.jet`), and suppose that the jet of `∂s u` is in `Lᵖ` of the strip
`ℝ × [0, 1]`, as it is for a Floer cylinder with exponentially decaying derivatives. The map `u`
itself need not be in `Lᵖ`, since it may have nonzero limits at the ends, but the difference of two
of its translates in the `s` direction is in `W^{1,p}`, Lipschitz in the translation:
`‖jet (u(· + a, ·) - u(· + b, ·))‖_p ≤ |a - b| ‖jet (∂s u)‖_p`
(`TauCeti.StripSobolev.eLpNorm_jet_comp_add_sub_comp_add_le`).

This is the `Lᵖ` translation estimate `ContDiff.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply` for
the jet of `u`, because the jet commutes with derivatives, in particular with `∂s`
(`TauCeti.StripSobolev.fderiv_jet_apply`).

## References

* L. C. Evans, *Partial Differential Equations*, §5.8.2, on difference quotients and `W^{1,p}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℝ × ℝ → V}

/-- **The jet commutes with derivatives.** For a map `u` of class `C²` at `z` and a direction `e`,
the derivative at `z` of the jet `(u, ∂s u, ∂t u)` in the direction `e` is the jet of the
directional derivative `∂_e u`. -/
theorem fderiv_jet_apply {z : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u z) (e : ℝ × ℝ) :
    fderiv ℝ (jet u) z e = jet (fun w ↦ fderiv ℝ u w e) z := by
  have hd (a : ℝ × ℝ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w a) z :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have h := ((hu.differentiableAt two_ne_zero).hasFDerivAt.prodMk
    ((hd (1, 0)).hasFDerivAt.prodMk (hd (0, 1)).hasFDerivAt)).fderiv
  have hj : jet u = fun w ↦ (u w, fderiv ℝ u w (1, 0), fderiv ℝ u w (0, 1)) :=
    funext (jet_apply u)
  have hn : minSmoothness ℝ 2 ≤ 2 := by simp [minSmoothness_of_isRCLikeNormedField]
  rw [hj, h, jet_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    fderiv_fderiv_apply_comm hu hn (1, 0) e, fderiv_fderiv_apply_comm hu hn (0, 1) e]

/-- **The `W^{1,p}` translation estimate on the strip.** For a map `u` of class `C²` and
`1 ≤ p ≤ ∞`, the difference of two translates of `u` satisfies
`‖jet (u(· + a, ·) - u(· + b, ·))‖_p ≤ |a - b| ‖jet (∂s u)‖_p` on `ℝ × [0, 1]`. When the jet of
`∂s u` is not in `Lᵖ` the right-hand side is `∞` for `a ≠ b`. -/
theorem eLpNorm_jet_comp_add_sub_comp_add_le (hu : ContDiff ℝ 2 u) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : ℝ) :
    eLpNorm (jet fun z ↦ u (z + (a, 0)) - u (z + (b, 0))) p stripMeasure ≤
      ‖a - b‖ₑ * eLpNorm (jet fun z ↦ fderiv ℝ u z (1, 0)) p stripMeasure := by
  have hud : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hjC : ContDiff ℝ 1 (jet u) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    rw [funext (jet_apply u)]
    exact (hu.of_le one_le_two).prodMk
      ((h1.clm_apply contDiff_const).prodMk (h1.clm_apply contDiff_const))
  -- The jet of the difference is the translate by `b` of an increment of `jet u`.
  have hj : jet (fun z ↦ u (z + (a, 0)) - u (z + (b, 0))) =
      (fun z ↦ jet u (z + (a - b, 0)) - jet u z) ∘ fun z ↦ z + (b, 0) := by
    have h := jet_sub (hud.comp (differentiable_id.add_const (a, 0)))
      (hud.comp (differentiable_id.add_const (b, 0)))
    funext z
    have hab : z + (b, 0) + (a - b, 0) = z + (a, 0) := by ext <;> simp
    rw [Function.comp_apply, hab, ← jet_comp_add, ← jet_comp_add]
    exact congrFun h z
  have hd : (fun z ↦ fderiv ℝ (jet u) z (a - b, 0)) =
      (a - b) • jet fun w ↦ fderiv ℝ u w (1, 0) := by
    funext z
    rw [Pi.smul_apply, ← fderiv_jet_apply hu.contDiffAt (1, 0), ← map_smul]
    simp
  have hc : Continuous fun z ↦ jet u (z + (a - b, 0)) - jet u z :=
    (hjC.continuous.comp (continuous_add_const _)).sub hjC.continuous
  rw [hj, eLpNorm_comp_measurePreserving hc.aestronglyMeasurable (measurePreserving_add_strip b),
    ← eLpNorm_const_smul, ← hd]
  exact hjC.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply hp (a - b, 0)
    (MeasurableSet.univ.prod measurableSet_Icc) fun z hz t _ ↦ ⟨mem_univ _, by simpa using hz.2⟩

end TauCeti.StripSobolev
