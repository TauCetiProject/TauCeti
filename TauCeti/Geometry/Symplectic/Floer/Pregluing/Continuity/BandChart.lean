/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart
import TauCeti.Analysis.Sobolev.Strip.Increment

/-!
# Continuity of pre-glued maps in the gluing parameter, along a conformal band chart

Let `U` be an open subset of the plane with a conformal weight `ρ`, and let `Φ` be a conformal band
chart of `U` (`TauCeti.ConformalBandChart`) that is the chart of a cylindrical end
(`TauCeti.Floer.IsEndChart`). A cylinder `v` is glued into this end of a map `u` on `U`, through a
loop `x`: the pre-glued maps `w_R = TauCeti.Floer.preglueEndChart Φ.chart e x u v R` are, beyond the
height `R + 1` of the end, the translates `v(s - 2R, t)`. They need not lie in the Sobolev space
`W^{1,p}_0(U)`, but their differences do, and they depend continuously on `R` in its norm. This file
proves the part of that statement which concerns the end: the `Lᵖ(U, ρ ds dt)` norms, beyond the
height `R₀ + 2`, of the orthonormal jets of `w_R - w_{R₀}` tend to zero as `R → R₀`
(`TauCeti.ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_preglueEndChart_sub`).

Beyond that height both maps are translates of `v`, and the translation estimate on the strip
(`TauCeti.StripSobolev.eLpNorm_jet_comp_add_sub_comp_add_le`) bounds the norm by a multiple of
`|R - R₀|`. On the rest of the surface, whose part in the end is compact, `w_R → w_{R₀}` in `C¹`
locally uniformly. The pair of pants and the PSS planes are the surfaces to which this is applied.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory
open TauCeti.StripSobolev TauCeti.Floer
open TauCeti.ConformalSobolev (IsWeight orthonormalJet areaMeasure)
open scoped ENNReal

namespace TauCeti.ConformalBandChart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (ℝ × ℝ)}
  (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ} {e : ℝ × ℝ → ℝ × ℝ} {E : Set (ℝ × ℝ)}
  {x : ℝ → V} {u v : ℝ × ℝ → V} {R₀ M : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **On the glued end, the orthonormal jets of `w_R - w_{R₀}` tend to zero as `R → R₀`.** Let `Φ`
be a conformal band chart of `U` for the weight `ρ`, whose chart is that of a cylindrical end, and
let `w_R = preglueEndChart Φ.chart e x u v R`, for a loop `x` and a `C²` map `v`, both of period one
in `t`, with the jet of `∂s v` in `Lᵖ` of the strip. Let `R₀ > 0`, and let `E` be a measurable set
whose points read in `Φ` are those beyond the height `R₀ + 2`, where `Φ` lands in `U` and the
conformal factor `r √ρ` read in `Φ` lies between `1` and `M`. If the differences `w_R - w_{R₀}` are
`C¹` on `U` for `R` near `R₀`, then for `1 ≤ p < ∞` the `Lᵖ(U, ρ ds dt)` norms on `E` of their
orthonormal jets tend to zero as `R → R₀`. -/
theorem tendsto_eLpNorm_indicator_orthonormalJet_preglueEndChart_sub (hρ : IsWeight U ρ)
    (hp : p ≠ ∞) (hΦ : IsEndChart Φ.chart e) (hEm : MeasurableSet E)
    (hE : ∀ ζ, Φ.chart ζ ∈ E ↔ R₀ + 2 < ζ.1) (hΦU : ∀ ζ : ℝ × ℝ, R₀ + 2 < ζ.1 → Φ.chart ζ ∈ U)
    (hc : ∀ ζ : ℝ × ℝ, R₀ + 2 < ζ.1 →
      1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)) ∧ Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
    (hx : Periodic x 1) (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hj : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure) (hR₀ : 0 < R₀)
    (hd : ∀ᶠ R in 𝓝 R₀, ContDiffOn ℝ 1
      (preglueEndChart Φ.chart e x u v R - preglueEndChart Φ.chart e x u v R₀) U) :
    Tendsto (fun R ↦ eLpNorm (E.indicator (orthonormalJet ρ
      (preglueEndChart Φ.chart e x u v R - preglueEndChart Φ.chart e x u v R₀))) p
        (areaMeasure U ρ)) (𝓝 R₀) (𝓝 0) := by
  have h0 : Tendsto (fun R ↦ ENNReal.ofReal (M * (M + 2)) * (‖-(2 * R) - -(2 * R₀)‖ₑ *
      eLpNorm (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure)) (𝓝 R₀) (𝓝 0) := by
    have h : Tendsto (fun R ↦ ‖-(2 * R) - -(2 * R₀)‖ₑ) (𝓝 R₀) (𝓝 0) := by
      have hc : Continuous fun R ↦ ‖-(2 * R) - -(2 * R₀)‖ₑ := by fun_prop
      simpa using hc.tendsto R₀
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h
      (.inr hj.eLpNorm_ne_top)) (.inr ENNReal.ofReal_ne_top)
  refine tendsto_nhds_bot_mono h0 ?_
  filter_upwards [hd, eventually_gt_nhds hR₀, eventually_lt_nhds (lt_add_one R₀)] with R hd hR hRR₀
  refine (Φ.eLpNorm_indicator_orthonormalJet_le hρ hp hEm hE hc
    (ConformalSobolev.aestronglyMeasurable_orthonormalJet hρ hd) fun ζ hζ ↦
      (hd.contDiffAt (hρ.isOpen.mem_nhds (hΦU ζ hζ))).differentiableAt one_ne_zero).trans ?_
  gcongr
  -- Beyond the height `R₀ + 2` both pre-glued maps are translates of `v`.
  have he : {ζ : ℝ × ℝ | R₀ + 2 < ζ.1}.indicator (jet
      ((preglueEndChart Φ.chart e x u v R - preglueEndChart Φ.chart e x u v R₀) ∘ Φ.chart)) =
        {ζ : ℝ × ℝ | R₀ + 2 < ζ.1}.indicator
          (jet fun z ↦ v (z + (-(2 * R), 0)) - v (z + (-(2 * R₀), 0))) := by
    refine indicator_congr fun ζ (hζ : R₀ + 2 < ζ.1) ↦ ?_
    have h {R' : ℝ} (hR' : 0 < R') (hR'ζ : R' < R₀ + 1) :=
      preglueEndChart_comp_chart_eventuallyEq hΦ (u := u) hx hvp hR'.le (ζ := ζ) (by linarith)
    have he : (preglueEndChart Φ.chart e x u v R - preglueEndChart Φ.chart e x u v R₀) ∘
        Φ.chart =ᶠ[𝓝 ζ] fun z ↦ v (z + (-(2 * R), 0)) - v (z + (-(2 * R₀), 0)) := by
      filter_upwards [h hR hRR₀, h hR₀ (by linarith)] with y hy hy₀
      simpa [sub_eq_add_neg] using congrArg₂ (· - ·) hy hy₀
    rw [jet_apply, jet_apply, he.fderiv_eq, he.eq_of_nhds]
  refine (congrArg (eLpNorm · p stripMeasure) he).trans_le ?_
  exact (eLpNorm_indicator_le _
    (measurableSet_lt measurable_const measurable_fst).nullMeasurableSet).trans
    (eLpNorm_jet_comp_add_sub_comp_add_le hv Fact.out (-(2 * R)) (-(2 * R₀)))

end TauCeti.ConformalBandChart
