/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Translate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Convergence
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Reading

/-!
# Orthonormal jets near a broken member of the input-exchange family

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Its one-dimensional moduli spaces break off Floer cylinders at the output
end recentred at `c`, read in the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)`. Let `u` be a map on `S`
converging along the recentred output end to a loop `x`, and `v` a cylinder breaking off there,
converging to `x` as `s → -∞` and to a loop `x₊` as `s → ∞`. Their pre-glued map
`w_R = preglueAffineEnd c 1 ∞ x u v R` (`TauCeti.Floer.preglueAffineEnd`) is `u` below the height
`R - 1` of the recentred output end and `v(s - 2R, t)` beyond the height `R + 1`, read in `ψ`. The
merged surjectivity of gluing for the family
(`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_exchange`,
in the namespace `TauCeti.SymplecticForm`) takes as a hypothesis that the orthonormal jets of
`w_k - w_{R_k}` lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, with norms tending to zero.
This file derives that hypothesis from convergence to the broken configuration and exponential
bounds, the counterpart at the recentred output end of the statement at a fixed end of the pair
of pants, `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`.

Let `w_k` be maps `C¹` on `S` and `R_k → ∞` gluing parameters such that `w_k → u` in `C¹` locally
uniformly on `S`, the translates `w_k(ψ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly,
and, with constants independent of `k`, `w_k` read in `ψ` is exponentially close to the stationary
cylinders over `x` on the neck and over `x₊` far out, and read in the end chart `φ'_r` of each input
end `r`, to that over the end loop of `u`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}` eventually lie in `Lᵖ(S, ρ ds dt)`, and their `Lᵖ` norms tend to zero
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd`).

The proof splits `S` into the truncation `S₂` and the parts of the three ends beyond the height `2`.

* **The core.** On `S₂` the longitudinal coordinate of the recentred output end is at most `3`, so
  once `R_k > 4` the pre-glued map is `u` near every point of `S₂`, and the `Lᵖ` norms over `S₂`
  tend to zero by uniform convergence
  (`TauCeti.Floer.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq`).
* **The input ends.** Beyond the height `2` of an input end the pre-glued map is `u`, and the end
  is read in its end chart (`TauCeti.Floer.eLpNorm_indicator_orthonormalJet_le`), where `w_k` and
  `u` are both exponentially close to the end loop of `u`
  (`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub`).
* **The output end.** Beyond the height `2` of the output end a point lies beyond the height `1` of
  the recentred output end. There the conformal factor `r √ρ` of the cylindrical metric read in the
  translated band chart of `ψ` lies between `π` and `13π`, so the `Lᵖ(S)` norm of an orthonormal
  jet is at most `13π (13π + 2)` times the `Lᵖ` norm on the strip of the jet read in `ψ`
  (`TauCeti.Floer.eLpNorm_indicator_orthonormalJet_le_positiveEndChart_inf_add`). In `ψ` the
  pre-glued map is the pre-glued cylinder `TauCeti.Floer.preglue x (u ∘ ψ) v R_k` translated by
  `R_k`, and the jets of the differences tend to zero in `Lᵖ` of the strip as on a glued end of the
  pair of pants (`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub_preglue`).

The exponential bounds are assumed here; for Floer solutions they are the decay estimates of
half-cylinders of small energy near a nondegenerate orbit. The target is a normed space `V`.

## Main results

* `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd`: the
  orthonormal jets of `w_k - w_{R_k}` at the recentred output end eventually lie in
  `Lᵖ(S, ρ ds dt)`, and their norms tend to zero.
* `TauCeti.Floer.eLpNorm_indicator_orthonormalJet_le_positiveEndChart_inf_add`: `Lᵖ` norms of
  orthonormal jets far out on the recentred output end, from the strip.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.StripSobolev
open TauCeti.ConformalSobolev (orthonormalJet areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The truncation and the ends seen from the recentred output end -/

/-- On the truncation `S₂`, the longitudinal coordinate of the output end recentred at `c`,
`|c| ≤ 1`, is at most `3`: points of `S₂` lie in the disc `‖w‖ ≤ 2 e^{4π}`. -/
private theorem fst_positiveEndCoord_inf_sub_le_three {c : ℝ} (hc : |c| ≤ 1) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ∈ truncation 2) :
    (positiveEndCoord inf (z - (c, 0))).1 ≤ 3 := by
  have h2 : (positiveEndCoord inf z).1 ≤ 2 := by
    rw [fst_positiveEndCoord]
    exact (mem_truncation.1 hz).2.2 inf
  have hn : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 * exp (2 * π * 2) :=
    not_lt.1 fun h ↦ (not_lt.2 h2) ((lt_fst_positiveEndCoord_inf_iff (mem_truncation.1 hz).1).2 h)
  have hsub : ‖Complex.equivRealProdCLM.symm (z - (c, 0))‖ ≤
      ‖Complex.equivRealProdCLM.symm z‖ + 1 := by
    rw [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
    have h := norm_sub_le (Complex.equivRealProdCLM.symm z) (c : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul]
  refine neg_re_endCoord_inf_le (by norm_num) ?_
  -- With `X = e^{2π} ≥ 7`, the bound `2 X² + 1 ≤ 2 X³`.
  have hX := fourteen_le_two_mul_exp_two_pi
  have he2 : exp (2 * π * 2) = exp (2 * π) * exp (2 * π) := by rw [← exp_add]; ring_nf
  have he3 : exp (2 * π * 3) = exp (2 * π) * exp (2 * π) * exp (2 * π) := by
    rw [← exp_add, ← exp_add]; ring_nf
  rw [he3]
  rw [he2] at hn
  nlinarith [exp_pos (2 * π)]

/-- Beyond the height `2` of the output end, a point lies beyond the height `1` of the output end
recentred at `c`, `|c| ≤ 1`. -/
private theorem one_lt_fst_positiveEndCoord_inf_sub {c : ℝ} (hc : |c| ≤ 1) {z : ℝ × ℝ}
    (hz : 2 < (positiveEndCoord inf z).1) : 1 < (positiveEndCoord inf (z - (c, 0))).1 := by
  have h8 := eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf (z := z) (by linarith)
  have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h := (lt_fst_positiveEndCoord_inf_iff hz0).1 hz
  have hsub : ‖Complex.equivRealProdCLM.symm z‖ - 1 ≤
      ‖Complex.equivRealProdCLM.symm (z - (c, 0))‖ := by
    rw [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
    have h := norm_sub_norm_le (Complex.equivRealProdCLM.symm z) (c : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  have hne : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ 0 := norm_pos_iff.1 (by linarith)
  refine (lt_fst_positiveEndCoord_inf_iff hne).2 ?_
  -- With `X = e^{2π} ≥ 7`, the bound `2 X ≤ 2 X² - 1`.
  have hX := fourteen_le_two_mul_exp_two_pi
  have he2 : exp (2 * π * 2) = exp (2 * π) * exp (2 * π) := by rw [← exp_add]; ring_nf
  rw [he2] at h
  rw [mul_one]
  nlinarith [exp_pos (2 * π)]

/-! ### `Lᵖ` norms on the recentred output end -/

/-- **`Lᵖ` norms on the recentred output end, from the strip.** For `0 ≤ c ≤ 1`, far out on the
output end recentred at `c`, beyond the height `T ≥ 0` of the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)`, the
`Lᵖ(S, ρ ds dt)` norm of the orthonormal jet of `f` is at most `13π (13π + 2)` times the `Lᵖ` norm
on the strip of the jet of `f ∘ ψ` beyond the same height, for `1 ≤ p < ∞`. -/
theorem eLpNorm_indicator_orthonormalJet_le_positiveEndChart_inf_add {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ} (hT : 0 ≤ T) {f : ℝ × ℝ → V}
    (hfm : AEStronglyMeasurable (orthonormalJet cylindricalWeight f)
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hf : ∀ ζ : ℝ × ℝ, T < ζ.1 → DifferentiableAt ℝ f (positiveEndChart inf ζ + (c, 0))) :
    eLpNorm ({z | T < (positiveEndCoord inf (z - (c, 0))).1}.indicator
        (orthonormalJet cylindricalWeight f)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight) ≤
      ENNReal.ofReal (13 * π * (13 * π + 2)) *
        eLpNorm ({ζ : ℝ × ℝ | T < ζ.1}.indicator
          (jet fun ζ ↦ f (positiveEndChart inf ζ + (c, 0)))) p stripMeasure := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  have hΦ := positiveEndBandChart_translate_chart inf (c, 0)
  have h := ((positiveEndBandChart inf).translate (c, 0)).eLpNorm_indicator_orthonormalJet_le
    isWeight_cylindricalWeight hp (E := {z | T < (positiveEndCoord inf (z - (c, 0))).1})
    (A := {ζ : ℝ × ℝ | T < ζ.1})
    (measurableSet_lt measurable_const
      ((measurable_positiveEndCoord inf).comp (measurable_id.sub_const _)).fst)
    (fun ζ ↦ by simp only [hΦ, mem_ofPred_eq, add_sub_cancel_right,
      fst_positiveEndCoord_positiveEndChart])
    (fun ζ hζ ↦ ((positiveEndBandChart inf).translate (c, 0)).norm_areaTransferCoeff_one_le
      ((by linarith [two_le_pi] : (1 : ℝ) ≤ π).trans
        (pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight hc
          (hT.trans (le_of_lt hζ))))
      (positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight_le_thirteen_mul_pi hc₀ hc₁
        (hT.trans (le_of_lt hζ))))
    (fun ζ hζ ↦ by
      rw [hΦ]
      exact isWeight_cylindricalWeight.pos _
        (positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc (hT.trans_lt hζ)))
    hfm (fun ζ hζ ↦ by rw [hΦ]; exact hf ζ hζ)
  rwa [hΦ] at h

/-! ### The orthonormal jets near a broken member -/

/-- **On an input end, the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ(S)`**, beyond
the height `2`, where the map pre-glued at the recentred output end is `u`, under the hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd` on that
end. -/
private theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueAffineEnd_of_ne_inf {ι : Type*}
    {l : Filter ι} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {r : Puncture} (hr : r ≠ inf) {x y : ℝ → V}
    {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueAffineEnd c 1 inf x u v (R k))
      thricePuncturedSphereReal)
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart r) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
        C * exp (-(κ * s)))
    (hwy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
          C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm ({z | 2 < (positiveEndCoord r z).1}.indicator
      (orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k)))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hdS {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : 2 < ζ.1) : DifferentiableAt ℝ f (positiveEndChart r ζ) :=
    (contDiffAt_positiveEndChart_of_contDiffOn hf (two_pos.trans hζ)).differentiableAt one_ne_zero
  have hdφ {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : 2 < ζ.1) : DifferentiableAt ℝ (f ∘ positiveEndChart r) ζ :=
    (hdS hf ζ hζ).comp ζ ((contDiff_positiveEndChart r 1).differentiable one_ne_zero ζ)
  -- Beyond the height `2` of the input end the pre-glued map is `u`.
  have he : ∀ᶠ k in l, {ζ : ℝ × ℝ | 2 < ζ.1}.indicator
        (jet ((w k - preglueAffineEnd c 1 inf x u v (R k)) ∘ positiveEndChart r)) =
      {ζ : ℝ × ℝ | 2 < ζ.1}.indicator
        (jet ((w k ∘ positiveEndChart r) - u ∘ positiveEndChart r)) := by
    filter_upwards [hR.eventually (eventually_gt_atTop 2)] with k hk
    refine indicator_congr fun ζ hζ ↦ ?_
    have h : (w k - preglueAffineEnd c 1 inf x u v (R k)) ∘ positiveEndChart r =ᶠ[𝓝 ζ]
        (w k ∘ positiveEndChart r) - u ∘ positiveEndChart r :=
      (EventuallyEq.refl (𝓝 ζ) (w k ∘ positiveEndChart r)).sub
        ((preglueAffineEnd_eventuallyEq_of_ne_inf hc₀ hc₁ hr
          (by rw [fst_positiveEndCoord_positiveEndChart]; exact two_pos.trans hζ) hk).comp_tendsto
          (contDiff_positiveEndChart r 0).continuous.continuousAt)
    rw [jet_apply, jet_apply, h.eq_of_nhds, h.fderiv_eq]
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | 2 < ζ.1}.indicator
      (jet ((w k - preglueAffineEnd c 1 inf x u v (R k)) ∘ positiveEndChart r))) stripMeasure :=
    hfc.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (hk.comp (contDiff_positiveEndChart r 1).contDiffOn
        fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (two_pos.trans hζ))
  have hlim := tendsto_eLpNorm_indicator_jet_sub p hp₀ hκ zero_le_two (fun ζ hζ ↦ hdφ hu ζ hζ)
    (fun k ζ hζ ↦ hdφ (hw k) ζ hζ) (hfφ.congr (he.mono fun k hk ↦ by rw [hk]))
    (fun T ε hε ↦ eventually_forall_norm_comp_positiveEndChart_sub_add_norm_sub_le r hu hw hwu
      hdwu two_pos T hε) huy hwy
  have hlim' : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | 2 < ζ.1}.indicator
      (jet ((w k - preglueAffineEnd c 1 inf x u v (R k)) ∘ positiveEndChart r))) p stripMeasure)
      l (𝓝 0) := hlim.congr' (he.mono fun k hk ↦ congrArg (eLpNorm · p stripMeasure) hk.symm)
  have hc := ENNReal.Tendsto.const_mul hlim'
    (Or.inr (ENNReal.ofReal_ne_top (r := 5 * π * (5 * π + 2))))
  rw [mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hfc] with k hk
  exact eLpNorm_indicator_orthonormalJet_le r hp zero_le_two
    (((ConformalSobolev.continuousOn_orthonormalJet isWeight_cylindricalWeight
      hk).aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      ConformalSobolev.areaMeasure_absolutelyContinuous) (hdS hk)

/-- **On the recentred output end, the orthonormal jets of `w_k - w_{R_k}` tend to zero in
`Lᵖ(S)`**, beyond the height `1` of the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)`, under the hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd` on that
end. -/
private theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueAffineEnd_inf {ι : Type*}
    {l : Filter ι} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x xp : ℝ → V} {u v : ℝ × ℝ → V}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueAffineEnd c 1 inf x u v (R k))
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - xp t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * (s - 2 * R k)))) :
    Tendsto (fun k ↦ eLpNorm ({z | 1 < (positiveEndCoord inf (z - (c, 0))).1}.indicator
      (orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k)))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  set ψ : ℝ × ℝ → ℝ × ℝ := fun ζ ↦ positiveEndChart inf ζ + (c, 0)
  have hψd : ContDiff ℝ 1 ψ := (contDiff_positiveEndChart inf 1).add contDiff_const
  have hψS (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) : ψ ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc hζ
  have hdS {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : 1 < ζ.1) : DifferentiableAt ℝ f (ψ ζ) :=
    (hf.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (hψS ζ (one_pos.trans hζ)))).differentiableAt one_ne_zero
  have hdψ {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : 1 < ζ.1) : DifferentiableAt ℝ (f ∘ ψ) ζ :=
    (hdS hf ζ hζ).comp ζ (hψd.differentiable one_ne_zero ζ)
  -- Read in `ψ`, the pre-glued map is the pre-glued cylinder translated by `R_k`.
  have he : ∀ᶠ k in l, (w k - preglueAffineEnd c 1 inf x u v (R k)) ∘ ψ =
      (w k ∘ ψ) - fun ζ ↦ preglue x (u ∘ ψ) v (R k) (ζ - (R k, 0)) :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ by
      have h := preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart (c := (c : ℂ))
        (q := inf) (u := u) one_ne_zero hxp hvp hk
      rw [show TauCeti.Complex.realChart (fun w ↦ (c : ℂ) + 1 * w) ∘ positiveEndChart inf = ψ from
        funext fun ζ ↦ TauCeti.Complex.realChart_ofReal_add_one_mul c _] at h
      rw [← h]
      rfl
  have hfψ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueAffineEnd c 1 inf x u v (R k)) ∘ ψ))) stripMeasure :=
    hfc.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (hk.comp hψd.contDiffOn fun ζ hζ ↦ hψS ζ (one_pos.trans hζ))
  have hlim := tendsto_eLpNorm_indicator_jet_sub_preglue p hp₀ hκ zero_le_one hR
    (hx.differentiable one_ne_zero) (fun ζ hζ ↦ hdψ hu ζ hζ) (hv.differentiable one_ne_zero)
    (fun k ζ hζ ↦ hdψ (hw k) ζ hζ) (hfψ.congr (he.mono fun k hk ↦ by rw [hk]))
    (fun T ε hε ↦ eventually_forall_norm_comp_sub_add_norm_sub_le hu hw hwu hdwu hψd
      (isCompact_Icc.prod isCompact_Icc) (fun ζ hζ ↦ hψS ζ (one_pos.trans_le hζ.1.1)) hε)
    hwv hdwv hux hvx hvxp hwx hwxp
  have hlim' : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueAffineEnd c 1 inf x u v (R k)) ∘ ψ))) p stripMeasure) l (𝓝 0) :=
    hlim.congr' (he.mono fun k hk ↦
      congrArg (fun G ↦ eLpNorm ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator (jet G)) p stripMeasure) hk.symm)
  have hc' := ENNReal.Tendsto.const_mul hlim'
    (Or.inr (ENNReal.ofReal_ne_top (r := 13 * π * (13 * π + 2))))
  rw [mul_zero] at hc'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc'
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hfc] with k hk
  exact eLpNorm_indicator_orthonormalJet_le_positiveEndChart_inf_add hc₀ hc₁ hp zero_le_one
    (((ConformalSobolev.continuousOn_orthonormalJet isWeight_cylindricalWeight
      hk).aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      ConformalSobolev.areaMeasure_absolutelyContinuous) (hdS hk)

/-- **Near a broken member of the input-exchange family, the orthonormal jets of `w_k - w_{R_k}`
tend to zero in `Lᵖ(S, ρ ds dt)`.** Let `0 ≤ c ≤ 1` and read the output end recentred at `c` in the
chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)`. Let `u` be a map `C¹` on the pair of pants `S = ℂ ∖ {0, 1}`,
converging exponentially in `C¹`, read in `ψ`, to the loop `x`, and read in the positive end chart
`φ'_r` of every input end `r`, to a loop `y r`. Let `v` be a `C¹` cylinder of period one in `t`,
converging exponentially to `x` as `s → -∞` and to a loop `x₊` as `s → ∞`. Let `w_k` be maps `C¹`
on `S` and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on `S`, and read in `ψ`, the
  translates `w_k(ψ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `ψ`, `w_k` is within `C e^{-κ (R_k - |s - R_k|)}` of
  the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the ends are exponentially thin**: read in `ψ`, `w_k` is within `C e^{-κ (s - 2R_k)}` of the
  stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`, and read in `φ'_r` for every input end `r`,
  within `C e^{-κ s}` of that over `y r` for `s ≥ T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the maps `w_{R_k} = preglueAffineEnd c 1 ∞ x u v R_k` pre-glued at the
recentred output end, eventually lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, and their
`Lᵖ` norms tend to zero. All bounds are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd {ι : Type*}
    {l : Filter ι} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x xp : ℝ → V} {y : Puncture → ℝ → V}
    {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x)
    (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (huy : ∀ r ≠ inf, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - xp t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ r ≠ inf, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  set μ := areaMeasure thricePuncturedSphereReal cylindricalWeight
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  set F : ι → ℝ × ℝ → V × V × V :=
    fun k ↦ orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))
  -- Once `R_k ≥ 1`, the differences are `C¹` on `S`, so their orthonormal jets are measurable.
  have hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueAffineEnd c 1 inf x u v (R k))
      thricePuncturedSphereReal := (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
    (hw k).sub (contDiffOn_preglueAffineEnd_inf one_ne_zero hx hxp hv hvp hk
      isOpen_thricePuncturedSphereReal hu)
  have hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) μ := hfc.mono fun k hk ↦
    ((ConformalSobolev.continuousOn_orthonormalJet isWeight_cylindricalWeight
      hk).aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      ConformalSobolev.areaMeasure_absolutelyContinuous
  -- On the truncation `S₂` the pre-glued map is `u` once `R_k > 4`.
  have hcore := tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq
    (isCompact_preimage_truncation 2) (preimage_truncation_subset_thricePuncturedSphereReal 2) p
    hu hw (g := fun k ↦ preglueAffineEnd c 1 inf x u v (R k))
    ((hR.eventually (eventually_gt_atTop 4)).mono fun k hk z hz ↦
      preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt (by linarith)
        ((fst_positiveEndCoord_inf_sub_le_three hc hz).trans_lt (by linarith))) hFm hwu hdwu
  -- Beyond the height `2`, the output end lies in the recentred output end beyond the height `1`.
  have hend (r : Puncture) : Tendsto (fun k ↦
      eLpNorm ({z | 2 < (positiveEndCoord r z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    by_cases hr : r = inf
    · subst hr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueAffineEnd_inf hc₀ hc₁ hp hκ hR hx
          hxp hu hv hvp hw hwu hdwu hfc hwv hdwv hux hvx hvxp hwx hwxp)
        (.of_forall fun _ ↦ bot_le) (hFm.mono fun k hkm ↦ eLpNorm_mono (hkm.indicator
          (measurableSet_lt measurable_const (measurable_positiveEndCoord inf).fst))
          (norm_indicator_le_of_subset (fun z hz ↦ one_lt_fst_positiveEndCoord_inf_sub hc hz) _))
    · exact tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueAffineEnd_of_ne_inf hc₀ hc₁ hr hp
        hκ hR hu hw hwu hdwu hfc (huy r hr) (hwy r hr)
  -- The core and the ends cover `S`.
  have hsum : Tendsto (fun k ↦ eLpNorm
      ((Complex.equivRealProdCLM.symm ⁻¹' truncation 2).indicator (F k)) p μ +
        ∑ r, eLpNorm ({z | 2 < (positiveEndCoord r z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    simpa using hcore.add (tendsto_finsetSum Finset.univ fun r _ ↦ hend r)
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ bot_le)
      (hFm.mono fun k hkm ↦ eLpNorm_le_indicator_truncation_add_sum 2 hkm)
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

end TauCeti.Floer
