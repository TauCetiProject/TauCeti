/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Reading
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Near a broken pair of pants, the orthonormal jets of `w_k - w_{R_k}` tend to zero

Let `u` be a map on the pair of pants `S = ℂ ∖ {0, 1}` whose end `q`, read in its positive end
chart `φ'_q`, converges to a loop `x`, and let `v` be a map of the cylinder converging to `x` as
`s → -∞` and to a loop `x₊` as `s → ∞`, all exponentially in `C¹`. Their pre-glued pair of pants
with gluing parameter `R` is `w_R = TauCeti.Floer.preglueEnd q x u v R`: it is `u` away from the
end `q` and up to the height `R - 1` on it, and `v(s - 2R, t)` beyond the height `R + 1`, read in
`φ'_q`. The gluing theorem for pairs of pants describes the solutions of the Floer equation within
an `R`-independent distance of `w_R` in `W^{1,p}_0(S)`, the Sobolev space of the cylindrical metric
`ρ (ds² + dt²)` normed by the `Lᵖ(S, ρ ds dt)` norm of the orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)`, as glued solutions. To apply it to a sequence of pairs of pants
converging to the broken configuration, one needs an a priori estimate placing them within that
distance of `w_R` for suitable `R`. This file proves the analytic core of that estimate, the
counterpart for pairs of pants of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue` for Floer cylinders.

Let `w_k` be maps `C¹` on `S` and `R_k → ∞` gluing parameters such that `w_k → u` in `C¹` locally
uniformly on `S`, the translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally
uniformly, and, with constants independent of `k`, `w_k` is exponentially close to the stationary
cylinders over `x` on the neck, over `x₊` far out on the glued end, and over the end loops of `u`
on the other two ends. Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}` eventually lie
in `Lᵖ(S, ρ ds dt)`, and their `Lᵖ` norms tend to zero
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`).

The proof splits `S` into the compact truncation `S₁` and the parts of the three ends beyond the
height `1`.

* **The core.** On `S₁` the pre-glued pair of pants is `u` once `R_k > 2`, the convergence
  `w_k → u` is uniform in `C¹`, the weight `ρ` is bounded below and the area is finite, so the
  `Lᵖ` norms over `S₁` tend to zero
  (`TauCeti.Floer.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq`).
* **The ends.** Beyond the height `1` of an end, the `Lᵖ(S)` norm of an orthonormal jet is bounded
  by the `Lᵖ` norm on the strip of the jet read in the end chart
  (`TauCeti.Floer.eLpNorm_indicator_orthonormalJet_le`). On the two ends other than `q` the
  pre-glued pair of pants is `u`, and both `w_k` and `u` are exponentially close to the end loop
  of `u`. On the glued end the pre-glued pair of pants read in `φ'_q` is the pre-glued cylinder
  `TauCeti.Floer.preglue x (u ∘ φ'_q) v R_k` translated by `R_k`, and the pointwise bounds of the
  cylinder case (`TauCeti.Floer.norm_jet_sub_preglue_le_of_neck` and its companions) bound the jet
  of the difference at `(s, t)` by `δ (e^{-κ |s| / 2} + e^{-κ |s - 2R_k| / 2})` for large `k`. The
  `Lᵖ` norm of these bumps on the strip does not depend on `R_k`
  (`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub_preglue`, and on the other ends
  `TauCeti.Floer.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_positiveEndChart`).

The exponential bounds are assumed here; for Floer solutions they are the decay estimates of
half-cylinders of small energy near a nondegenerate orbit. The target is a normed space `V`.

## Main results

* `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`: the
  orthonormal jets of `w_k - w_{R_k}` eventually lie in `Lᵖ(S, ρ ds dt)`, and their norms tend to
  zero.
* `TauCeti.Floer.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq`: on a compact part
  of `S` where the maps agree with `u`, the orthonormal jets tend to zero.
* `TauCeti.Floer.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_positiveEndChart`:
  far out on an end where the maps agree with `u`, the orthonormal jets tend to zero.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
-/
public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.StripSobolev
open TauCeti.ConformalSobolev (orthonormalJet orthonormalJet_apply areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Convergence in the charts and on the core -/

section Core

/-- **On a compact part of `S`, the orthonormal jets of `w_k - g_k` tend to zero.** Let `K` be a
compact subset of `S`, and let `w_k → u` in `C¹` locally uniformly on `S`. If eventually every
`g_k` agrees with `u` near every point of `K`, such as the pre-glued pairs of pants on the
truncation `S_T` once `R_k > T + 1`, then the `Lᵖ(S, ρ ds dt)` norms over `K` of the orthonormal
jets of `w_k - g_k` tend to zero: on `K` the weight `ρ` is bounded below and the area is finite. -/
theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq {ι : Type*} {l : Filter ι}
    {u : ℝ × ℝ → V} {w g : ι → ℝ × ℝ → V} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKS : K ⊆ thricePuncturedSphereReal) (p : ℝ≥0∞)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hg : ∀ᶠ k in l, ∀ z ∈ K, g k =ᶠ[𝓝 z] u)
    (hm : ∀ᶠ k in l, AEStronglyMeasurable (orthonormalJet cylindricalWeight (w k - g k))
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal) :
    Tendsto (fun k ↦ eLpNorm (K.indicator (orthonormalJet cylindricalWeight (w k - g k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  set μ := areaMeasure thricePuncturedSphereReal cylindricalWeight
  obtain ⟨a, b, ha, hab⟩ := isWeight_cylindricalWeight.exists_pos_forall_le_and_le hK hKS
  have hμK : μ K ≠ ∞ := (isWeight_cylindricalWeight.areaMeasure_lt_top hK hKS).ne
  have hA : μ K ^ (1 / p.toReal) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hμK
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨c, hc, hcε⟩ := ENNReal.exists_pos_mul_lt hA hε.ne'
  have hc1 : min c 1 ≠ ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  set δ := (min c 1).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1
  set η := δ / (1 + (√a)⁻¹)
  have hη : 0 < η := by positivity
  have hηδ : η * (1 + (√a)⁻¹) = δ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hwu.eventually_forall_dist_lt hK hKS hη,
    hdwu.eventually_forall_dist_lt hK hKS hη, hg, hm] with k h₁ h₂ hgk hmk
  refine (eLpNorm_mono_ae (hmk.indicator hK.isClosed.measurableSet) (.of_forall fun z ↦ ?_)).trans
    ((eLpNorm_indicator_const_le δ p hK.isClosed.measurableSet.nullMeasurableSet).trans ?_)
  · by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_of_nonneg hδ.le]
      have hzS := hKS hz
      -- Near `z` the map `g_k` is `u`, so the jet is that of `w_k - u`.
      have he : w k - g k =ᶠ[𝓝 z] w k - u :=
        (hgk z hz).mono fun y hy ↦ by simp only [Pi.sub_apply, hy]
      have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
          DifferentiableAt ℝ f z :=
        (hf.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hzS)).differentiableAt
          one_ne_zero
      have hj : orthonormalJet cylindricalWeight (w k - g k) z =
          orthonormalJet cylindricalWeight (w k - u) z := by
        rw [orthonormalJet_apply, orthonormalJet_apply, he.eq_of_nhds, he.fderiv_eq]
      have hv₁ := dist_eq_norm (w k z) (u z) ▸ h₁ z hz
      have hv₂ := dist_eq_norm (fderiv ℝ (w k) z) (fderiv ℝ u z) ▸ h₂ z hz
      have hρ : (√(cylindricalWeight z))⁻¹ ≤ (√a)⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt (hab z hz).1)
      rw [hj]
      refine (ConformalSobolev.norm_orthonormalJet_le _ _ z).trans ?_
      rw [Pi.sub_apply, fderiv_sub (hd (hw k)) (hd hu)]
      nlinarith [mul_le_mul hρ hv₂.le (norm_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg a))]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, norm_zero, norm_zero]
  · rw [Real.eNorm_of_nonneg hδ.le, ENNReal.ofReal_toReal hc1]
    exact (mul_le_mul_left (min_le_left _ _) _).trans hcε.le

/-- **On an end where the maps agree with `u`, the orthonormal jets of `w_k - g_k` tend to zero.**
Let `w_k → u` in `C¹` locally uniformly on `S`, and let `r` be an end along which, read in its
positive end chart `φ'_r`, both `u` and, beyond the height `T₁` and with constants independent of
`k`, the maps `w_k` converge exponentially in `C¹` to a loop `y`. If eventually every `g_k` agrees
with `u` near every point of `S` beyond the height `T₀ > 0` of `r`, such as the pre-glued pairs of
pants on an end other than the glued one, and the differences `w_k - g_k` are `C¹` on `S`, then
for `1 ≤ p < ∞` the `Lᵖ(S, ρ ds dt)` norms beyond that height of the orthonormal jets of
`w_k - g_k` tend to zero. -/
theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_positiveEndChart
    (r : Puncture) {ι : Type*} {l : Filter ι} {y : ℝ → V} {u : ℝ × ℝ → V}
    {w g : ι → ℝ × ℝ → V} {C κ T₀ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ)
    (hT₀ : 0 < T₀) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - g k) thricePuncturedSphereReal)
    (hg : ∀ᶠ k in l, ∀ z ∈ thricePuncturedSphereReal, T₀ < (positiveEndCoord r z).1 →
      g k =ᶠ[𝓝 z] u)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart r) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
        C * exp (-(κ * s)))
    (hwy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
          C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm ({z | T₀ < (positiveEndCoord r z).1}.indicator
      (orthonormalJet cylindricalWeight (w k - g k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hdS {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : T₀ < ζ.1) : DifferentiableAt ℝ f (positiveEndChart r ζ) :=
    (contDiffAt_positiveEndChart_of_contDiffOn hf (hT₀.trans hζ)).differentiableAt one_ne_zero
  have hdφ {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : T₀ < ζ.1) : DifferentiableAt ℝ (f ∘ positiveEndChart r) ζ :=
    (hdS hf ζ hζ).comp ζ ((contDiff_positiveEndChart r 1).differentiable one_ne_zero ζ)
  -- Read in the end chart beyond the height `T₀`, the maps `g_k` are `u`.
  have he : ∀ᶠ k in l, {ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet ((w k - g k) ∘ positiveEndChart r)) =
      {ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
        (jet ((w k ∘ positiveEndChart r) - u ∘ positiveEndChart r)) := by
    filter_upwards [hg] with k hk
    refine indicator_congr fun ζ hζ ↦ ?_
    have h : (w k - g k) ∘ positiveEndChart r =ᶠ[𝓝 ζ]
        (w k ∘ positiveEndChart r) - u ∘ positiveEndChart r :=
      (EventuallyEq.refl (𝓝 ζ) (w k ∘ positiveEndChart r)).sub
        ((hk _ (positiveEndChart_mem_thricePuncturedSphereReal (hT₀.trans hζ))
          (by rwa [fst_positiveEndCoord_positiveEndChart])).comp_tendsto
          (contDiff_positiveEndChart r 0).continuous.continuousAt)
    rw [jet_apply, jet_apply, h.eq_of_nhds, h.fderiv_eq]
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet ((w k - g k) ∘ positiveEndChart r))) stripMeasure :=
    hfc.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (hk.comp (contDiff_positiveEndChart r 1).contDiffOn
        fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (hT₀.trans hζ))
  have hlim : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet ((w k - g k) ∘ positiveEndChart r))) p stripMeasure) l (𝓝 0) :=
    (tendsto_eLpNorm_indicator_jet_sub p hp₀ hκ hT₀.le (fun ζ hζ ↦ hdφ hu ζ hζ)
      (fun k ζ hζ ↦ hdφ (hw k) ζ hζ) (hfφ.congr (he.mono fun k hk ↦ by rw [hk]))
      (fun T ε hε ↦ eventually_forall_norm_comp_positiveEndChart_sub_add_norm_sub_le r hu hw hwu
        hdwu hT₀ T hε) huy hwy).congr' (he.mono fun k hk ↦ by simp only [hk])
  have hM := ENNReal.Tendsto.const_mul hlim
    (Or.inr (ENNReal.ofReal_ne_top (r := 5 * π * (5 * π + 2))))
  rw [mul_zero] at hM
  refine tendsto_nhds_bot_mono hM ?_
  filter_upwards [hfc] with k hk
  exact eLpNorm_indicator_orthonormalJet_le r hp hT₀.le
    (ConformalSobolev.aestronglyMeasurable_orthonormalJet isWeight_cylindricalWeight hk) (hdS hk)

end Core

/-! ### The orthonormal jets near a broken pair of pants -/

/-- **On the glued end, the orthonormal jets of `w_k - w_{R_k}` beyond the height `1` tend to zero
in `Lᵖ(S)`**, under the hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`: read in the end
chart, by `tendsto_eLpNorm_indicator_jet_sub_preglue`. -/
private theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueEnd_self {ι : Type*}
    {l : Filter ι} {q : Puncture} {x xp : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V}
    {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueEnd q x u v (R k)) thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k)))) :
    Tendsto (fun k ↦ eLpNorm ({z | 1 < (positiveEndCoord q z).1}.indicator
      (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hdS {g : ℝ × ℝ → V} (hg : ContDiffOn ℝ 1 g thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : 1 < ζ.1) : DifferentiableAt ℝ g (positiveEndChart q ζ) :=
    (contDiffAt_positiveEndChart_of_contDiffOn hg (one_pos.trans hζ)).differentiableAt one_ne_zero
  have hdφ {g : ℝ × ℝ → V} (hg : ContDiffOn ℝ 1 g thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : 1 < ζ.1) : DifferentiableAt ℝ (g ∘ positiveEndChart q) ζ :=
    (hdS hg ζ hζ).comp ζ ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
  -- Read in the end chart, the differences are `C¹` beyond the height `1`.
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueEnd q x u v (R k)) ∘ positiveEndChart q))) stripMeasure :=
    hfc.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (hk.comp (contDiff_positiveEndChart q 1).contDiffOn
        fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (one_pos.trans hζ))
  -- On the glued end the differences are `w_k` minus the translated pre-glued cylinders.
  have he : ∀ᶠ k in l, (w k - preglueEnd q x u v (R k)) ∘ positiveEndChart q =
      (w k ∘ positiveEndChart q) -
        fun z ↦ preglue x (u ∘ positiveEndChart q) v (R k) (z - (R k, 0)) :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ by
      funext ζ
      simp only [comp_apply, Pi.sub_apply, ← preglueEnd_comp_positiveEndChart hxp hvp hk]
  have hlim : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueEnd q x u v (R k)) ∘ positiveEndChart q))) p stripMeasure) l (𝓝 0) :=
    (tendsto_eLpNorm_indicator_jet_sub_preglue p hp₀ hκ zero_le_one hR
      (hx.differentiable one_ne_zero) (fun ζ hζ ↦ hdφ hu ζ hζ)
      (hv.differentiable one_ne_zero) (fun k ζ hζ ↦ hdφ (hw k) ζ hζ)
      (hfφ.congr (he.mono fun k hk ↦ by rw [hk]))
      (fun T ε hε ↦ eventually_forall_norm_comp_positiveEndChart_sub_add_norm_sub_le q hu hw hwu
        hdwu one_pos T hε) hwv hdwv hux hvx hvxp hwx hwxp).congr' (he.mono fun k hk ↦ by
          simp only [hk])
  have hM := ENNReal.Tendsto.const_mul hlim
    (Or.inr (ENNReal.ofReal_ne_top (r := 5 * π * (5 * π + 2))))
  rw [mul_zero] at hM
  refine tendsto_nhds_bot_mono hM ?_
  filter_upwards [hfc] with k hk
  exact eLpNorm_indicator_orthonormalJet_le q hp zero_le_one
    (ConformalSobolev.aestronglyMeasurable_orthonormalJet isWeight_cylindricalWeight hk) (hdS hk)

/-- **Near a broken pair of pants, the orthonormal jets of `w_k - w_{R_k}` tend to zero in
`Lᵖ(S, ρ ds dt)`.** Let `u` be a map `C¹` on the pair of pants `S = ℂ ∖ {0, 1}`, converging
exponentially in `C¹` along the end `q`, read in its positive end chart `φ'_q`, to the loop `x`,
and along every other end `r` to a loop `y r`. Let `v` be a `C¹` cylinder of period one in `t`,
converging exponentially to `x` as `s → -∞` and to a loop `x₊` as `s → ∞`. Let `w_k` be maps
`C¹` on `S` and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on `S`, and read in `φ'_q`, the
  translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `φ'_q`, `w_k` is within
  `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the ends are exponentially thin**: read in `φ'_q`, `w_k` is within `C e^{-κ (s - 2R_k)}` of
  the stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`, and read in `φ'_r` for every other end
  `r`, within `C e^{-κ s}` of that over `y r` for `s ≥ T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the pre-glued pairs of pants `w_{R_k} = preglueEnd q x u v R_k`, eventually
lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, and their `Lᵖ` norms tend to zero. All
bounds are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd {ι : Type*}
    {l : Filter ι} {q : Puncture} {x xp : ℝ → V} {y : Puncture → ℝ → V} {u v : ℝ × ℝ → V}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ r ≠ q, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  set μ := areaMeasure thricePuncturedSphereReal cylindricalWeight
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set F : ι → ℝ × ℝ → V × V × V :=
    fun k ↦ orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))
  -- Once `R_k ≥ 1`, the differences are `C¹` on `S`, so their orthonormal jets are measurable.
  have hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueEnd q x u v (R k))
      thricePuncturedSphereReal := (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
    (hw k).sub (contDiffOn_preglueEnd hx hxp hu hv hvp hk)
  have hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) μ := hfc.mono fun k hk ↦
    ConformalSobolev.aestronglyMeasurable_orthonormalJet isWeight_cylindricalWeight hk
  -- On each end the `Lᵖ(S)` norms tend to zero: on the glued end along the end chart, and on
  -- the other ends, where the pre-glued pair of pants is `u`, as for `u`.
  have hend (r : Puncture) : Tendsto (fun k ↦
      eLpNorm ({z | 1 < (positiveEndCoord r z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    by_cases hrq : r = q
    · subst hrq
      exact tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueEnd_self hp hκ hR hx hxp hu hv hvp
        hw hwu hdwu hfc hwv hdwv hux hvx hvxp hwx hwxp
    · exact tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_positiveEndChart r hp hκ
        one_pos hu hw hfc ((hR.eventually (eventually_gt_atTop 1)).mono fun k hk z hzS hz ↦
          preglueEnd_eventuallyEq_of_ne hrq hzS (one_pos.trans hz) hk) hwu hdwu (huy r hrq)
        (hwy r hrq)
  -- On the core they tend to zero by uniform convergence; the core and the ends cover `S`.
  have hsum : Tendsto (fun k ↦ eLpNorm
      ((Complex.equivRealProdCLM.symm ⁻¹' truncation 1).indicator (F k)) p μ +
        ∑ r, eLpNorm ({z | 1 < (positiveEndCoord r z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    -- On the truncation `S₁` the pre-glued pair of pants is `u` once `R_k > 2`.
    have hg : ∀ᶠ k in l, ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation 1,
        preglueEnd q x u v (R k) =ᶠ[𝓝 z] u := by
      filter_upwards [hR.eventually (eventually_gt_atTop 2)] with k hk z hz
      refine preglueEnd_eventuallyEq_of_lt
        (ne_endCenter (preimage_truncation_subset_thricePuncturedSphereReal 1 hz) q) ?_
      have := (mem_truncation.1 hz).2.2 q
      rw [fst_positiveEndCoord]
      linarith
    simpa using (tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq
      (isCompact_preimage_truncation 1) (preimage_truncation_subset_thricePuncturedSphereReal 1) p
      hu hw hg hFm hwu hdwu).add (tendsto_finsetSum Finset.univ fun r _ ↦ hend r)
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ bot_le)
      (hFm.mono fun k hkm ↦ eLpNorm_le_indicator_truncation_add_sum 1 hkm)
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

end TauCeti.Floer
