/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.Probability.DysonBrownianMotion.Burgers
import Mathlib.Analysis.Complex.HalfPlane
import TauCeti.MeasureTheory.Measure.ResolventTransform.ContinuityTheorem
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.Topology.ContinuousOn.JointLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Stability of the complex Burgers equation for resolvent transforms

A family `(μ_t)_{t ≥ 0}` of probability measures on `ℝ` is a Burgers flow
(`TauCeti.Probability.IsBurgersFlow`) if its resolvent transforms `m_t(z) = ∫ (x - z)⁻¹ dμ_t(x)`
solve `m_t(z) = m_0(z) + ∫₀ᵗ m_s(z) ∂_z m_s(z) ds` in the upper half-plane. The empirical measures
of Dyson Brownian motion solve this equation up to an error that vanishes as the number of
particles tends to infinity. This file proves the deterministic step from there to the limit.

Suppose that families `(μⁱ_t)_{t ≥ 0}` of probability measures solve the equation up to an error
`eⁱ_t(z)` which, for each `z` in a set whose closure contains the upper half-plane, tends to `0`
locally uniformly in time, and that `μⁱ_0` converges weakly to the initial measure of a Burgers
flow `(μ_t)`. Then `μⁱ_t → μ_t` in the Lévy–Prokhorov metric, uniformly for `t` in each bounded time
interval. No moment bound and no tightness is assumed. The index `i` runs along an arbitrary filter.
The set of points `z` can be taken countable, so for random measures it suffices to control the
error almost surely at each fixed `z`.

In particular a Burgers flow of probability measures depends continuously on its initial measure.
The existence of a Burgers flow with a given initial measure is a hypothesis here, not a
conclusion.

## Main results

* `TauCeti.Probability.IsBurgersFlow.continuous`: a Burgers flow of probability measures is weakly
  continuous in time.
* `TauCeti.Probability.IsBurgersFlow.tendstoLocallyUniformly_of_approx`: approximate Burgers flows
  converge to the Burgers flow, locally uniformly in time.
* `TauCeti.Probability.IsBurgersFlow.tendstoLocallyUniformly`: continuous dependence of Burgers
  flows on the initial measure.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.3.2, Proposition 4.3.10.
* L. C. G. Rogers, Z. Shi, *Interacting Brownian particles and the Wigner law*, Probab. Theory
  Related Fields 95 (1993), 555–570.
-/

public section

open MeasureTheory Filter Set Complex
open scoped NNReal Topology

namespace TauCeti.Probability

variable {ι : Type*} {l : Filter ι} {μs : ι → ℝ≥0 → ProbabilityMeasure ℝ}

/-- If the transforms of a family of probability measures solve the Burgers equation at `z` up to
an error `e`, then they are Lipschitz in time up to the error. -/
private lemma norm_resolventTransform_sub_le_add {ρ : ℝ≥0 → Measure ℝ}
    [∀ t, IsProbabilityMeasure (ρ t)] {z : ℂ} (hz : 0 < z.im) {e : ℝ≥0 → ℂ}
    (he : ∀ t, resolventTransform (ρ t) z - resolventTransform (ρ 0) z -
      ∫ s in (0 : ℝ)..t, resolventTransform (ρ s.toNNReal) z *
        deriv (resolventTransform (ρ s.toNNReal)) z = e t) {s t T : ℝ≥0}
    (hi : IntervalIntegrable (fun s : ℝ ↦ resolventTransform (ρ s.toNNReal) z *
      deriv (resolventTransform (ρ s.toNNReal)) z) volume 0 T) (hs : s ≤ T) (ht : t ≤ T) :
    ‖resolventTransform (ρ t) z - resolventTransform (ρ s) z‖ ≤
      (z.im ^ 3)⁻¹ * |(t : ℝ) - s| + (‖e t‖ + ‖e s‖) := by
  have hi' {u : ℝ≥0} (hu : u ≤ T) := hi.mono_set (c := 0) (d := (u : ℝ))
    (uIcc_subset_uIcc_left (by simpa [mem_uIcc] using hu))
  have h := intervalIntegral.integral_interval_sub_left (hi' ht) (hi' hs)
  calc ‖resolventTransform (ρ t) z - resolventTransform (ρ s) z‖
      = ‖(∫ u in (s : ℝ)..t, resolventTransform (ρ u.toNNReal) z *
          deriv (resolventTransform (ρ u.toNNReal)) z) + (e t - e s)‖ := by
        congr 1
        linear_combination he t - he s + h
    _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add (norm_integral_resolventTransform_mul_deriv_le hz _ _) (norm_sub_le _ _))

/-- If the integrand `s ↦ m_s(w) ∂_w m_s(w)` of a family of probability measures is measurable for
every `w` in the upper half-plane, then `∫₀ᵇ m_s(w) ∂_w m_s(w) ds` is continuous in `w`. -/
private lemma continuousAt_integral_resolventTransform_mul_deriv {ρ : ℝ≥0 → Measure ℝ}
    [∀ t, IsProbabilityMeasure (ρ t)] {z : ℂ} (hz : 0 < z.im) {b : ℝ}
    (hm : ∀ w : ℂ, 0 < w.im → AEStronglyMeasurable (fun s : ℝ ↦
      resolventTransform (ρ s.toNNReal) w * deriv (resolventTransform (ρ s.toNNReal)) w)
        (volume.restrict (uIoc 0 b))) :
    ContinuousAt (fun w ↦ ∫ s in (0 : ℝ)..b, resolventTransform (ρ s.toNNReal) w *
      deriv (resolventTransform (ρ s.toNNReal)) w) z := by
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ ↦ (|z.im / 2|⁻¹) ^ 3) ?_ ?_ intervalIntegrable_const
    (.of_forall fun s _ ↦ (continuousAt_resolventTransform_of_im_ne_zero hz.ne').mul
      (analyticOnNhd_resolventTransform_setOf_im_pos z hz).deriv.continuousAt)
  · filter_upwards [(isOpen_im_gt 0).mem_nhds hz] with w hw using hm w hw
  · filter_upwards [(continuous_im.tendsto z).eventually_const_lt (half_lt_self hz)] with w hw
    have hw' : 0 < w.im := (half_pos hz).trans hw
    refine .of_forall fun s _ ↦ (norm_resolventTransform_mul_deriv_le hw'.ne').trans ?_
    rw [probReal_univ, one_pow, mul_one, abs_of_pos hw', abs_of_pos (half_pos hz)]
    gcongr

section Approximate

variable {D : Set ℂ} (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
  (hint : ∀ z ∈ D, 0 < z.im → ∀ t : ℝ≥0, ∀ᶠ i in l,
    IntervalIntegrable (fun s : ℝ ↦ resolventTransform (μs i s.toNNReal : Measure ℝ) z *
      deriv (resolventTransform (μs i s.toNNReal : Measure ℝ)) z) volume 0 t)
  (herr : ∀ z ∈ D, 0 < z.im → TendstoLocallyUniformly (fun i (t : ℝ≥0) ↦
    resolventTransform (μs i t : Measure ℝ) z - resolventTransform (μs i 0 : Measure ℝ) z -
      ∫ s in (0 : ℝ)..t, resolventTransform (μs i s.toNNReal : Measure ℝ) z *
        deriv (resolventTransform (μs i s.toNNReal : Measure ℝ)) z) (fun _ ↦ 0) l)

include hD in
/-- The part of `D` in the upper half-plane is dense there. -/
private lemma setOf_im_pos_subset_closure_inter :
    {z : ℂ | 0 < z.im} ⊆ closure ({z : ℂ | 0 < z.im} ∩ D) := fun _ hz ↦
  (isOpen_im_gt 0).inter_closure ⟨hz, hD hz⟩

include hD hint herr in
/-- Weak convergence of approximate Burgers flows at a time `t` is convergence at times tending to
`t`, since the transforms are equicontinuous in time up to a vanishing error. -/
private lemma tendsto_prod_nhds {t : ℝ≥0} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto (fun i ↦ μs i t) l (𝓝 ν)) :
    Tendsto (fun p : ι × ℝ≥0 ↦ μs p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 ν) := by
  refine (ProbabilityMeasure.isEmbedding_resolventTransform
    (D := {z : ℂ | 0 < z.im} ∩ D) (fun _ hz ↦ (mem_ofPred.1 hz.1).ne')
    (setOf_im_pos_subset_closure_inter hD)).tendsto_nhds_iff.2
      (tendsto_pi_nhds.2 fun ⟨z, hz, hzD⟩ ↦ ?_)
  rw [mem_ofPred_eq] at hz
  have hlim : Tendsto (fun p : ι × ℝ≥0 ↦ resolventTransform (μs p.1 t : Measure ℝ) z)
      (l ×ˢ 𝓝 t) (𝓝 (resolventTransform (ν : Measure ℝ) z)) :=
    (ProbabilityMeasure.tendsto_resolventTransform_of_tendsto h hz.ne').comp tendsto_fst
  have he : Tendsto _ (l ×ˢ 𝓝 t) (𝓝 (0 : ℂ)) :=
    (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      continuousOn_const).1 (herr z hzD hz).tendstoLocallyUniformlyOn t (mem_univ t)
  have het := ((herr z hzD hz).tendsto_at t).norm.comp (tendsto_fst (g := 𝓝 t))
  have ht : Tendsto (fun p : ι × ℝ≥0 ↦ |(p.2 : ℝ) - t|) (l ×ˢ 𝓝 t) (𝓝 0) := by
    have : Continuous fun s : ℝ≥0 ↦ |(s : ℝ) - t| := by fun_prop
    simpa [Function.comp_def] using (this.tendsto t).comp (tendsto_snd (f := l))
  have hbound := (ht.const_mul (z.im ^ 3)⁻¹).add (he.norm.add het)
  simp only [mul_zero, norm_zero, add_zero] at hbound
  have hsub := squeeze_zero_norm' (f := fun p : ι × ℝ≥0 ↦
    resolventTransform (μs p.1 p.2 : Measure ℝ) z - resolventTransform (μs p.1 t : Measure ℝ) z)
    ?_ hbound
  · simpa using hsub.add hlim
  filter_upwards [tendsto_fst.eventually (hint z hzD hz (t + 1)),
    tendsto_snd.eventually (Iic_mem_nhds (lt_add_one t))] with p hp hpt
  exact norm_resolventTransform_sub_le_add (ρ := fun s ↦ (μs p.1 s : Measure ℝ)) hz
    (fun _ ↦ rfl) hp le_self_add hpt

include hD herr in
/-- In the limit, the transforms of approximate Burgers flows at time `t` differ from those at
time `0` by at most `(Im z)⁻³ t`. -/
private lemma norm_sub_le_of_tendsto_resolventTransform [l.NeBot] {t : ℝ≥0} {g g₀ : ℂ → ℂ}
    (hg : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i ↦ resolventTransform (μs i t : Measure ℝ) z) l (𝓝 (g z)))
    (hg₀ : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i ↦ resolventTransform (μs i 0 : Measure ℝ) z) l (𝓝 (g₀ z)))
    {z : ℂ} (hz : 0 < z.im) : ‖g z - g₀ z‖ ≤ (z.im ^ 3)⁻¹ * t := by
  have hc := ProbabilityMeasure.continuousAt_of_tendsto_resolventTransform hg hz
  have hc₀ := ProbabilityMeasure.continuousAt_of_tendsto_resolventTransform hg₀ hz
  have him : ContinuousAt (fun w : ℂ ↦ (w.im ^ 3)⁻¹ * (t : ℝ)) z :=
    ((continuous_im.continuousAt.pow 3).inv₀ (pow_ne_zero 3 hz.ne')).mul continuousAt_const
  refine ContinuousWithinAt.closure_le (setOf_im_pos_subset_closure_inter hD hz)
    (hc.sub hc₀).norm.continuousWithinAt him.continuousWithinAt fun w ⟨hw', hw⟩ ↦ ?_
  rw [mem_ofPred_eq] at hw'
  have he := ((herr w hw hw').tendsto_at t).norm.const_add ((w.im ^ 3)⁻¹ * (t : ℝ))
  rw [norm_zero, add_zero] at he
  refine le_of_tendsto_of_tendsto' ((hg w hw').sub (hg₀ w hw')).norm he fun i ↦ ?_
  have h := norm_integral_resolventTransform_mul_deriv_le
    (μ := fun s ↦ (μs i s : Measure ℝ)) hw' 0 t
  rw [sub_zero, abs_of_nonneg t.coe_nonneg] at h
  exact (norm_le_norm_add_norm_sub' _ _).trans (by gcongr)

include hD herr in
/-- Along an ultrafilter, approximate Burgers flows with convergent initial measures converge
weakly at every time: no mass escapes to infinity. -/
private lemma exists_tendsto_of_ultrafilter {U : Ultrafilter ι} (hU : (U : Filter ι) ≤ l)
    {ν₀ : ProbabilityMeasure ℝ} (h₀ : Tendsto (fun i ↦ μs i 0) U (𝓝 ν₀)) (t : ℝ≥0) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto (fun i ↦ μs i t) U (𝓝 ν) := by
  have hex (z : ℂ) (hz : 0 < z.im) :
      ∃ a, Tendsto (fun i ↦ resolventTransform (μs i t : Measure ℝ) z) U (𝓝 a) := by
    obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) |z.im|⁻¹).ultrafilter_le_nhds'
      (U.map fun i : ι ↦ resolventTransform (μs i t : Measure ℝ) z)
      (Ultrafilter.mem_map.2 <| univ_mem' fun i ↦ by
        simpa using norm_resolventTransform_le (μ := (μs i t : Measure ℝ)) hz.ne')
    exact ⟨a, ha⟩
  choose! g hg using hex
  refine ProbabilityMeasure.exists_tendsto_of_tendsto_resolventTransform (g := g) ?_ hg
  -- The limit `g` is asymptotic to the transform of `ν₀` on the imaginary axis.
  have hdiff : Tendsto (fun y : ℝ ↦
      y * I * (g (y * I) - resolventTransform (ν₀ : Measure ℝ) (y * I))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun y : ℝ ↦ (y ^ 2)⁻¹ * (t : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).mul_const (t : ℝ)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hb := norm_sub_le_of_tendsto_resolventTransform hD
      (fun z hzD hz ↦ (herr z hzD hz).mono hU) hg (fun z hz ↦
        ProbabilityMeasure.tendsto_resolventTransform_of_tendsto h₀ hz.ne') (z := y * I)
        (by simpa using hy)
    calc ‖(y : ℂ) * I * (g (y * I) - resolventTransform (ν₀ : Measure ℝ) (y * I))‖
        = y * ‖g (y * I) - resolventTransform (ν₀ : Measure ℝ) (y * I)‖ := by simp [abs_of_pos hy]
      _ ≤ y * ((y ^ 3)⁻¹ * t) := by gcongr; simpa using hb
      _ = (y ^ 2)⁻¹ * t := by field_simp
  simpa [mul_sub] using hdiff.add (tendsto_mul_I_mul_resolventTransform (μ := (ν₀ : Measure ℝ)))

include hD hint herr in
/-- If approximate Burgers flows converge weakly at time `t`, then the integrands
`m_s(z) ∂_z m_s(z)` of the equation converge jointly in the index and in `s → t`. -/
private lemma tendsto_prod_resolventTransform_mul_deriv {t : ℝ≥0} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto (fun i ↦ μs i t) l (𝓝 ν)) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun p : ι × ℝ≥0 ↦ resolventTransform (μs p.1 p.2 : Measure ℝ) z *
      deriv (resolventTransform (μs p.1 p.2 : Measure ℝ)) z) (l ×ˢ 𝓝 t)
      (𝓝 (resolventTransform (ν : Measure ℝ) z * deriv (resolventTransform (ν : Measure ℝ)) z)) :=
  have hprod := tendsto_prod_nhds hD hint herr h
  (ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hprod hz.ne').mul <| by
    simpa using FiniteMeasure.tendsto_deriv_resolventTransform_of_tendsto
      ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν).comp hprod) hz.ne'

include hD hint herr in
/-- If approximate Burgers flows converge weakly at every time to `ν`, then the integrand
`m_s(z) ∂_z m_s(z)` of the equation for `ν` is continuous in time. -/
private lemma continuous_resolventTransform_mul_deriv [l.NeBot] {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (h : ∀ t, Tendsto (fun i ↦ μs i t) l (𝓝 (ν t))) {z : ℂ} (hz : 0 < z.im) :
    Continuous fun s : ℝ≥0 ↦
      resolventTransform (ν s : Measure ℝ) z * deriv (resolventTransform (ν s : Measure ℝ)) z :=
  continuousOn_univ.1 <| TauCeti.continuousOn_of_tendsto_prod (l := l) (G := fun i s ↦
    resolventTransform (μs i s : Measure ℝ) z * deriv (resolventTransform (μs i s : Measure ℝ)) z)
      fun t _ ↦ by
    simpa only [nhdsWithin_univ] using
      tendsto_prod_resolventTransform_mul_deriv hD hint herr (h t) hz

include hD hint herr in
/-- A weak limit, at every time, of approximate Burgers flows is a Burgers flow. -/
private lemma isBurgersFlow_of_tendsto [l.NeBot] {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (h : ∀ t, Tendsto (fun i ↦ μs i t) l (𝓝 (ν t))) :
    IsBurgersFlow fun t ↦ (ν t : Measure ℝ) := by
  have hqc {z : ℂ} (hz : 0 < z.im) : Continuous fun s : ℝ ↦
      resolventTransform (ν s.toNNReal : Measure ℝ) z *
        deriv (resolventTransform (ν s.toNNReal : Measure ℝ)) z :=
    (continuous_resolventTransform_mul_deriv hD hint herr h hz).comp continuous_real_toNNReal
  refine isBurgersFlow_iff.2 fun z hz t ↦ ⟨(hqc hz).intervalIntegrable _ _, ?_⟩
  -- Both sides are continuous in `z`, so it suffices to prove the equation on `D`.
  have hcont (s : ℝ≥0) : ContinuousAt (resolventTransform (ν s : Measure ℝ)) z :=
    continuousAt_resolventTransform_of_im_ne_zero hz.ne'
  have hcontq := continuousAt_integral_resolventTransform_mul_deriv
    (ρ := fun s ↦ (ν s : Measure ℝ)) hz (b := t) fun w hw ↦ (hqc hw).aestronglyMeasurable
  have hzD := mem_closure_iff_nhdsWithin_neBot.1 (setOf_im_pos_subset_closure_inter hD hz)
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{z : ℂ | 0 < z.im} ∩ D] z)
    ((hcont t).tendsto.mono_left nhdsWithin_le_nhds)
    (((hcont 0).add hcontq).tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [eventually_mem_nhdsWithin] with w ⟨hw, hwD⟩
  rw [mem_ofPred_eq] at hw
  have hT (s : ℝ≥0) := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto (h s) hw.ne'
  -- The integrands converge uniformly on `[0, t]`, so the integrals converge.
  have hunif := (isCompact_uIcc (a := 0) (b := (t : ℝ))).tendstoUniformlyOn_comp_of_forall_tendsto
    (F := fun i (s : ℝ) ↦ resolventTransform (μs i s.toNNReal : Measure ℝ) w *
      deriv (resolventTransform (μs i s.toNNReal : Measure ℝ)) w -
      resolventTransform (ν s.toNNReal : Measure ℝ) w *
        deriv (resolventTransform (ν s.toNNReal : Measure ℝ)) w) (f := 0) (l := l)
    (fun s _ ↦ by
      simpa [Function.comp_def] using
        ((tendsto_prod_resolventTransform_mul_deriv hD hint herr (h s.toNNReal) hw).comp
          (tendsto_id.prodMap (continuous_real_toNNReal.tendsto s))).sub
          (((hqc hw).tendsto s).comp (tendsto_snd (f := l))))
    (fun _ hu ↦ .of_forall fun _ _ _ ↦ refl_mem_uniformity hu) (mapsTo_id _)
  have hI := tendsto_sub_nhds_zero_iff.1
    ((hunif.tendsto_intervalIntegral_nhds_zero (μ := volume)).congr' <| (hint w hwD hw t).mono
      fun i hi ↦ intervalIntegral.integral_sub hi ((hqc hw).intervalIntegrable _ _))
  have h₀ := tendsto_nhds_unique ((herr w hwD hw).tendsto_at t) (((hT t).sub (hT 0)).sub hI)
  rw [Pi.add_apply]
  linear_combination -h₀

end Approximate

variable {μ : ℝ≥0 → ProbabilityMeasure ℝ}

/-- A Burgers flow of probability measures is weakly continuous in time. -/
theorem IsBurgersFlow.continuous (hμ : IsBurgersFlow fun t ↦ (μ t : Measure ℝ)) :
    Continuous μ :=
  (ProbabilityMeasure.isEmbedding_resolventTransform (fun _ hz ↦ (mem_ofPred_eq ▸ hz).ne')
    subset_closure).continuous_iff.2 (continuous_pi fun z ↦
      hμ.continuous_resolventTransform z.property)

/-- **Stability of Burgers flows.** Let `D` be a set whose closure contains the upper half-plane.
Let `μs i` be families of probability measures whose transforms `m_t(z)` solve the Burgers
equation at every `z ∈ D` in the upper half-plane up to an error that tends to `0` locally
uniformly in time:
`m_t(z) - m_0(z) - ∫₀ᵗ m_s(z) ∂_z m_s(z) ds → 0`, with an eventually integrable integrand on each
`[0, t]`. If the initial measures `μs i 0` converge weakly to the initial measure of a Burgers flow
`μ` of probability measures, then `μs i t → μ t` in the Lévy–Prokhorov metric, locally uniformly in
`t ≥ 0`. -/
theorem IsBurgersFlow.tendstoLocallyUniformly_of_approx
    (hμ : IsBurgersFlow fun t ↦ (μ t : Measure ℝ)) {D : Set ℂ}
    (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
    (hint : ∀ z ∈ D, 0 < z.im → ∀ t : ℝ≥0, ∀ᶠ i in l,
      IntervalIntegrable (fun s : ℝ ↦ resolventTransform (μs i s.toNNReal : Measure ℝ) z *
        deriv (resolventTransform (μs i s.toNNReal : Measure ℝ)) z) volume 0 t)
    (herr : ∀ z ∈ D, 0 < z.im → TendstoLocallyUniformly (fun i (t : ℝ≥0) ↦
      resolventTransform (μs i t : Measure ℝ) z - resolventTransform (μs i 0 : Measure ℝ) z -
        ∫ s in (0 : ℝ)..t, resolventTransform (μs i s.toNNReal : Measure ℝ) z *
          deriv (resolventTransform (μs i s.toNNReal : Measure ℝ)) z) (fun _ ↦ 0) l)
    (h₀ : Tendsto (fun i ↦ μs i 0) l (𝓝 (μ 0))) :
    TendstoLocallyUniformly (fun i t ↦ LevyProkhorov.ofMeasure (μs i t))
      (fun t ↦ LevyProkhorov.ofMeasure (μ t)) l := by
  -- Every limit along an ultrafilter is a Burgers flow with initial measure `μ 0`.
  have hlim (t : ℝ≥0) : Tendsto (fun i ↦ μs i t) l (𝓝 (μ t)) := by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
    choose ν hν using exists_tendsto_of_ultrafilter hD herr hU (h₀.mono_left hU)
    have hflow := isBurgersFlow_of_tendsto hD (fun z hzD hz t ↦ (hint z hzD hz t).filter_mono hU)
      (fun z hzD hz ↦ (herr z hzD hz).mono hU) hν
    have heq := hflow.eq hμ (congrArg _ (tendsto_nhds_unique (hν 0) (h₀.mono_left hU)))
    rw [← ProbabilityMeasure.toMeasure_injective (congrFun heq t)]
    exact hν t
  have hprod (t : ℝ≥0) := tendsto_prod_nhds hD hint herr (hlim t)
  exact tendstoLocallyUniformlyOn_univ.1 <|
    (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp hμ.continuous).continuousOn).2
      fun t _ ↦ (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto _).comp (hprod t)

/-- **Continuous dependence of Burgers flows on the initial measure.** If the initial measures of
Burgers flows `μs i` of probability measures converge weakly to that of a Burgers flow `μ` of
probability measures, then `μs i t → μ t` in the Lévy–Prokhorov metric, locally uniformly in
`t ≥ 0`. -/
theorem IsBurgersFlow.tendstoLocallyUniformly
    (hμ : IsBurgersFlow fun t ↦ (μ t : Measure ℝ))
    (hμs : ∀ᶠ i in l, IsBurgersFlow fun t ↦ (μs i t : Measure ℝ))
    (h₀ : Tendsto (fun i ↦ μs i 0) l (𝓝 (μ 0))) :
    TendstoLocallyUniformly (fun i t ↦ LevyProkhorov.ofMeasure (μs i t))
      (fun t ↦ LevyProkhorov.ofMeasure (μ t)) l := by
  refine hμ.tendstoLocallyUniformly_of_approx subset_closure
    (fun z _ hz t ↦ hμs.mono fun i hi ↦ hi.intervalIntegrable hz t)
    (fun z _ hz u hu t ↦ ⟨univ, univ_mem, hμs.mono fun i hi s _ ↦ ?_⟩) h₀
  dsimp only
  rw [hi.resolventTransform_eq hz s, add_sub_cancel_left, sub_self]
  exact refl_mem_uniformity hu

end TauCeti.Probability
