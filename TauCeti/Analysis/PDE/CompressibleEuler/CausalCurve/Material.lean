/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.ODE.Maximal
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Integral

/-!
# Material curves in domains of dependence

The *material curves* of a cone field `κ = (c, v)` on the spacetime `ℝ × E` are the solutions of
`x' = v (t, x)`. They are the causal curves of the cone field `(0, v)`, whose cones are single
velocities (`TauCeti.CompressibleEuler.isCausalCurve_zero_iff`), and they are causal for `κ` when
`c ≥ 0`.

Let `D ⊆ [t₀, ∞) × E` be a half-space domain, let `κ` be continuous on `D` with `c ≥ 0` and `v`
locally Lipschitz, and let `p` lie in the domain of dependence in `D` of a set `S` of points at the
time `t₀`. Then the material curve through `p` runs back in `D` to the time `t₀`, where it starts in
`S` (`TauCeti.CompressibleEuler.exists_material_curve_of_mem_futureDomainOfDependence`). No bound on
`v` is assumed: a material curve which cannot be continued to the time `t₀` is a past-inextendible
causal curve of `κ` which misses `S`.

## References

* Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*, Surveys of
  Modern Mathematics 9, 2014 (arXiv:1212.2867): the transport of entropy along material curves and
  the domains of dependence of initial data.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : ℝ × E → ℝ × E} {v : ℝ × E → E}
  {D S : Set (ℝ × E)} {p : ℝ × E} {J : Set ℝ} {x : ℝ → E} {t₀ : ℝ}

/-- A causal curve of the cone field `(0, v)` with `v` continuous has the velocity `v` at every
time. -/
theorem IsCausalCurve.hasDerivWithinAt [CompleteSpace E]
    (hx : IsCausalCurve (fun q ↦ (0, v q)) D J x) (hv : ContinuousOn v D) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt x (v (t, x t)) J t := by
  have hκ : ContinuousOn (fun q ↦ ((0 : ℝ), v q)) D := continuousOn_const.prodMk hv
  have hcont : ContinuousOn (fun r ↦ v (r, x r)) J := (hx.continuousOn_comp hκ).snd
  -- The increments of the curve are the integrals of the continuous function `r ↦ v (r, x r)`.
  have hint {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
      x b - x a = ∫ r in a..b, v (r, x r) := by
    have h := hx.norm_sub_sub_integral_le hκ ha hb hab
    simp only [intervalIntegral.integral_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hint' : ∀ s ∈ J, x s = x t + ∫ r in t..s, v (r, x r) := fun s hs ↦ by
    rcases le_total t s with h | h
    · rw [← hint ht hs h]
      abel
    · rw [intervalIntegral.integral_symm, ← hint hs ht h]
      abel
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball J).mem_iff.1
    ((hcont t ht).eventually (Metric.closedBall_mem_nhds (v (t, x t)) hε))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s hs hsδ
  have hsub : uIcc t s ⊆ Metric.ball t δ ∩ J := subset_inter
    ((convex_ball t δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hsδ)
    (hx.ordConnected.uIcc_subset ht hs)
  have hi : IntervalIntegrable (fun r ↦ v (r, x r)) volume t s :=
    (hcont.mono (hsub.trans inter_subset_right)).intervalIntegrable
  rw [hint' s hs, add_sub_cancel_left, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub hi intervalIntegrable_const, Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
  simpa [dist_eq_norm] using hball (hsub (uIoc_subset_uIcc hr))

/-- **Material curves.** For a continuous velocity field `v`, the causal curves of the cone field
`(0, v)` are the solutions of `x' = v (t, x)`. -/
theorem isCausalCurve_zero_iff [CompleteSpace E] (hv : ContinuousOn v D) :
    IsCausalCurve (fun q ↦ (0, v q)) D J x ↔ J.OrdConnected ∧ (∀ t ∈ J, (t, x t) ∈ D) ∧
      ∀ t ∈ J, HasDerivWithinAt x (v (t, x t)) J t := by
  refine ⟨fun h ↦ ⟨h.ordConnected, h.mem, fun t ht ↦ h.hasDerivWithinAt hv ht⟩,
    fun ⟨hJ, hD, hx⟩ ↦ ⟨hJ, hD, fun t ht ↦ ?_, ?_⟩⟩
  · have hcont : ContinuousOn (fun r ↦ v (r, x r)) J := hv.comp
      (continuousOn_id.prodMk fun r hr ↦ (hx r hr).continuousWithinAt) hD
    obtain ⟨ε, hε, hball⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball J).mem_iff.1
      ((hcont t ht).nnNorm.eventually_le_const (lt_add_one _))
    exact ⟨_, _, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε))
      self_mem_nhdsWithin,
      ((convex_ball t ε).inter hJ.convex).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun r hr ↦ (hx r hr.2).mono inter_subset_right) fun r hr ↦ hball hr⟩
  · filter_upwards [hJ.convex.ae_mem_interior] with t ht htJ
    have hn : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 (ht htJ)
    refine ⟨(hx t htJ).differentiableWithinAt, ?_⟩
    rw [derivWithin_of_mem_nhds hn, ((hx t htJ).hasDerivAt hn).deriv, sub_self, norm_zero]

/-- A past causal curve of `(0, v)` on an interval `J`, all of whose times are later than `a`, can
be continued to the time `a` if some continuous curve in `D` agrees with it on `J` and is defined at
the time `a`. -/
private theorem IsPastCausalCurve.insert_left {κ' : ℝ × E → ℝ × E} {J' : Set ℝ} {y : ℝ → E} {a : ℝ}
    (hx : IsPastCausalCurve κ D p J x) (hy : IsPastCausalCurve κ' D p J' y) (hJ : J ⊆ J')
    (hyx : EqOn y x J) (ha : a ∈ J') (haJ : ∀ t ∈ J', a < t → t ∈ J) :
    IsPastCausalCurve κ D p (J' ∩ Ici a) y := by
  have hap : a ≤ p.1 := hy.isGreatest.2 ha
  refine ⟨⟨hy.ordConnected.inter ordConnected_Ici, fun t ht ↦ hy.mem t ht.1,
    hy.locallyLipschitzOn.mono inter_subset_left, ?_⟩,
    ⟨⟨hy.isGreatest.1, hap⟩, fun t ht ↦ hy.isGreatest.2 ht.1⟩, hy.apply_fst⟩
  filter_upwards [hx.ae_norm_sub_le, Measure.ae_ne volume a] with t ht hta htJ'
  have hat : a < t := lt_of_le_of_ne htJ'.2 hta.symm
  have htJ : t ∈ J := haJ t htJ'.1 hat
  have hset : J =ᶠ[𝓝 t] (J' ∩ Ici a : Set ℝ) := by
    filter_upwards [Ioi_mem_nhds hat] with s hs
    exact ⟨fun h ↦ ⟨hJ h, le_of_lt hs⟩, fun h ↦ haJ s h.1 hs⟩
  obtain ⟨hd, hw⟩ := ht htJ
  refine ⟨(differentiableWithinAt_congr_set hset).1 (hd.congr hyx (hyx htJ)), ?_⟩
  rwa [← derivWithin_congr_set hset, derivWithin_congr hyx (hyx htJ), hyx htJ]

/-- A material curve in a neighbourhood `D` of its earliest point `(a, x a)` can be continued to
earlier times. -/
private theorem IsPastCausalCurve.exists_extension [CompleteSpace E] {a : ℝ}
    (hx : IsPastCausalCurve (fun q ↦ (0, v q)) D p J x) (ha : IsLeast J a)
    (hD : D ∈ 𝓝 (a, x a)) (hv : LocallyLipschitzOn D v) :
    ∃ b < a, ∃ y, IsPastCausalCurve (fun q ↦ (0, v q)) D p (Icc b a ∪ J) y ∧ EqOn y x J := by
  -- A solution through `(a, x a)` on an open interval around `a`.
  obtain ⟨z, b, c, hz, hza, haI, -⟩ := mem_odeMaximalInterval.1 <|
    (self_mem_odeMaximalInterval_iff isOpen_interior (hv.continuousOn.mono interior_subset)
      fun q hq ↦ by
        obtain ⟨K, s, hs, hK⟩ := hv (interior_subset hq)
        rw [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hq)] at hs
        exact ⟨K, s, hs, fun r x hx y hy ↦ by simpa [Prod.edist_eq] using hK hx hy⟩).2 <|
      mem_interior_iff_mem_nhds.2 hD
  obtain ⟨b', hb', hba⟩ := exists_between haI.1
  have hsub : Icc b' a ⊆ Ioo b c := fun t ht ↦ ⟨hb'.trans_le ht.1, ht.2.trans_lt haI.2⟩
  have hzx : IsCausalCurve (fun q ↦ (0, v q)) D (Icc b' a) z :=
    (isCausalCurve_zero_iff hv.continuousOn).2 ⟨ordConnected_Icc,
      fun t ht ↦ interior_subset (hz t (hsub ht)).2,
      fun t ht ↦ (hz t (hsub ht)).1.hasDerivWithinAt⟩
  -- Follow `z` up to the time `a`, and `x` from then on.
  classical
  have hyx : EqOn (fun t ↦ if t < a then z t else x t) x J := fun t ht ↦
    ite_eq_right (ha.2 ht).not_gt
  have hyz : EqOn (fun t ↦ if t < a then z t else x t) z (Icc b' a) := fun t ht ↦ by
    rcases ht.2.lt_or_eq with h | rfl
    · exact ite_eq_left h
    · simp [hza]
  refine ⟨b', hba, _, ⟨(hzx.congr hyz).union (hx.toIsCausalCurve.congr hyx) (isGreatest_Icc hba.le)
    ha, ⟨.inr hx.isGreatest.1, ?_⟩, (hyx hx.isGreatest.1).trans hx.apply_fst⟩, hyx⟩
  rintro t (ht | ht)
  · exact ht.2.trans (ha.2 hx.isGreatest.1)
  · exact hx.isGreatest.2 ht

/-- **Inextendible material curves are inextendible causal curves.** Let `κ = (c, v)` be a cone
field on a half-space domain `D ⊆ [t₀, ∞) × E` with `v` locally Lipschitz. A material curve in `D`
which cannot be continued into the past as a material curve, and which does not reach the time `t₀`,
cannot be continued as a causal curve of `κ` either. -/
theorem IsPastInextendible.of_material_curve [CompleteSpace E] (hD : IsHalfSpaceDomain t₀ D)
    (hv : LocallyLipschitzOn D fun q ↦ (κ q).2)
    (hx : IsPastCausalCurve (fun q ↦ (0, (κ q).2)) D p J x)
    (hinext : IsPastInextendible (fun q ↦ (0, (κ q).2)) D p J x) (ht₀ : t₀ ∉ J) :
    IsPastInextendible κ D p J x := by
  rw [isPastInextendible_iff] at hinext ⊢
  intro J' y hy hJ hyx
  refine Subset.antisymm (fun t ht ↦ ?_) hJ
  by_contra htJ
  have hp : p.1 ∈ J := hx.isGreatest.1
  -- The left end `a` of `J` is a time of the longer curve.
  have hbelow : ∀ s ∈ J, t < s := fun s hs ↦ lt_of_not_ge fun h ↦
    htJ (hx.ordConnected.out hs hp ⟨h, hy.isGreatest.2 ht⟩)
  have hbdd : BddBelow J := ⟨t, fun s hs ↦ (hbelow s hs).le⟩
  have hta : t ≤ sInf J := le_csInf ⟨_, hp⟩ fun s hs ↦ (hbelow s hs).le
  have hlt : ∀ s ∈ J', sInf J < s → s ∈ J := fun s hs h ↦ by
    obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt ⟨_, hp⟩ h
    exact hx.ordConnected.out hr hp ⟨hrs.le, hy.isGreatest.2 hs⟩
  have haJ' : sInf J ∈ J' := hy.ordConnected.out ht hy.isGreatest.1 ⟨hta, csInf_le hbdd hp⟩
  -- By continuity the curve is a material curve up to the time `a`, so `a ∈ J`.
  have haJ : sInf J ∈ J := (hinext _ _ (hx.insert_left hy hJ hyx haJ' hlt)
    (fun s hs ↦ ⟨hJ hs, csInf_le hbdd hs⟩) hyx).subset ⟨haJ', le_rfl⟩
  -- As `a > t₀`, the material curve can be continued beyond `a`.
  have hat₀ : t₀ < sInf J := lt_of_le_of_ne (hD.le_fst (hx.mem _ haJ)) fun h ↦ ht₀ (h ▸ haJ)
  obtain ⟨b, hb, z, hz, hzx⟩ := hx.exists_extension ⟨haJ, fun s hs ↦ csInf_le hbdd hs⟩
    (hD.mem_nhds (hx.mem _ haJ) hat₀) hv
  have hbJ : b ∈ J := hinext _ _ hz subset_union_right hzx ▸ .inl ⟨le_rfl, hb.le⟩
  exact hb.not_ge (csInf_le hbdd hbJ)

/-- **Material curves reach the data.** Let `κ = (c, v)` be a cone field on a half-space domain
`D ⊆ [t₀, ∞) × E` with `c ≥ 0` and `v` locally Lipschitz, and let `p` lie in the domain of
dependence in `D` of a set `S` of points at the time `t₀`. Then there is a solution `x` in `D` of
`x' = v (t, x)` on `[t₀, p.1]` which ends at `p` and starts in `S`. -/
theorem exists_material_curve_of_mem_futureDomainOfDependence [CompleteSpace E]
    (hD : IsHalfSpaceDomain t₀ D) (hc : ∀ q ∈ D, 0 ≤ (κ q).1)
    (hv : LocallyLipschitzOn D fun q ↦ (κ q).2) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) :
    ∃ x : ℝ → E, x p.1 = p.2 ∧ (t₀, x t₀) ∈ S ∧ (∀ t ∈ Icc t₀ p.1, (t, x t) ∈ D) ∧
      ∀ t ∈ Icc t₀ p.1, HasDerivWithinAt x (κ (t, x t)).2 (Icc t₀ p.1) t := by
  obtain ⟨J, x, -, -, hx, hinext⟩ := (isPastCausalCurve_singleton (fun q ↦ (0, (κ q).2))
    (futureDomainOfDependence_subset hp)).exists_isPastInextendible
  have hxκ : IsPastCausalCurve κ D p J x :=
    hx.mono_cone fun q hq ↦ by simpa using hc q hq
  have hinextκ : IsPastInextendible κ D p J x := by
    by_cases ht₀ : t₀ ∈ J
    · exact hxκ.isPastInextendible_of_mem hD.subset ht₀
    · exact hinext.of_material_curve hD hv hx ht₀
  obtain ⟨rfl, hxS⟩ :=
    hinextκ.eq_Icc_and_mem_of_mem_futureDomainOfDependence hxκ hD.subset hS hp
  exact ⟨x, hx.apply_fst, hxS, hx.mem, fun t ht ↦ hx.hasDerivWithinAt hv.continuousOn ht⟩

end TauCeti.CompressibleEuler
