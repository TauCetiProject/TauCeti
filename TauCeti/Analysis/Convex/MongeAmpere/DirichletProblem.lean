/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.DirichletEnvelope
import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.Gauge.Translate
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.MongeAmpere.Convergence
import TauCeti.Analysis.Convex.Radial.Projection
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric.FiniteNet
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Existence for the Monge–Ampère Dirichlet problem

Let `Ω` be a bounded open subset of a finite-dimensional real inner product space of positive
dimension, and let `ν` be a finite Borel measure carried by `Ω`. This file solves the Dirichlet
problem `MA_u = ν` in `Ω`, `u = g` on `frontier Ω`, in the class of functions convex on `Ω` and
continuous on the closure, where `MA_u` is the Aleksandrov Monge–Ampère measure of `u` extended by
`⊤` off `Ω`:

* for boundary data given by a function `g` convex on `Ω` and continuous on the closure
  (`TauCeti.exists_mongeAmpereMeasure_eq_of_convexOn`);
* for arbitrary continuous boundary data when the closure of `Ω` is strictly convex
  (`TauCeti.exists_mongeAmpereMeasure_eq_of_strictConvex_closure`).

Uniqueness is `TauCeti.eqOn_of_mongeAmpereMeasure_eq_of_eqOn_frontier`.

## Outline of the proof

*Finite atomic data.* Let `ν` be carried by a finite subset of `Ω`. The sum of `g` and of multiples
of gauges of `Ω` centred at the atoms is a subsolution with boundary values `g`
(`TauCeti.exists_convexOn_le_mongeAmpereMeasure_singleton`), so the envelope of
`TauCeti.dirichletSubsolutions` is the largest subsolution. The largest subsolution `u` has
Monge–Ampère measure exactly `ν`
(`TauCeti.mongeAmpereMeasure_eq_of_forall_mem_dirichletSubsolutions_le`). Indeed almost every slope
supports `u` at no more than one point `x` of the closure. If `x` is not an atom, or if it is an
atom at which `MA_u` has more mass than `ν`, then replacing `u` near `x` by a convex combination of
`u` with the supporting plane, slightly raised, gives a larger subsolution.

*General data.* A finite measure `ν` is approximated by finite atomic measures of no larger mass.
The corresponding solutions `F k` have a common lower bound `g - φ`, where `φ` is a multiple of the
power `1 / n` of the distance to the complement: `F k` lies above the sum of `g` and of the
zero-boundary solution, which Aleksandrov's maximum principle bounds below. They are bounded above
near the frontier by convexity along rays (`TauCeti.eventually_forall_convexOn_lt`). A subsequence
converges locally uniformly in `Ω`, these bounds give the boundary values and continuity on the
closure, and `TauCeti.mongeAmpereMeasure_eq_of_tendstoLocallyUniformlyOn` identifies the measure of
the limit.

*Strictly convex closure.* Continuous data `g` on the frontier are the frontier values of the
supremum of the convex functions at most `g` there
(`TauCeti.exists_convexOn_continuousOn_eqOn_frontier`), because at each frontier point some affine
function is at most `g` on the frontier and close to `g` at that point.

## References

* D. Hartenstine, *The Dirichlet problem for the Monge–Ampère equation in convex (but not strictly
  convex) domains*, Electron. J. Differential Equations 2006 (2006), no. 138, Theorems 1.1 and 2.1.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, Progress in Nonlinear Differential Equations and
  their Applications 44, Birkhäuser, 2001, Theorem 1.6.2.
* G. De Philippis, A. Figalli, *The Monge–Ampère equation and its link to optimal transportation*,
  arXiv:1310.6167v1, Theorem 2.9.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {ν : Measure E}
  {g : E → ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)]

omit [MeasurableSpace E] [BorelSpace E] [DecidablePred (· ∈ Ω)] in
/-- A plane touching `u` on `closure Ω` only at `x ∈ Ω` stays below `u` by a positive margin on the
frontier and on a finite set of other points of `Ω`. -/
private theorem exists_pos_forall_add_inner_add_le (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {F : Set E} (hF : F.Finite) (hFΩ : F ⊆ Ω) {u : E → ℝ} (hu : ContinuousOn u (closure Ω))
    {x p : E} (hx : x ∈ Ω) (hp : ∀ y ∈ closure Ω, y ≠ x → u x + inner ℝ (y - x) p < u y) :
    ∃ ε > 0, ∀ y ∈ frontier Ω ∪ F \ {x}, u x + inner ℝ (y - x) p + ε ≤ u y := by
  have hK : IsCompact (frontier Ω ∪ F \ {x}) := (hb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure).union hF.sdiff.isCompact
  have hKcl : frontier Ω ∪ F \ {x} ⊆ closure Ω :=
    union_subset frontier_subset_closure (sdiff_subset.trans (hFΩ.trans subset_closure))
  have hKx (y : E) (hy : y ∈ frontier Ω ∪ F \ {x}) : y ≠ x := by
    rintro rfl
    exact hy.elim (fun h => h.2 (hΩ.interior_eq.symm ▸ hx)) fun h => h.2 rfl
  have hc : ContinuousOn (fun y => u y - (u x + inner ℝ (y - x) p)) (frontier Ω ∪ F \ {x}) :=
    (hu.mono hKcl).sub (by fun_prop)
  obtain ⟨ε, hε, h⟩ := hK.exists_forall_le' hc
    fun y hy => sub_pos.2 (hp y (hKcl hy) (hKx y hy))
  exact ⟨ε, hε, fun y hy => by linarith [h y hy]⟩

/-- **Raising a subsolution at a point.** Let the datum `ν` be carried by a finite subset of `Ω`,
let `u` be a subsolution, and let a plane touch `u` on `closure Ω` only at `x ∈ Ω`. If a multiple
`(1 - δ) ^ n` of the mass of `MA_u` at `x`, with `0 < δ < 1`, is still at least `ν {x}`, then some
subsolution is larger than `u` at `x`: the maximum of `u` and of a convex combination of `u` with
the plane, slightly raised. -/
private theorem exists_mem_dirichletSubsolutions_lt (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {F : Set E} (hF : F.Finite) (hFΩ : F ⊆ Ω) (hν : ν Fᶜ = 0)
    {u : E → ℝ} (hu : u ∈ dirichletSubsolutions μ ν g Ω) {x p : E} (hx : x ∈ Ω)
    (hp : ∀ y ∈ closure Ω, y ≠ x → u x + inner ℝ (y - x) p < u y) {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    (hm : ν {x} ≤ ENNReal.ofReal ((1 - δ) ^ finrank ℝ E) *
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) {x}) :
    ∃ v ∈ dirichletSubsolutions μ ν g Ω, u x < v x := by
  rw [mem_dirichletSubsolutions] at hu
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ.2
  have hu' := hu.1.subset subset_closure hΩc
  obtain ⟨ε, hε, hKε⟩ := exists_pos_forall_add_inner_add_le hΩ hb hF hFΩ hu.2.1 hx hp
  set ℓ : E →ₗ[ℝ] ℝ := δ • (innerₗ E p)
  set w : E → ℝ := fun y => (1 - δ) * u y + ℓ y + δ * (u x - inner ℝ p x + ε) with hw
  have hwy (y : E) : w y = (1 - δ) * u y + δ * (u x + inner ℝ (y - x) p + ε) := by
    rw [real_inner_comm, inner_sub_right]
    simp only [hw, ℓ, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]
    ring
  have hwc : ConvexOn ℝ (closure Ω) w :=
    ((hu.1.smul hδ'.le).add (ℓ.convexOn hΩc.closure)).add_const _
  have hwK (y : E) (hy : y ∈ frontier Ω ∪ F \ {x}) : w y ≤ u y := by
    rw [hwy]
    nlinarith [hKε y hy, hδ.1]
  have hwx : u x < w x := by
    rw [hwy, sub_self, inner_zero_left]
    nlinarith [hδ.1]
  have hw' := hwc.subset subset_closure hΩc
  refine ⟨u ⊔ w, (mem_dirichletSubsolutions _ _ _).2 ⟨hu.1.sup hwc, hu.2.1.sup
    (((hu.2.1.const_mul _).add ℓ.continuous_of_finiteDimensional.continuousOn).add
      continuousOn_const),
    fun z hz => sup_le (hu.2.2.1 z hz) ((hwK z (.inl hz)).trans (hu.2.2.1 z hz)),
    Measure.le_of_forall_singleton hF.countable hν fun y hy => ?_⟩, hwx.trans_le le_sup_right⟩
  by_cases hyx : y = x
  · subst hyx
    refine hm.trans (le_trans (le_of_eq ?_) (mongeAmpereMeasure_ite_le_of_le_of_eqOn μ hΩ hw'
      (hu'.sup hw') .rfl (fun _ _ => le_sup_right) (measurableSet_singleton y) ?_))
    · rw [hw, mongeAmpereMeasure_ite_add_linearMap μ (fun y => (1 - δ) * u y),
        mongeAmpereMeasure_ite_mul_of_pos μ hδ', smul_apply, smul_eq_mul]
    · rintro _ ⟨rfl, -⟩
      exact (sup_eq_right.2 hwx.le).symm
  · refine (hu.2.2.2 _).trans (mongeAmpereMeasure_ite_le_of_le_of_eqOn μ hΩ hu' (hu'.sup hw')
      .rfl (fun _ _ => le_sup_left) (measurableSet_singleton y) ?_)
    rintro _ ⟨rfl, -⟩
    exact (sup_eq_left.2 (hwK _ (.inr ⟨hy, hyx⟩))).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidablePred (· ∈ Ω)] in
/-- A slope supporting `u` at a point of an open set also supports it on the closure, when `u` is
continuous there. -/
private theorem add_inner_le_of_mem_closure {u : E → ℝ} (hu : ContinuousOn u (closure Ω))
    {x p : E} (hp : ∀ y ∈ Ω, u x + inner ℝ (y - x) p ≤ u y) :
    ∀ y ∈ closure Ω, u x + inner ℝ (y - x) p ≤ u y := fun _ hy =>
  ContinuousWithinAt.closure_le hy (by fun_prop) ((hu _ hy).mono subset_closure) hp

/-- Let the datum `ν` be carried by a finite subset of `Ω`, and let the subsolution `u` dominate
every subsolution in `Ω`. For almost every slope `p`, if `p` supports `u` at `x ∈ Ω`, then
`(1 - δ) ^ n * MA_u {x} < ν {x}` whenever `0 < δ < 1`. The exceptional slopes are those supporting
`u` at two points of `closure Ω`. -/
private theorem ae_forall_mul_mongeAmpereMeasure_singleton_lt (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {F : Set E} (hF : F.Finite) (hFΩ : F ⊆ Ω) (hν : ν Fᶜ = 0)
    {u : E → ℝ} (hu : u ∈ dirichletSubsolutions μ ν g Ω)
    (hmax : ∀ v ∈ dirichletSubsolutions μ ν g Ω, ∀ x ∈ Ω, v x ≤ u x) :
    ∀ᵐ p ∂μ, ∀ x ∈ Ω, (∀ y ∈ Ω, u x + inner ℝ (y - x) p ≤ u y) → ∀ δ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - δ) ^ finrank ℝ E) *
        mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) {x} < ν {x} := by
  classical
  have hu₀ := (mem_dirichletSubsolutions _ _ _).1 hu
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (measure_setOf_exists_ne_mem_subdifferential_eq_zero μ
      fun x => if x ∈ closure Ω then (u x : EReal) else ⊤)] with p hpN x hx hp δ hδ
  by_contra! hle
  have hcl := add_inner_le_of_mem_closure hu₀.2.1 hp
  have hstrict (y : E) (hy : y ∈ closure Ω) (hyx : y ≠ x) : u x + inner ℝ (y - x) p < u y := by
    refine (hcl y hy).lt_of_ne fun heq => hpN ⟨x, y, hyx.symm,
      (mem_subdifferential_ite_iff _ (subset_closure hx)).2 hcl,
      (mem_subdifferential_ite_iff _ hy).2 fun z hz => ?_⟩
    have h := hcl z hz
    simp only [innerₗ_apply_apply, ← heq, inner_sub_left] at h ⊢
    linarith
  obtain ⟨v, hv, hlt⟩ :=
    exists_mem_dirichletSubsolutions_lt μ hΩ hΩc hb hF hFΩ hν hu hx hstrict hδ hle
  exact hlt.not_ge (hmax v hv x hx)

/-- **Saturation of finite atomic data.** Let the datum `ν` be carried by a finite subset of `Ω`. A
subsolution that dominates every subsolution in `Ω` has Monge–Ampère measure exactly `ν`. -/
theorem mongeAmpereMeasure_eq_of_forall_mem_dirichletSubsolutions_le (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : Bornology.IsBounded Ω) {F : Set E} (hF : F.Finite) (hFΩ : F ⊆ Ω)
    (hν : ν Fᶜ = 0) {u : E → ℝ} (hu : u ∈ dirichletSubsolutions μ ν g Ω)
    (hmax : ∀ v ∈ dirichletSubsolutions μ ν g Ω, ∀ x ∈ Ω, v x ≤ u x) :
    mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) = ν := by
  have hae := ae_forall_mul_mongeAmpereMeasure_singleton_lt μ hΩ hΩc hb hF hFΩ hν hu hmax
  rw [mem_dirichletSubsolutions] at hu
  have hu' := hu.1.subset subset_closure hΩc
  refine le_antisymm (Measure.le_of_forall_singleton hF.countable ?_ fun x hx => ?_) hu.2.2.2
  · rw [mongeAmpereMeasure_ite_apply μ hΩ hu' .rfl hF.measurableSet.compl]
    refine measure_mono_null (iUnion₂_subset fun x hx p hp => ?_) (ae_iff.1 hae)
    refine fun h => ?_
    have h := h x hx.2 hp (1 / 2) (by norm_num)
    rw [measure_mono_null (singleton_subset_iff.2 hx.1) hν] at h
    exact not_lt_zero h
  · by_cases h0 : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) {x} = 0
    · rw [h0]
      exact zero_le
    have h0' := h0
    rw [mongeAmpereMeasure_ite_apply μ hΩ hu' .rfl (measurableSet_singleton x)] at h0'
    obtain ⟨p, hp, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h0' (ae_restrict_of_ae hae)
    simp only [singleton_inter_of_mem (hFΩ hx), mem_singleton_iff, iUnion_iUnion_eq_left] at hp
    have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal ((1 - δ) ^ finrank ℝ E) *
        mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) {x}) (𝓝[>] 0)
        (𝓝 (1 * mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) {x})) := by
      refine ENNReal.Tendsto.mul_const ?_ (.inl one_ne_zero)
      have hc : Continuous fun δ : ℝ => ENNReal.ofReal ((1 - δ) ^ finrank ℝ E) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
    exact (h x (hFΩ hx) hp δ hδ).le

variable [Nontrivial E]

/-- Balls of large radius have arbitrarily large Haar measure in positive dimension. -/
private theorem exists_le_measure_closedBall {m : ℝ≥0∞} (hm : m ≠ ∞) :
    ∃ r > 0, m ≤ μ (closedBall 0 r) := by
  have h : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1)) atTop (𝓝 ∞) := by
    rw [← ENNReal.top_mul (measure_ball_pos μ 0 one_pos).ne']
    exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal_atTop.comp
      (tendsto_pow_atTop finrank_pos.ne')) (.inl ENNReal.top_ne_zero)
  obtain ⟨r, hr, h0⟩ := ((h.eventually_const_le hm.lt_top).and (eventually_gt_atTop 0)).exists
  exact ⟨r, h0, by rwa [Measure.addHaar_closedBall μ 0 h0.le]⟩

/-- **A cone with zero boundary values and a prescribed mass at its vertex.** For a point `x` of a
bounded open convex set `Ω` and a finite mass `m`, some multiple of the gauge of `Ω` centred at `x`,
minus one, is convex and continuous, vanishes on the frontier, and has Monge–Ampère mass at least
`m` at `x`. -/
theorem exists_convexOn_le_mongeAmpereMeasure_singleton (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω) {m : ℝ≥0∞} (hm : m ≠ ∞) :
    ∃ c : E → ℝ, ConvexOn ℝ univ c ∧ Continuous c ∧ (∀ z ∈ frontier Ω, c z = 0) ∧
      m ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then (c y : EReal) else ⊤) {x} := by
  obtain ⟨r, hr, hmr⟩ := exists_le_measure_closedBall μ hm
  obtain ⟨R, hR, hΩR⟩ := hb.subset_closedBall_lt 0 x
  have hΩx := hΩ.mem_nhds hx
  have h0 := preimage_add_mem_nhds_zero hΩx
  have hconv := hΩc.translate_preimage_right x
  set G : E → ℝ := fun y => gauge ((x + ·) ⁻¹' Ω) (y - x)
  have hGc : ConvexOn ℝ univ G := by
    simpa [G, Function.comp_def] using
      (hconv.convexOn_gauge (absorbent_nhds_zero h0)).comp_affineMap
        (AffineMap.id ℝ E - AffineMap.const ℝ E x)
  have hG : Continuous G := (continuous_gauge hconv h0).comp (continuous_sub_right x)
  set c : E → ℝ := fun y => r * R * (G y + -1) with hc
  have hcc : ConvexOn ℝ univ c := (hGc.add_const (-1)).smul (mul_pos hr hR).le
  refine ⟨c, hcc, by fun_prop, fun z hz => ?_, hmr.trans ?_⟩
  · simp [hc, G, (gauge_preimage_add_sub_eq_one_iff_mem_frontier hΩc hΩx).2 hz]
  rw [mongeAmpereMeasure_ite_apply μ hΩ (hcc.subset (subset_univ _) hΩc) .rfl
    (measurableSet_singleton x)]
  simp only [singleton_inter_of_mem hx, mem_singleton_iff, iUnion_iUnion_eq_left]
  refine measure_mono fun p hp y _ => ?_
  have hle := le_gauge_preimage_add_of_subset_closedBall (x := y) hΩx hΩR
  have h1 : inner ℝ (y - x) p ≤ r * ‖y - x‖ := (real_inner_le_norm _ _).trans (by
    rw [mul_comm]
    gcongr
    exact mem_closedBall_zero_iff.1 hp)
  have h2 : r * ‖y - x‖ ≤ r * R * G y := by
    rw [mul_assoc]
    gcongr
    rwa [← div_le_iff₀' hR]
  simp only [hc, G, sub_self, gauge_zero] at h2 ⊢
  linarith

/-- For a finite datum `ν` carried by a finite subset of a bounded open convex `Ω`, some convex
function that vanishes on the frontier has Monge–Ampère measure at least `ν`. -/
private theorem exists_convexOn_le_mongeAmpereMeasure [IsFiniteMeasure ν] (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : Bornology.IsBounded Ω) {F : Set E} (hF : F.Finite) (hFΩ : F ⊆ Ω)
    (hν : ν Fᶜ = 0) :
    ∃ c : E → ℝ, ConvexOn ℝ univ c ∧ Continuous c ∧ (∀ z ∈ frontier Ω, c z = 0) ∧
      ν ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then (c y : EReal) else ⊤) := by
  suffices H : ∃ c : E → ℝ, ConvexOn ℝ univ c ∧ Continuous c ∧ (∀ z ∈ frontier Ω, c z = 0) ∧
      ∀ x ∈ F, ν {x} ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then (c y : EReal) else ⊤) {x} by
    obtain ⟨c, hc, hcc, hc0, h⟩ := H
    exact ⟨c, hc, hcc, hc0, Measure.le_of_forall_singleton hF.countable hν h⟩
  clear hν
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, convexOn_const 0 convex_univ, continuous_const, by simp, by simp⟩
  | @insert x F _ _ ih =>
    obtain ⟨c, hc, hcc, hc0, h⟩ := ih ((subset_insert x F).trans hFΩ)
    obtain ⟨d, hd, hdc, hd0, hx⟩ := exists_convexOn_le_mongeAmpereMeasure_singleton μ hΩ hΩc hb
      (hFΩ (mem_insert x F)) (measure_ne_top ν {x})
    have hc' := hc.subset (subset_univ _) hΩc
    have hd' := hd.subset (subset_univ _) hΩc
    refine ⟨c + d, hc.add hd, hcc.add hdc, fun z hz => by simp [hc0 z hz, hd0 z hz],
      forall_mem_insert.2 ⟨?_, fun y hy => (h y hy).trans
        (mongeAmpereMeasure_ite_singleton_le_add μ hΩ hc' hd' .rfl y)⟩⟩
    rw [add_comm]
    exact hx.trans (mongeAmpereMeasure_ite_singleton_le_add μ hΩ hd' hc' .rfl x)

/-- The Dirichlet problem for finite atomic data, with the lower bound used in the passage to the
limit: the solution lies above the sum of the boundary data and of any zero-boundary subsolution
for the same datum. -/
private theorem exists_mongeAmpereMeasure_eq_of_finite [IsFiniteMeasure ν] (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : Bornology.IsBounded Ω) (hg : ConvexOn ℝ (closure Ω) g)
    (hgc : ContinuousOn g (closure Ω)) {F : Set E} (hF : F.Finite) (hFΩ : F ⊆ Ω)
    (hν : ν Fᶜ = 0) :
    ∃ u : E → ℝ, ConvexOn ℝ (closure Ω) u ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω) ∧
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) = ν ∧
      ∀ c : E → ℝ, ConvexOn ℝ (closure Ω) c → ContinuousOn c (closure Ω) →
        (∀ z ∈ frontier Ω, c z ≤ 0) →
        ν ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then (c y : EReal) else ⊤) →
        ∀ x ∈ closure Ω, g x + c x ≤ u x := by
  have hgb : BddAbove (g '' frontier Ω) :=
    (hb.isCompact_closure.bddAbove_image hgc).mono (image_mono frontier_subset_closure)
  have hmem (c : E → ℝ) (hc : ConvexOn ℝ (closure Ω) c) (hcc : ContinuousOn c (closure Ω))
      (hc0 : ∀ z ∈ frontier Ω, c z ≤ 0)
      (hcν : ν ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then (c y : EReal) else ⊤)) :
      c + g ∈ dirichletSubsolutions μ ν g Ω :=
    (mem_dirichletSubsolutions _ _ _).2 ⟨hc.add hg, hcc.add hgc,
      fun z hz => by simpa using hc0 z hz,
      Measure.le_of_forall_singleton hF.countable hν fun x _ => (hcν _).trans
        (mongeAmpereMeasure_ite_singleton_le_add μ hΩ (hc.subset subset_closure hΩc)
          (hg.subset subset_closure hΩc) .rfl x)⟩
  obtain ⟨c, hc, hcc, hc0, hcν⟩ := exists_convexOn_le_mongeAmpereMeasure μ hΩ hΩc hb hF hFΩ hν
  have hcg := hmem c (hc.subset (subset_univ _) hΩc.closure) hcc.continuousOn
    (fun z hz => (hc0 z hz).le) hcν
  have h (z : E) (hz : z ∈ frontier Ω) (a : ℝ) (ha : a < g z) :
      ∃ w ∈ dirichletSubsolutions μ ν g Ω, a < w z := ⟨_, hcg, by simpa [hc0 z hz] using ha⟩
  have hU := dirichletSubsolutionEnvelope_mem μ ν hΩ hΩc hb hgb ⟨_, hcg⟩
    (continuousOn_closure_dirichletSubsolutionEnvelope μ ν hΩ hΩc hb
      (hgc.mono frontier_subset_closure) h)
  have hU' := (mem_dirichletSubsolutions _ _ _).1 hU
  refine ⟨dirichletSubsolutionEnvelope μ ν g Ω, hU'.1, hU'.2.1,
    eqOn_frontier_dirichletSubsolutionEnvelope μ ν hΩ hΩc hb hgb h,
    mongeAmpereMeasure_eq_of_forall_mem_dirichletSubsolutions_le μ hΩ hΩc hb hF hFΩ hν hU
      fun v hv x hx => le_dirichletSubsolutionEnvelope μ ν hΩ hΩc hb hgb hv (subset_closure hx),
    fun d hd hdc hd0 hdν x hx => ?_⟩
  rw [add_comm]
  exact le_dirichletSubsolutionEnvelope μ ν hΩ hΩc hb hgb (hmem d hd hdc hd0 hdν) hx

/-- **Aleksandrov's modulus at the frontier.** On a bounded open set `Ω` and for a finite mass bound
`m` there is a continuous function `φ`, zero on the frontier, such that `-φ ≤ v` on `Ω` for every
convex `v`, continuous on the closure and nonnegative on the frontier, with `MA_v Ω ≤ m`. It is a
multiple of the power `1 / n` of the distance to the complement. -/
private theorem exists_continuous_forall_neg_le (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {m : ℝ≥0∞} (hm : m ≠ ∞) :
    ∃ φ : E → ℝ, Continuous φ ∧ (∀ z ∈ frontier Ω, φ z = 0) ∧ ∀ v : E → ℝ, ConvexOn ℝ Ω v →
      ContinuousOn v (closure Ω) → (∀ z ∈ frontier Ω, 0 ≤ v z) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (v y : EReal) else ⊤) Ω ≤ m →
      ∀ x ∈ Ω, -φ x ≤ v x := by
  set n := finrank ℝ E
  have hn : n ≠ 0 := finrank_pos.ne'
  set β := μ (ball (0 : E) 1)
  have hβ : β ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hβ' : β ≠ ∞ := measure_ball_ne_top
  set A : ℝ := (2 ^ (n + 1) * ENNReal.ofReal (diam Ω ^ (n - 1)) * m / β).toReal
  have hA' : ENNReal.ofReal A = 2 ^ (n + 1) * ENNReal.ofReal (diam Ω ^ (n - 1)) * m / β :=
    ENNReal.ofReal_toReal (ENNReal.div_ne_top (by finiteness) hβ)
  refine ⟨fun x => (A * infDist x Ωᶜ) ^ (n : ℝ)⁻¹, ?_, fun z hz => ?_,
    fun v hv hvc hv0 hvm x hx => ?_⟩
  · exact (continuous_const.mul (continuous_infDist_pt _)).rpow_const fun _ => .inr (by positivity)
  · have hz' : z ∈ Ωᶜ := fun h => hz.2 (hΩ.interior_eq.symm ▸ h)
    simp [infDist_zero_of_mem hz', hn]
  · have hAd : 0 ≤ A * infDist x Ωᶜ := mul_nonneg ENNReal.toReal_nonneg infDist_nonneg
    rcases le_or_gt 0 (v x) with h0 | h0
    · exact (neg_nonpos.2 (by positivity)).trans h0
    have key := (ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure μ hΩ hb hv hvc hv0
      hx).trans (mul_le_mul_right hvm _)
    have h1 : ENNReal.ofReal ((-v x) ^ n) ≤ ENNReal.ofReal (A * infDist x Ωᶜ) := by
      rw [ENNReal.ofReal_pow (by linarith)]
      refine ((ENNReal.le_div_iff_mul_le (.inl hβ) (.inl hβ')).2 key).trans_eq ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hA', ENNReal.ofReal_mul (by positivity)]
      simp only [div_eq_mul_inv]
      ring
    have h2 := (ENNReal.ofReal_le_ofReal_iff hAd).1 h1
    have h3 := (Real.le_rpow_inv_iff_of_pos (x := -v x) (by linarith) hAd
      (Nat.cast_pos.2 finrank_pos)).2 (by rwa [Real.rpow_natCast])
    linarith

/-- Approximate solutions of the Dirichlet problem for a finite datum `ν` and convex boundary data
`g`. They have atomic data close to `ν`, and share the lower bound `g - φ`, where `φ` is continuous
and vanishes on the frontier. -/
private theorem exists_approximate_solutions [IsFiniteMeasure ν] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hν : ν Ωᶜ = 0) (hg : ConvexOn ℝ Ω g)
    (hgc : ContinuousOn g (closure Ω)) :
    ∃ (φ : E → ℝ) (F : ℕ → E → ℝ), Continuous φ ∧ (∀ z ∈ frontier Ω, φ z = 0) ∧
      ∀ k, ConvexOn ℝ (closure Ω) (F k) ∧ ContinuousOn (F k) (closure Ω) ∧
        EqOn (F k) g (frontier Ω) ∧
        (∀ x ∈ Ω, g x - φ x ≤ F k x) ∧
        mongeAmpereMeasure μ (fun y => if y ∈ Ω then (F k y : EReal) else ⊤) univ ≤ ν univ ∧
        ∀ s, ν s ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then (F k y : EReal) else ⊤)
          (thickening (1 / ((k : ℝ) + 1)) s) := by
  have hg' := hg.closure_of_continuousOn hgc
  obtain ⟨φ, hφ, hφ0, hφle⟩ := exists_continuous_forall_neg_le μ hΩ hb (measure_ne_top ν univ)
  refine ⟨φ, ?_⟩
  suffices H : ∀ k : ℕ, ∃ f : E → ℝ, ConvexOn ℝ (closure Ω) f ∧
      ContinuousOn f (closure Ω) ∧ EqOn f g (frontier Ω) ∧
      (∀ x ∈ Ω, g x - φ x ≤ f x) ∧
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (f y : EReal) else ⊤) univ ≤ ν univ ∧
      ∀ s, ν s ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then (f y : EReal) else ⊤)
        (thickening (1 / ((k : ℝ) + 1)) s) by
    choose F hF using H
    exact ⟨F, hφ, hφ0, hF⟩
  intro k
  obtain ⟨S, ρ, hS, hSΩ, hρ, hρν, hνρ⟩ :=
    (hb.isCompact_closure.totallyBounded.subset
      subset_closure).exists_finite_forall_measure_le_thickening hΩ.measurableSet hν
        (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  have : IsFiniteMeasure ρ := ⟨hρν.trans_lt (measure_lt_top ν _)⟩
  obtain ⟨f, hf, hfc, hfg, hfρ, hfle⟩ :=
    exists_mongeAmpereMeasure_eq_of_finite μ hΩ hg.1 hb hg' hgc hS hSΩ hρ
  obtain ⟨v, hv, hvc, hv0, hvρ, -⟩ := exists_mongeAmpereMeasure_eq_of_finite μ hΩ hg.1 hb
    (convexOn_const 0 hg.1.closure) continuousOn_const hS hSΩ hρ
  refine ⟨f, hf, hfc, hfg, fun x hx => ?_, hfρ ▸ hρν, fun s => hfρ ▸ hνρ s⟩
  have h1 := hφle v (hv.subset subset_closure hg.1) hvc (fun z hz => (hv0 hz).ge)
    (hvρ ▸ (measure_mono (subset_univ _)).trans hρν) x hx
  have h2 := hfle v hv hvc (fun z hz => (hv0 hz).le) hvρ.ge x (subset_closure hx)
  linarith

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- Let convex functions `F k` have the boundary values `g` and the common lower bound `g - φ`, with
`φ` continuous and zero on the frontier. If `F k → w` pointwise in `Ω`, then `w` in `Ω`, extended
by `g`, is continuous on the closure of the bounded open convex set `Ω`. -/
private theorem continuousOn_closure_ite_of_tendsto (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ConvexOn ℝ Ω g) (hgc : ContinuousOn g (closure Ω)) {φ : E → ℝ} (hφ : Continuous φ)
    (hφ0 : ∀ z ∈ frontier Ω, φ z = 0) {F : ℕ → E → ℝ} (hF : ∀ k, ConvexOn ℝ (closure Ω) (F k))
    (hFg : ∀ k, EqOn (F k) g (frontier Ω)) (hle : ∀ k, ∀ x ∈ Ω, g x - φ x ≤ F k x) {w : E → ℝ}
    (hw : ∀ x ∈ Ω, Tendsto (fun k => F k x) atTop (𝓝 (w x))) :
    ContinuousOn (fun x => if x ∈ Ω then w x else g x) (closure Ω) := by
  have hlim (x : E) (hx : x ∈ closure Ω) :
      Tendsto (fun k => F k x) atTop (𝓝 (if x ∈ Ω then w x else g x)) := by
    split_ifs with hxΩ
    · exact hw x hxΩ
    · simp [hFg _ (hΩ.frontier_eq.symm ▸ ⟨hx, hxΩ⟩ : x ∈ frontier Ω)]
  intro z hz
  by_cases hzΩ : z ∈ Ω
  · exact ((((convexOn_of_tendsto (.of_forall fun k => hF k) hlim).subset subset_closure
      hg.1).continuousOn hΩ).continuousAt (hΩ.mem_nhds hzΩ)).continuousWithinAt
  have hzf : z ∈ frontier Ω := hΩ.frontier_eq.symm ▸ ⟨hz, hzΩ⟩
  obtain ⟨p, hp⟩ := closure_nonempty_iff.1 ⟨z, hz⟩
  simp only [ContinuousWithinAt, ite_eq_right hzΩ]
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h := ((hgc z hz).sub hφ.continuousWithinAt).eventually_const_lt
      (show c < g z - φ z by rwa [hφ0 z hzf, sub_zero])
    filter_upwards [h, self_mem_nhdsWithin] with x hx hxΩ
    refine hx.trans_le (ge_of_tendsto' (hlim x hxΩ) fun k => ?_)
    by_cases hx' : x ∈ Ω
    · exact hle k x hx'
    · have hxf : x ∈ frontier Ω := hΩ.frontier_eq.symm ▸ ⟨hxΩ, hx'⟩
      simp [hFg k hxf, hφ0 x hxf]
  · obtain ⟨c', hc', hcc'⟩ := exists_between hc
    obtain ⟨M, hM⟩ := (hw p hp).bddAbove_range
    filter_upwards [eventually_forall_convexOn_lt (M := M) hg.1 (hΩ.mem_nhds hp) hb hzf
      ((hgc z hz).mono frontier_subset_closure) hc', self_mem_nhdsWithin] with x hx hxΩ
    exact (le_of_tendsto' (hlim x hxΩ) fun k => (hx (F k) (hF k) (hM (mem_range_self k))
      fun y hy => (hFg k hy).le).le).trans_lt hcc'

/-- **The Dirichlet problem for the Monge–Ampère equation on convex domains** (Hartenstine 2006,
Theorem 1.1). Let `Ω` be a bounded open set in a finite-dimensional real inner product space of
positive dimension, and let `ν` be a finite Borel measure carried by `Ω`. If `g` is convex on `Ω`,
which includes convexity of `Ω`, and continuous on the closure, then some `u`, convex on `Ω` and
continuous on the closure, agrees with `g` on the frontier and has Aleksandrov Monge–Ampère measure
`ν`. The case `g = 0` is Theorem 2.9 of De Philippis–Figalli. The solution is unique by
`TauCeti.eqOn_of_mongeAmpereMeasure_eq_of_eqOn_frontier`. -/
theorem exists_mongeAmpereMeasure_eq_of_convexOn (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (ν : Measure E) [IsFiniteMeasure ν] (hν : ν Ωᶜ = 0) (hg : ConvexOn ℝ Ω g)
    (hgc : ContinuousOn g (closure Ω)) :
    ∃ u : E → ℝ, ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω) ∧
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) = ν := by
  obtain ⟨φ, F, hφ, hφ0, hF⟩ := exists_approximate_solutions μ hΩ hb hν hg hgc
  choose hFc hFcc hFg hFle hFν hνF using hF
  have hFΩ (k : ℕ) := (hFc k).subset subset_closure hg.1
  -- The approximate solutions are uniformly bounded on `Ω`.
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hgc.sub hφ.continuousOn)
  obtain ⟨M, hM⟩ := hb.isCompact_closure.bddAbove_image hgc
  have hbd (k : ℕ) (x : E) (hx : x ∈ Ω) : F k x ∈ Icc (-B) M :=
    ⟨(neg_le_of_abs_le (hB x (subset_closure hx))).trans (hFle k x hx),
      le_of_mem_dirichletSubsolutions μ 0 hΩ hg.1 hb
        (fun z hz => hM (mem_image_of_mem g (frontier_subset_closure hz)))
        ((mem_dirichletSubsolutions _ _ _).2
          ⟨hFc k, hFcc k, fun z hz => (hFg k hz).le, Measure.zero_le _⟩) (subset_closure hx)⟩
  obtain ⟨ψ, hψ, w, hw⟩ := (equicontinuousOn_of_convexOn hΩ hFΩ fun x hx =>
    ⟨max |-B| |M|, (hΩ.eventually_mem hx).mono fun y hy k =>
      abs_le_max_abs_abs (hbd k y hy).1 (hbd k y hy).2⟩).exists_strictMono_tendstoLocallyUniformlyOn
    hΩ fun x hx => ⟨Icc (-B) M, isCompact_Icc, fun k => hbd k x hx⟩
  set u : E → ℝ := fun x => if x ∈ Ω then w x else g x
  have hwu : EqOn w u Ω := fun x hx => (ite_eq_left hx).symm
  have hu := hw.congr_right hwu
  refine ⟨u, convexOn_of_tendsto (.of_forall fun k => hFΩ (ψ k)) fun x hx => hu.tendsto_at hx,
    continuousOn_closure_ite_of_tendsto hΩ hb hg hgc hφ hφ0 (fun k => hFc (ψ k))
      (fun k => hFg (ψ k)) (fun k => hFle (ψ k)) fun x hx => hw.tendsto_at hx,
    fun z hz => ite_eq_right fun h => hz.2 (hΩ.interior_eq.symm ▸ h),
    mongeAmpereMeasure_eq_of_tendstoLocallyUniformlyOn μ .rfl hΩ hν
      (.of_forall fun k => hFΩ (ψ k)) hu (.of_forall fun k => hFν (ψ k)) fun K _ _ δ hδ => ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.comp
    hψ.tendsto_atTop).eventually_le_const hδ] with k hk
  exact (hνF (ψ k) K).trans (measure_mono ((thickening_mono hk K).trans
    (thickening_subset_cthickening δ K)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidablePred (· ∈ Ω)]
  [Nontrivial E] in
/-- At a frontier point `z` of a bounded open convex set with strictly convex closure, continuous
boundary data are approached from below by affine functions: for `c < g z` some affine function is
at most `g` on the frontier and larger than `c` at `z`. -/
private theorem exists_affine_le_of_strictConvex_closure [ProperSpace E] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) (hΩs : StrictConvex ℝ (closure Ω))
    (hg : ContinuousOn g (frontier Ω)) {z : E} (hz : z ∈ frontier Ω) {c : ℝ} (hc : c < g z) :
    ∃ (f : StrongDual ℝ E) (b : ℝ), (∀ y ∈ frontier Ω, f y + b ≤ g y) ∧ c < f z + b := by
  have hzΩ : z ∉ Ω := fun h => hz.2 (hΩ.interior_eq.symm ▸ h)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩc hΩ hzΩ
  have hle (y : E) (hy : y ∈ closure Ω) : f y ≤ f z :=
    closure_minimal (fun x hx => (hf x hx).le) (isClosed_le f.continuous continuous_const) hy
  -- By strict convexity the functional `f` attains its maximum on the closure only at `z`.
  have hlt (y : E) (hy : y ∈ frontier Ω) (hyz : y ≠ z) : f y < f z := by
    refine (hle y hy.1).lt_of_ne fun heq => ?_
    have hmid : (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • z ∈ Ω := by
      have h := hΩs hy.1 hz.1 hyz (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
      rwa [hΩc.interior_closure_eq_interior_of_nonempty_interior
        (by rw [hΩ.interior_eq]; exact closure_nonempty_iff.1 ⟨z, hz.1⟩), hΩ.interior_eq] at h
    have h := hf _ hmid
    rw [map_add, map_smul, map_smul, heq, ← add_smul] at h
    norm_num at h
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  -- Off a neighbourhood of `z` where `g > c'`, a large multiple of `f - f z` lies below `g`.
  obtain ⟨N, hN, hNg⟩ := mem_nhdsWithin.1 ((hg z hz).eventually_const_lt hc')
  have hK : IsCompact (frontier Ω \ N) := (hb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure).diff hN
  obtain ⟨η, hη, hηK⟩ := hK.exists_forall_le' (f := fun y => f z - f y) (by fun_prop)
    fun y hy => sub_pos.2 (hlt y hy.1 fun h => hy.2 (h ▸ hNg.1))
  obtain ⟨m, hm⟩ := (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).bddBelow_image hg
  have hC : 0 ≤ |c' - m| / η := by positivity
  refine ⟨(|c' - m| / η) • f, c' - |c' - m| / η * f z, fun y hy => ?_, by simpa using hcc'⟩
  simp only [smul_apply, smul_eq_mul]
  by_cases hyN : y ∈ N
  · have h1 : c' < g y := hNg.2 ⟨hyN, hy⟩
    nlinarith [hle y hy.1]
  · have h1 : m ≤ g y := hm (mem_image_of_mem g hy)
    have h2 := mul_le_mul_of_nonneg_left (hηK y ⟨hy, hyN⟩) hC
    rw [div_mul_cancel₀ _ hη.ne'] at h2
    linarith [le_abs_self (c' - m)]

omit [MeasurableSpace E] [BorelSpace E] [DecidablePred (· ∈ Ω)] [Nontrivial E] in
/-- **Convex extension of boundary data.** On a bounded open convex set with strictly convex
closure, every function continuous on the frontier extends to a function convex and continuous on
the closure. -/
theorem exists_convexOn_continuousOn_eqOn_frontier (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΩc : Convex ℝ Ω) (hΩs : StrictConvex ℝ (closure Ω)) (hg : ContinuousOn g (frontier Ω)) :
    ∃ G : E → ℝ, ConvexOn ℝ (closure Ω) G ∧ ContinuousOn G (closure Ω) ∧
      EqOn G g (frontier Ω) := by
  classical
  borelize E
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨g, ⟨hΩc.closure, fun x _ y _ a b _ _ hab => ?_⟩, continuous_of_const
      (fun x y => by rw [Subsingleton.elim x y]) |>.continuousOn, eqOn_refl _ _⟩
    rw [Subsingleton.elim y x, ← add_smul, ← add_smul, hab, one_smul, one_smul]
  have hgb : BddAbove (g '' frontier Ω) := (hb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure).bddAbove_image hg
  have h (z : E) (hz : z ∈ frontier Ω) (c : ℝ) (hc : c < g z) :
      ∃ w ∈ dirichletSubsolutions Measure.addHaar 0 g Ω, c < w z := by
    obtain ⟨f, b, hf, hcf⟩ := exists_affine_le_of_strictConvex_closure hΩ hb hΩc hΩs hg hz hc
    exact ⟨fun y => f y + b, (mem_dirichletSubsolutions _ _ _).2
      ⟨(f.toLinearMap.convexOn hΩc.closure).add_const b, by fun_prop, hf, Measure.zero_le _⟩, hcf⟩
  exact ⟨dirichletSubsolutionEnvelope Measure.addHaar 0 g Ω,
    convexOn_dirichletSubsolutionEnvelope _ _ hΩ hΩc hb hgb,
    continuousOn_closure_dirichletSubsolutionEnvelope _ _ hΩ hΩc hb hg h,
    eqOn_frontier_dirichletSubsolutionEnvelope _ _ hΩ hΩc hb hgb h⟩

/-- **The Dirichlet problem for the Monge–Ampère equation on strictly convex domains** (Hartenstine
2006, Theorem 2.1; Gutiérrez, Theorem 1.6.2). Let `Ω` be a bounded open convex set with strictly
convex closure in a finite-dimensional real inner product space of positive dimension, let `ν` be a
finite Borel measure carried by `Ω`, and let `g` be continuous on the frontier. Some `u`, convex on
`Ω` and continuous on the closure, agrees with `g` on the frontier and has Aleksandrov Monge–Ampère
measure `ν`. Strict convexity is imposed on the closure because every open convex set is strictly
convex. The solution is unique by `TauCeti.eqOn_of_mongeAmpereMeasure_eq_of_eqOn_frontier`. -/
theorem exists_mongeAmpereMeasure_eq_of_strictConvex_closure (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) (hΩs : StrictConvex ℝ (closure Ω))
    (ν : Measure E) [IsFiniteMeasure ν] (hν : ν Ωᶜ = 0) (hg : ContinuousOn g (frontier Ω)) :
    ∃ u : E → ℝ, ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω) ∧
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) = ν := by
  obtain ⟨G, hG, hGc, hGg⟩ := exists_convexOn_continuousOn_eqOn_frontier hΩ hb hΩc hΩs hg
  obtain ⟨u, hu, huc, huG, huν⟩ := exists_mongeAmpereMeasure_eq_of_convexOn μ hΩ hb ν hν
    (hG.subset subset_closure hΩc) hGc
  exact ⟨u, hu, huc, huG.trans hGg, huν⟩

end TauCeti
