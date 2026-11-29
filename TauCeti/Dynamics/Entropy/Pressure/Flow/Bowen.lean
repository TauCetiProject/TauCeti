/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Dynamics.TopologicalEntropy.Flow
import TauCeti.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Topology.Order.Monotone.OneSidedLimit

/-!
# Flow pressure from continuous-orbit Bowen balls

At an integer horizon, uniform continuity of a compact flow over unit time segments compares
its continuous-orbit Bowen balls with the dynamical balls of the time-one map. The orbit-integral
weights are exactly the Birkhoff weights for its time-one potential. This gives the Bowen-net
formula at natural horizons. An orbit integral changes by at most `‖F‖` when rounding its
horizon up to the next integer. The upper growth rates at real and natural horizons are
therefore equal at each entourage, giving flow pressure by both open and closed Bowen balls.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202.
-/

public section

open Dynamics ExpGrowth Filter Set Topology
open scoped ENNReal SetRel Uniformity

namespace TauCeti

variable {X : Type*} [UniformSpace X]

/-- Pairs whose flow orbits stay in `U` at each time in the closed interval `[0,t]`. -/
def flowBowenEntourage (ϕ : Flow ℝ X) (U : SetRel X X) (t : ℝ) : SetRel X X :=
  {p | ∀ s ∈ Icc 0 t, (ϕ s p.1, ϕ s p.2) ∈ U}

/-- Continuous-orbit Bowen balls are contained in the corresponding time-one dynamical balls. -/
theorem flowBowenEntourage_subset_dynEntourage (ϕ : Flow ℝ X) (U : SetRel X X) (n : ℕ) :
    flowBowenEntourage ϕ U n ⊆ dynEntourage (ϕ 1) U n := by
  rintro ⟨x, y⟩ hxy
  rw [mem_dynEntourage]
  intro j hj
  rw [← ϕ.map_nsmul, nsmul_one]
  exact hxy j ⟨Nat.cast_nonneg _, Nat.cast_le.2 hj.le⟩

/-- Control over one unit of time extends the time-one dynamical entourage to all intervening
times, at every integer horizon. -/
theorem dynEntourage_subset_flowBowenEntourage (ϕ : Flow ℝ X) {U V : SetRel X X}
    (hV : ∀ x y, (x, y) ∈ V → ∀ u ∈ Icc (0 : ℝ) 1, (ϕ u x, ϕ u y) ∈ U) {n : ℕ} (hn : 0 < n) :
    dynEntourage (ϕ 1) V n ⊆ flowBowenEntourage ϕ U n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rintro ⟨x, y⟩ hxy
  rw [mem_dynEntourage] at hxy
  intro t ht
  let k := min ⌊t⌋₊ m
  have hk : k < m + 1 := Nat.lt_succ_of_le (min_le_right _ _)
  have hkt : (k : ℝ) ≤ t :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le ht.1)
  have htk : t ≤ (k : ℝ) + 1 := by
    change t ≤ (↑(min ⌊t⌋₊ m) : ℝ) + 1
    rcases le_total ⌊t⌋₊ m with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h, ← Nat.cast_one, ← Nat.cast_add]
      exact ht.2
  have hu : t - k ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hkt, sub_le_iff_le_add'.2 htk⟩
  have heq (z : X) : ϕ (t - k) ((ϕ 1)^[k] z) = ϕ t z := by
    rw [← ϕ.map_nsmul, nsmul_one, ← ϕ.map_add, sub_add_cancel]
  simpa only [heq] using hV _ _ (hxy k hk) _ hu

/-- The supremum of orbit-integral weights of finite sets with pairwise disjoint continuous-orbit
Bowen balls over `[0,t]`. -/
noncomputable def flowPressureNetSum (ϕ : Flow ℝ X) (F : C(X, ℝ)) (U : SetRel X X)
    (t : ℝ) : ℝ≥0∞ :=
  ⨆ (s : Finset X)
    (_ : (s : Set X).PairwiseDisjoint fun x ↦ (flowBowenEntourage ϕ U t).inv.ball x),
    ∑ x ∈ s, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..t, F (ϕ u x)))

/-- The continuous-orbit pressure sum is antitone in the entourage. -/
theorem flowPressureNetSum_antitone (ϕ : Flow ℝ X) (F : C(X, ℝ)) (t : ℝ) :
    Antitone fun U ↦ flowPressureNetSum ϕ F U t := by
  intro U V hUV
  have h : flowBowenEntourage ϕ U t ⊆ flowBowenEntourage ϕ V t :=
    fun _ hp s hs ↦ hUV (hp s hs)
  exact iSup₂_mono' fun s hs ↦ ⟨s, PairwiseDisjoint.mono hs fun _ ↦ by gcongr, le_rfl⟩

/-- A discrete dynamical net is a continuous-orbit Bowen net at the same scale and integer time. -/
theorem pressureNetSum_timeOne_le_flowPressureNetSum (ϕ : Flow ℝ X) (F : C(X, ℝ))
    (U : SetRel X X) (n : ℕ) :
    pressureNetSum (ϕ 1) (flowTimeOnePotential ϕ F) U n ≤ flowPressureNetSum ϕ F U n := by
  rw [pressureNetSum_le_iff]
  intro s hs
  have h := flowBowenEntourage_subset_dynEntourage ϕ U n
  have hs' : (s : Set X).PairwiseDisjoint fun x ↦ (flowBowenEntourage ϕ U n).inv.ball x :=
    PairwiseDisjoint.mono hs.2 fun _ ↦ by gcongr
  simp only [birkhoffSum_flowTimeOnePotential]
  exact le_iSup₂_of_le s hs' le_rfl

/-- A continuous-orbit Bowen net at scale `U` is a time-one dynamical net at scale `V` when
`V`-close pairs stay `U`-close over a unit time interval. -/
theorem flowPressureNetSum_le_pressureNetSum_timeOne (ϕ : Flow ℝ X) (F : C(X, ℝ))
    {U V : SetRel X X}
    (hV : ∀ x y, (x, y) ∈ V → ∀ u ∈ Icc (0 : ℝ) 1, (ϕ u x, ϕ u y) ∈ U) {n : ℕ} (hn : 0 < n) :
    flowPressureNetSum ϕ F U n ≤ pressureNetSum (ϕ 1) (flowTimeOnePotential ϕ F) V n := by
  refine iSup₂_le fun s hs ↦ ?_
  have h := dynEntourage_subset_flowBowenEntourage ϕ hV hn
  have hs' : IsDynNetIn (ϕ 1) univ V n s :=
    ⟨subset_univ _, PairwiseDisjoint.mono hs fun _ ↦ by gcongr⟩
  simpa only [birkhoffSum_flowTimeOnePotential] using
    hs'.sum_le_pressureNetSum (φ := flowTimeOnePotential ϕ F)

/-- Flow pressure is the supremum of the upper growth rates of continuous-orbit Bowen net sums
over natural time horizons. -/
theorem flowTopologicalPressure_eq_iSup_expGrowthSup_flowPressureNetSum [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) :
    flowTopologicalPressure ϕ F =
      ⨆ U ∈ 𝓤 X, expGrowthSup (fun n : ℕ ↦ flowPressureNetSum ϕ F U n) := by
  rw [flowTopologicalPressure_def, topologicalPressure_def]
  simp only [netPressureEntourage_def]
  refine (iSup₂_mono fun U _ ↦ expGrowthSup_monotone fun n ↦
    pressureNetSum_timeOne_le_flowPressureNetSum ϕ F U n).antisymm (iSup₂_le fun U hU ↦ ?_)
  obtain ⟨V, hV, hcontrol⟩ :=
    exists_mem_uniformity_forall_mem_flow_mem_of_isCompact ϕ isCompact_Icc hU
  refine le_iSup₂_of_le V hV (expGrowthSup_eventually_monotone ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact flowPressureNetSum_le_pressureNetSum_timeOne ϕ F hcontrol hn

/-- Any basis of the uniformity computes the supremum of the continuous-orbit growth rates. -/
theorem flowTopologicalPressure_eq_iSup_basis_flowPressureNetSum [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) {ι : Sort*} {p : ι → Prop} {U : ι → SetRel X X}
    (h : (𝓤 X).HasBasis p U) :
    flowTopologicalPressure ϕ F =
      ⨆ (i : ι) (_ : p i), expGrowthSup (fun n : ℕ ↦ flowPressureNetSum ϕ F (U i) n) := by
  rw [flowTopologicalPressure_eq_iSup_expGrowthSup_flowPressureNetSum]
  refine le_antisymm (iSup₂_le fun V hV ↦ ?_)
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le (U i) (h.mem_of_mem hi) le_rfl)
  obtain ⟨i, hi, hUV⟩ := h.mem_iff.1 hV
  exact le_iSup₂_of_le i hi (expGrowthSup_monotone fun n ↦
    flowPressureNetSum_antitone ϕ F n hUV)

/-- Passing to a later horizon preserves eligible nets. The original sum is bounded by the later
sum times the largest possible factor arising from the change in each orbit-integral weight. -/
theorem flowPressureNetSum_le_mul_of_le [CompactSpace X] (ϕ : Flow ℝ X) (F : C(X, ℝ))
    (U : SetRel X X) {a b : ℝ} (hab : a ≤ b) :
    flowPressureNetSum ϕ F U a ≤
      ENNReal.ofReal (Real.exp (‖F‖ * (b - a))) * flowPressureNetSum ϕ F U b := by
  refine iSup₂_le fun s hs ↦ ?_
  have hrel : flowBowenEntourage ϕ U b ⊆ flowBowenEntourage ϕ U a :=
    fun _ h t ht ↦ h t ⟨ht.1, ht.2.trans hab⟩
  have hs' : (s : Set X).PairwiseDisjoint fun x ↦ (flowBowenEntourage ϕ U b).inv.ball x :=
    PairwiseDisjoint.mono hs fun _ ↦ by gcongr
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le s hs' le_rfl) _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_flow ϕ F (μ := MeasureTheory.volume) x 0 a)
    (intervalIntegrable_comp_flow ϕ F (μ := MeasureTheory.volume) x a b)
  have htail := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := fun t ↦ F (ϕ t x)) (fun t _ ↦ F.norm_coe_le_norm (ϕ t x))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at htail
  linarith [(neg_le_of_abs_le htail)]

private theorem flowPressureNetSum_le_mul_natCeil [CompactSpace X] (ϕ : Flow ℝ X)
    (F : C(X, ℝ)) (U : SetRel X X) {t : ℝ} (ht : 0 ≤ t) :
    flowPressureNetSum ϕ F U t ≤
      ENNReal.ofReal (Real.exp ‖F‖) * flowPressureNetSum ϕ F U ⌈t⌉₊ := by
  refine (flowPressureNetSum_le_mul_of_le ϕ F U (Nat.le_ceil t)).trans ?_
  gcongr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.2 (Nat.ceil_lt_add_one ht).le) (norm_nonneg F)

-- A strict margin between the discrete growth bound and the real growth bound absorbs
-- the potential's bounded tail and the rounding of the comparison horizon.
private theorem log_flowPressureNetSum_div_le_eventually [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) (U : SetRel X X) {b c : ℝ} (hbc : b < c)
    (hb : expGrowthSup (fun n : ℕ ↦ flowPressureNetSum ϕ F U n) < (b : EReal)) :
    ∀ᶠ t : ℝ in atTop, ENNReal.log (flowPressureNetSum ϕ F U t) / (t : EReal) ≤ (c : EReal) := by
  have hsmall : ∀ᶠ n : ℕ in atTop,
      flowPressureNetSum ϕ F U n ≤ ENNReal.ofReal (Real.exp (b * n)) := by
    filter_upwards [eventually_le_exp hb] with n hn
    simpa only [← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, EReal.exp_coe] using hn
  have hgap : ∀ᶠ t : ℝ in atTop, ‖F‖ + |b| ≤ (c - b) * t := by
    filter_upwards [eventually_ge_atTop ((‖F‖ + |b|) / (c - b))] with t ht
    exact (div_le_iff₀ (sub_pos.2 hbc)).1 ht |>.trans_eq (mul_comm _ _)
  filter_upwards [tendsto_nat_ceil_atTop.eventually hsmall, eventually_gt_atTop (0 : ℝ), hgap] with
    t hnet ht hgap
  have hδ₀ := sub_nonneg.2 (Nat.le_ceil t)
  have hδ₁ : (⌈t⌉₊ : ℝ) - t ≤ 1 := sub_le_iff_le_add'.2 (Nat.ceil_lt_add_one ht.le).le
  have hcoef : b * ((⌈t⌉₊ : ℝ) - t) ≤ |b| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hδ₀).trans
      ((mul_le_mul_of_nonneg_left hδ₁ (abs_nonneg _)).trans_eq (mul_one _))
  have hexp : flowPressureNetSum ϕ F U t ≤ ENNReal.ofReal (Real.exp (t * c)) := by
    refine (flowPressureNetSum_le_mul_natCeil ϕ F U ht.le).trans
      ((mul_le_mul_right hnet _).trans ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hgap, hcoef]))
  apply (EReal.div_le_iff_le_mul (EReal.coe_pos.2 ht) (EReal.coe_ne_top t)).2
  simpa only [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_mul] using
    ENNReal.log_monotone hexp

/-- At each entourage, the upper growth rate at real time horizons agrees with the upper growth
rate at natural horizons. -/
theorem limsup_log_flowPressureNetSum_div_eq_expGrowthSup [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) (U : SetRel X X) :
    limsup (fun t : ℝ ↦ ENNReal.log (flowPressureNetSum ϕ F U t) / (t : EReal)) atTop =
      expGrowthSup (fun n : ℕ ↦ flowPressureNetSum ϕ F U n) := by
  refine le_antisymm ?_ ?_
  · by_contra! h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    obtain ⟨b, hb, hbc⟩ := EReal.exists_between_coe_real hc
    exact hc'.not_ge (limsup_le_of_le (h := log_flowPressureNetSum_div_le_eventually ϕ F U
      (EReal.coe_lt_coe_iff.1 hbc) hb))
  · rw [expGrowthSup_le_iff]
    intro b hb
    have hev := eventually_lt_of_limsup_lt hb
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_gt_atTop (0 : ℕ)] with
      n hn hpos
    rw [← ENNReal.log_le_log_iff, EReal.log_exp, mul_comm]
    apply (EReal.div_le_iff_le_mul (by exact_mod_cast hpos) (EReal.natCast_ne_top n)).1
    simpa only [EReal.coe_coe_eq_natCast] using hn.le

/-- Flow pressure is the supremum of the upper growth rates of continuous-orbit Bowen net sums
over real time horizons. -/
theorem flowTopologicalPressure_eq_iSup_limsup_flowPressureNetSum [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) :
    flowTopologicalPressure ϕ F =
      ⨆ U ∈ 𝓤 X,
        limsup (fun t : ℝ ↦ ENNReal.log (flowPressureNetSum ϕ F U t) / (t : EReal)) atTop := by
  simp_rw [limsup_log_flowPressureNetSum_div_eq_expGrowthSup]
  exact flowTopologicalPressure_eq_iSup_expGrowthSup_flowPressureNetSum ϕ F

section Metric

variable {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
  (ϕ : Flow ℝ Y) (F : C(Y, ℝ))

/-- The upper growth rates for disjoint open continuous-orbit Bowen balls converge to the
flow pressure as the radius decreases to zero. -/
theorem tendsto_expGrowthSup_flowPressureNetSum_dist_lt :
    Tendsto (fun ε : ℝ ↦ expGrowthSup fun n : ℕ ↦
      flowPressureNetSum ϕ F {p | dist p.1 p.2 < ε} n) (𝓝[>] 0)
      (𝓝 (flowTopologicalPressure ϕ F)) := by
  rw [flowTopologicalPressure_eq_iSup_basis_flowPressureNetSum ϕ F Metric.uniformity_basis_dist]
  have h : Antitone fun U ↦ expGrowthSup fun n : ℕ ↦ flowPressureNetSum ϕ F U n :=
    fun _ _ hUV ↦ expGrowthSup_monotone fun n ↦ flowPressureNetSum_antitone ϕ F n hUV
  exact (h.comp_monotone Metric.monotone_ofPred_dist_lt).tendsto_nhdsGT_biSup 0

/-- The upper growth rates for disjoint closed continuous-orbit Bowen balls converge to the
flow pressure as the radius decreases to zero. -/
theorem tendsto_expGrowthSup_flowPressureNetSum_dist_le :
    Tendsto (fun ε : ℝ ↦ expGrowthSup fun n : ℕ ↦
      flowPressureNetSum ϕ F {p | dist p.1 p.2 ≤ ε} n) (𝓝[>] 0)
      (𝓝 (flowTopologicalPressure ϕ F)) := by
  rw [flowTopologicalPressure_eq_iSup_basis_flowPressureNetSum ϕ F Metric.uniformity_basis_dist_le]
  have h : Antitone fun U ↦ expGrowthSup fun n : ℕ ↦ flowPressureNetSum ϕ F U n :=
    fun _ _ hUV ↦ expGrowthSup_monotone fun n ↦ flowPressureNetSum_antitone ϕ F n hUV
  exact (h.comp_monotone Metric.monotone_ofPred_dist_le).tendsto_nhdsGT_biSup 0

/-- For open Bowen balls, the upper growth rates at real horizons converge to flow pressure
as the radius decreases to zero. -/
theorem tendsto_limsup_flowPressureNetSum_dist_lt :
    Tendsto (fun ε : ℝ ↦ limsup (fun t : ℝ ↦
      ENNReal.log (flowPressureNetSum ϕ F {p | dist p.1 p.2 < ε} t) / (t : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (flowTopologicalPressure ϕ F)) := by
  simpa only [limsup_log_flowPressureNetSum_div_eq_expGrowthSup] using
    tendsto_expGrowthSup_flowPressureNetSum_dist_lt ϕ F

/-- For closed Bowen balls, the upper growth rates at real horizons converge to flow pressure
as the radius decreases to zero. -/
theorem tendsto_limsup_flowPressureNetSum_dist_le :
    Tendsto (fun ε : ℝ ↦ limsup (fun t : ℝ ↦
      ENNReal.log (flowPressureNetSum ϕ F {p | dist p.1 p.2 ≤ ε} t) / (t : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (flowTopologicalPressure ϕ F)) := by
  simpa only [limsup_log_flowPressureNetSum_div_eq_expGrowthSup] using
    tendsto_expGrowthSup_flowPressureNetSum_dist_le ϕ F

end Metric

end TauCeti
