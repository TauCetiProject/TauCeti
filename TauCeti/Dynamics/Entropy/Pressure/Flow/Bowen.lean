/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow
public import TauCeti.Dynamics.Flow.DynamicalDistance
public import TauCeti.Dynamics.TopologicalEntropy.Flow
import TauCeti.Analysis.Asymptotics.ExpGrowth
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

namespace Flow

open TauCeti

variable {X : Type*}

section FiniteHorizon

variable [TopologicalSpace X]

/-- The supremum of orbit-integral weights of finite sets with pairwise disjoint continuous-orbit
Bowen balls over `[0,t]`. -/
noncomputable def flowPressureNetSum (ϕ : Flow ℝ X) (F : C(X, ℝ)) (U : SetRel X X)
    (t : ℝ) : ℝ≥0∞ :=
  ⨆ (s : Finset X)
    (_ : (s : Set X).PairwiseDisjoint fun x ↦ (flowBowenEntourage ϕ U t).inv.ball x),
    ∑ x ∈ s, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..t, F (ϕ u x)))

/-- The flow pressure sum is the supremum of all finite Bowen net sums. -/
theorem flowPressureNetSum_def (ϕ : Flow ℝ X) (F : C(X, ℝ)) (U : SetRel X X) (t : ℝ) :
    flowPressureNetSum ϕ F U t = ⨆ (s : Finset X)
      (_ : (s : Set X).PairwiseDisjoint fun x ↦ (flowBowenEntourage ϕ U t).inv.ball x),
      ∑ x ∈ s, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..t, F (ϕ u x))) :=
  (rfl)

/-- Each finite Bowen net contributes a lower bound on the flow pressure sum. -/
theorem sum_le_flowPressureNetSum (ϕ : Flow ℝ X) (F : C(X, ℝ)) {U : SetRel X X}
    {t : ℝ} {s : Finset X}
    (hs : (s : Set X).PairwiseDisjoint fun x ↦ (flowBowenEntourage ϕ U t).inv.ball x) :
    ∑ x ∈ s, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..t, F (ϕ u x))) ≤
      flowPressureNetSum ϕ F U t :=
  le_iSup₂_of_le s hs le_rfl

/-- An upper bound on the flow pressure sum is equivalent to a bound for every Bowen net. -/
theorem flowPressureNetSum_le_iff (ϕ : Flow ℝ X) (F : C(X, ℝ)) {U : SetRel X X}
    {t : ℝ} {c : ℝ≥0∞} :
    flowPressureNetSum ϕ F U t ≤ c ↔ ∀ s : Finset X,
      (s : Set X).PairwiseDisjoint (fun x ↦ (flowBowenEntourage ϕ U t).inv.ball x) →
        ∑ x ∈ s, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..t, F (ϕ u x))) ≤ c :=
  iSup₂_le_iff

/-- The continuous-orbit pressure sum is antitone in the entourage. -/
theorem flowPressureNetSum_antitone (ϕ : Flow ℝ X) (F : C(X, ℝ)) (t : ℝ) :
    Antitone fun U ↦ flowPressureNetSum ϕ F U t := by
  intro U V hUV
  have h : flowBowenEntourage ϕ U t ⊆ flowBowenEntourage ϕ V t :=
    flowBowenEntourage_mono ϕ hUV le_rfl
  exact iSup₂_mono' fun s hs ↦ ⟨s, PairwiseDisjoint.mono hs fun _ ↦ by gcongr, le_rfl⟩

/-- A discrete dynamical net is a continuous-orbit Bowen net at the same scale and integer time. -/
theorem pressureNetSum_timeOne_le_flowPressureNetSum (ϕ : Flow ℝ X) (F : C(X, ℝ))
    (U : SetRel X X) (n : ℕ) :
    pressureNetSum (ϕ 1) (flowTimeOnePotential ϕ F) U n ≤ flowPressureNetSum ϕ F U n := by
  rw [pressureNetSum_le_iff]
  intro s hs
  have h := flowBowenEntourage_subset_dynEntourage ϕ U zero_le_one n
  rw [mul_one] at h
  have hs' : (s : Set X).PairwiseDisjoint fun x ↦ (flowBowenEntourage ϕ U n).inv.ball x :=
    PairwiseDisjoint.mono hs.2 fun _ ↦ by gcongr
  simp only [birkhoffSum_flowTimeOnePotential]
  exact ϕ.sum_le_flowPressureNetSum F hs'

/-- A continuous-orbit Bowen net at scale `U` is a time-one dynamical net at scale `V` when
`V`-close pairs stay `U`-close over a unit time interval. -/
theorem flowPressureNetSum_le_pressureNetSum_timeOne (ϕ : Flow ℝ X) (F : C(X, ℝ))
    {U V : SetRel X X}
    (hV : ∀ x y, (x, y) ∈ V → ∀ u ∈ Icc (0 : ℝ) 1, (ϕ u x, ϕ u y) ∈ U) {n : ℕ} (hn : 0 < n) :
    flowPressureNetSum ϕ F U n ≤ pressureNetSum (ϕ 1) (flowTimeOnePotential ϕ F) V n := by
  refine (ϕ.flowPressureNetSum_le_iff F).2 fun s hs ↦ ?_
  have h := dynEntourage_subset_flowBowenEntourage ϕ hV hn
  rw [mul_one] at h
  have hs' : IsDynNetIn (ϕ 1) univ V n s :=
    ⟨subset_univ _, PairwiseDisjoint.mono hs fun _ ↦ by gcongr⟩
  simpa only [birkhoffSum_flowTimeOnePotential] using
    hs'.sum_le_pressureNetSum (φ := flowTimeOnePotential ϕ F)

/-- At positive integer horizons, the pressure sums of the time-one map for the time-one potential
and the unit-horizon flow Bowen entourage equal the continuous-orbit flow pressure sums. -/
theorem pressureNetSum_timeOne_flowBowenEntourage_eq (ϕ : Flow ℝ X) (F : C(X, ℝ))
    (U : SetRel X X) {n : ℕ} (hn : 0 < n) :
    pressureNetSum (ϕ 1) (flowTimeOnePotential ϕ F) (ϕ.flowBowenEntourage U 1) n =
      ϕ.flowPressureNetSum F U n := by
  have hent := ϕ.dynEntourage_flowBowenEntourage_eq U zero_le_one hn
  rw [mul_one] at hent
  simp only [pressureNetSum_def, flowPressureNetSum_def, birkhoffSum_flowTimeOnePotential,
    IsDynNetIn, subset_univ, true_and, hent]

/-- At every natural horizon (including `0`), the pressure sums of the time-one map for the
time-one potential and the unit-horizon flow Bowen entourage are at most the continuous-orbit flow
pressure sums. -/
theorem pressureNetSum_timeOne_flowBowenEntourage_le (ϕ : Flow ℝ X) (F : C(X, ℝ))
    (U : SetRel X X) (n : ℕ) :
    pressureNetSum (ϕ 1) (flowTimeOnePotential ϕ F) (ϕ.flowBowenEntourage U 1) n ≤
      ϕ.flowPressureNetSum F U n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have h0 : pressureNetSum (ϕ 1) (flowTimeOnePotential ϕ F) (ϕ.flowBowenEntourage U 1) 0 =
        pressureNetSum (ϕ 1) (flowTimeOnePotential ϕ F) U 0 := by
      simp only [pressureNetSum_def, IsDynNetIn, dynEntourage_zero]
    rw [h0]
    exact ϕ.pressureNetSum_timeOne_le_flowPressureNetSum F U 0
  · exact (ϕ.pressureNetSum_timeOne_flowBowenEntourage_eq F U hn).le

/-- Passing to a later horizon preserves eligible nets. The original sum is bounded by the later
sum times the largest possible factor arising from the change in each orbit-integral weight. -/
theorem flowPressureNetSum_le_mul_of_le [CompactSpace X] (ϕ : Flow ℝ X) (F : C(X, ℝ))
    (U : SetRel X X) {a b : ℝ} (hab : a ≤ b) :
    flowPressureNetSum ϕ F U a ≤
      ENNReal.ofReal (Real.exp (‖F‖ * (b - a))) * flowPressureNetSum ϕ F U b := by
  refine (ϕ.flowPressureNetSum_le_iff F).2 fun s hs ↦ ?_
  have hrel : flowBowenEntourage ϕ U b ⊆ flowBowenEntourage ϕ U a :=
    flowBowenEntourage_mono ϕ subset_rfl hab
  have hs' : (s : Set X).PairwiseDisjoint fun x ↦ (flowBowenEntourage ϕ U b).inv.ball x :=
    PairwiseDisjoint.mono hs fun _ ↦ by gcongr
  refine le_trans ?_ (mul_le_mul_right (ϕ.sum_le_flowPressureNetSum F hs') _)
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

/-- At each entourage, the upper growth rate at real time horizons agrees with the upper growth
rate at natural horizons. -/
theorem limsup_log_flowPressureNetSum_div_eq_expGrowthSup [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) (U : SetRel X X) :
    limsup (fun t : ℝ ↦ ENNReal.log (flowPressureNetSum ϕ F U t) / (t : EReal)) atTop =
      expGrowthSup (fun n : ℕ ↦ flowPressureNetSum ϕ F U n) :=
  limsup_log_div_eq_expGrowthSup_of_le_exp_mul fun _ _ _ hab ↦
    flowPressureNetSum_le_mul_of_le ϕ F U hab

end FiniteHorizon

variable [UniformSpace X]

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
    ϕ.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact isCompact_Icc hU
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

variable {Y : Type*} [PseudoMetricSpace Y]

/-- At positive integer horizons, the pressure sums of the time-one map for the time-one potential
and the closed entourage of `Flow.dynamicalDistance ϕ 1` equal the continuous-orbit flow pressure
sums at the same radius. -/
theorem pressureNetSum_timeOne_dynamicalDistance_eq (ϕ : Flow ℝ Y) (F : C(Y, ℝ))
    {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    pressureNetSum (ϕ 1) (flowTimeOnePotential ϕ F) {p | ϕ.dynamicalDistance 1 p.1 p.2 ≤ ε} n =
      ϕ.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} n := by
  rw [← ϕ.flowBowenEntourage_dist_le_eq zero_le_one ε]
  exact ϕ.pressureNetSum_timeOne_flowBowenEntourage_eq F _ hn

variable [CompactSpace Y] (ϕ : Flow ℝ Y) (F : C(Y, ℝ))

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

end Flow
