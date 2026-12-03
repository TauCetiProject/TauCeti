/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen
import TauCeti.Dynamics.Entropy.Pressure.LowerGrowth
import TauCeti.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Topology.Order.Monotone.OneSidedLimit

/-!
# Flow pressure from lower growth rates of continuous-orbit Bowen nets

The flow pressure of a continuous flow on a compact uniform space is also the supremum over
entourages of the *lower* exponential growth rates of the continuous-orbit Bowen net sums, at
natural horizons (`Flow.flowTopologicalPressure_eq_iSup_expGrowthInf_flowPressureNetSum`) and at
real horizons (`Flow.flowTopologicalPressure_eq_iSup_liminf_flowPressureNetSum`). On a compact
metric space the lower growth rates for open or closed Bowen balls converge to the flow pressure
as the radius decreases to zero. Together with `TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen`
this shows that the growth rate may be taken with `limsup` or `liminf`, over real or natural
horizons, and with either separation convention.

The lower bound comes from the time-one map: its separated sums are dominated by the flow sums,
and the liminf separated form of its pressure is
`TauCeti.topologicalPressure_eq_iSup_expGrowthInf_pressureNetSum`. The upper bound is the
`limsup` formula. Between natural and real horizons, an orbit integral changes by at most `‖F‖`
when rounding the horizon down to an integer.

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

-- A strict margin between the discrete growth bound and the real growth bound absorbs the
-- potential's bounded tail and the rounding of the comparison horizon.
private theorem le_log_flowPressureNetSum_div_eventually [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) (U : SetRel X X) {b c : ℝ} (hcb : c < b)
    (hb : (b : EReal) < expGrowthInf (fun n : ℕ ↦ flowPressureNetSum ϕ F U n)) :
    ∀ᶠ t : ℝ in atTop, (c : EReal) ≤ ENNReal.log (flowPressureNetSum ϕ F U t) / (t : EReal) := by
  have hlarge : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (b * n)) ≤ flowPressureNetSum ϕ F U n := by
    filter_upwards [eventually_exp_le hb] with n hn
    simpa only [← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, EReal.exp_coe] using hn
  have hgap : ∀ᶠ t : ℝ in atTop, ‖F‖ + |b| ≤ (b - c) * t := by
    filter_upwards [eventually_ge_atTop ((‖F‖ + |b|) / (b - c))] with t ht
    exact (div_le_iff₀ (sub_pos.2 hcb)).1 ht |>.trans_eq (mul_comm _ _)
  filter_upwards [tendsto_nat_floor_atTop.eventually hlarge, eventually_gt_atTop (0 : ℝ), hgap]
    with t hnet ht hgap
  set δ := t - (⌊t⌋₊ : ℝ)
  have hδ₀ : 0 ≤ δ := sub_nonneg.2 (Nat.floor_le ht.le)
  have hδ₁ : δ ≤ 1 := by
    have := Nat.lt_floor_add_one t
    simp only [δ]
    linarith
  have hcoef : -|b| ≤ b * ((⌊t⌋₊ : ℝ) - t) := by
    have h₁ : -(|b| * δ) ≤ b * (-δ) := by
      rw [mul_neg, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (le_abs_self b) hδ₀
    have h₂ : |b| * δ ≤ |b| := (mul_le_mul_of_nonneg_left hδ₁ (abs_nonneg b)).trans_eq (mul_one _)
    linarith
  have hFδ : ‖F‖ * δ ≤ ‖F‖ := (mul_le_mul_of_nonneg_left hδ₁ (norm_nonneg F)).trans_eq (mul_one _)
  have hexp : ENNReal.ofReal (Real.exp (t * c)) ≤ flowPressureNetSum ϕ F U t := by
    have hstep := (ϕ.flowPressureNetSum_le_mul_of_le F U (Nat.floor_le ht.le))
    calc ENNReal.ofReal (Real.exp (t * c))
        ≤ ENNReal.ofReal (Real.exp (-(‖F‖ * δ))) * ENNReal.ofReal (Real.exp (b * ⌊t⌋₊)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          nlinarith [hgap, hcoef, hFδ]
      _ ≤ ENNReal.ofReal (Real.exp (-(‖F‖ * δ))) *
            (ENNReal.ofReal (Real.exp (‖F‖ * δ)) * flowPressureNetSum ϕ F U t) := by
          gcongr
          exact hnet.trans hstep
      _ = flowPressureNetSum ϕ F U t := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  apply (EReal.le_div_iff_mul_le (EReal.coe_pos.2 ht) (EReal.coe_ne_top t)).2
  simpa only [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_mul,
    mul_comm (c : EReal)] using ENNReal.log_monotone hexp

/-- At each entourage, the lower growth rate at real time horizons agrees with the lower growth
rate at natural horizons. -/
theorem liminf_log_flowPressureNetSum_div_eq_expGrowthInf [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) (U : SetRel X X) :
    liminf (fun t : ℝ ↦ ENNReal.log (flowPressureNetSum ϕ F U t) / (t : EReal)) atTop =
      expGrowthInf (fun n : ℕ ↦ flowPressureNetSum ϕ F U n) := by
  refine le_antisymm ?_ ?_
  · rw [le_expGrowthInf_iff]
    intro b hb
    have hev := eventually_lt_of_lt_liminf hb
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_gt_atTop (0 : ℕ)] with
      n hn hpos
    rw [← ENNReal.log_le_log_iff, EReal.log_exp]
    apply (EReal.le_div_iff_mul_le (by exact_mod_cast hpos) (EReal.natCast_ne_top n)).1
    simpa only [EReal.coe_coe_eq_natCast] using hn.le
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
    obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real hb
    exact hc.not_ge (le_liminf_of_le (h := le_log_flowPressureNetSum_div_eventually ϕ F U
      (EReal.coe_lt_coe_iff.1 hcb) hb'))

end FiniteHorizon

variable [UniformSpace X]

/-- Flow pressure is the supremum of the lower growth rates of continuous-orbit Bowen net sums
over natural time horizons. -/
theorem flowTopologicalPressure_eq_iSup_expGrowthInf_flowPressureNetSum [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) :
    flowTopologicalPressure ϕ F =
      ⨆ U ∈ 𝓤 X, expGrowthInf (fun n : ℕ ↦ flowPressureNetSum ϕ F U n) := by
  refine le_antisymm ?_ ?_
  · let G : C(X, ℝ) := ⟨flowTimeOnePotential ϕ F, continuous_flowTimeOnePotential ϕ F⟩
    rw [flowTopologicalPressure_def, show flowTimeOnePotential ϕ F = ⇑G from rfl,
      topologicalPressure_eq_iSup_expGrowthInf_pressureNetSum
        (CompactSpace.uniformContinuous_of_continuous (ϕ.continuous_toFun 1)) G]
    exact iSup₂_mono fun U _ ↦ expGrowthInf_monotone fun n ↦
      pressureNetSum_timeOne_le_flowPressureNetSum ϕ F U n
  · rw [flowTopologicalPressure_eq_iSup_expGrowthSup_flowPressureNetSum]
    exact iSup₂_mono fun _ _ ↦ expGrowthInf_le_expGrowthSup

/-- Any basis of the uniformity computes the supremum of the lower continuous-orbit growth
rates. -/
theorem flowTopologicalPressure_eq_iSup_basis_expGrowthInf_flowPressureNetSum [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) {ι : Sort*} {p : ι → Prop} {U : ι → SetRel X X}
    (h : (𝓤 X).HasBasis p U) :
    flowTopologicalPressure ϕ F =
      ⨆ (i : ι) (_ : p i), expGrowthInf (fun n : ℕ ↦ flowPressureNetSum ϕ F (U i) n) := by
  rw [flowTopologicalPressure_eq_iSup_expGrowthInf_flowPressureNetSum]
  refine le_antisymm (iSup₂_le fun V hV ↦ ?_)
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le (U i) (h.mem_of_mem hi) le_rfl)
  obtain ⟨i, hi, hUV⟩ := h.mem_iff.1 hV
  exact le_iSup₂_of_le i hi (expGrowthInf_monotone fun n ↦
    flowPressureNetSum_antitone ϕ F n hUV)

/-- Flow pressure is the supremum of the lower growth rates of continuous-orbit Bowen net sums
over real time horizons. -/
theorem flowTopologicalPressure_eq_iSup_liminf_flowPressureNetSum [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) :
    flowTopologicalPressure ϕ F =
      ⨆ U ∈ 𝓤 X,
        liminf (fun t : ℝ ↦ ENNReal.log (flowPressureNetSum ϕ F U t) / (t : EReal)) atTop := by
  simp_rw [liminf_log_flowPressureNetSum_div_eq_expGrowthInf]
  exact flowTopologicalPressure_eq_iSup_expGrowthInf_flowPressureNetSum ϕ F

section Metric

variable {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
  (ϕ : Flow ℝ Y) (F : C(Y, ℝ))

/-- The lower growth rates for disjoint open continuous-orbit Bowen balls converge to the
flow pressure as the radius decreases to zero. -/
theorem tendsto_expGrowthInf_flowPressureNetSum_dist_lt :
    Tendsto (fun ε : ℝ ↦ expGrowthInf fun n : ℕ ↦
      flowPressureNetSum ϕ F {p | dist p.1 p.2 < ε} n) (𝓝[>] 0)
      (𝓝 (flowTopologicalPressure ϕ F)) := by
  rw [flowTopologicalPressure_eq_iSup_basis_expGrowthInf_flowPressureNetSum ϕ F
    Metric.uniformity_basis_dist]
  have h : Antitone fun U ↦ expGrowthInf fun n : ℕ ↦ flowPressureNetSum ϕ F U n :=
    fun _ _ hUV ↦ expGrowthInf_monotone fun n ↦ flowPressureNetSum_antitone ϕ F n hUV
  exact (h.comp_monotone Metric.monotone_ofPred_dist_lt).tendsto_nhdsGT_biSup 0

/-- The lower growth rates for disjoint closed continuous-orbit Bowen balls converge to the
flow pressure as the radius decreases to zero. -/
theorem tendsto_expGrowthInf_flowPressureNetSum_dist_le :
    Tendsto (fun ε : ℝ ↦ expGrowthInf fun n : ℕ ↦
      flowPressureNetSum ϕ F {p | dist p.1 p.2 ≤ ε} n) (𝓝[>] 0)
      (𝓝 (flowTopologicalPressure ϕ F)) := by
  rw [flowTopologicalPressure_eq_iSup_basis_expGrowthInf_flowPressureNetSum ϕ F
    Metric.uniformity_basis_dist_le]
  have h : Antitone fun U ↦ expGrowthInf fun n : ℕ ↦ flowPressureNetSum ϕ F U n :=
    fun _ _ hUV ↦ expGrowthInf_monotone fun n ↦ flowPressureNetSum_antitone ϕ F n hUV
  exact (h.comp_monotone Metric.monotone_ofPred_dist_le).tendsto_nhdsGT_biSup 0

/-- For open Bowen balls, the lower growth rates at real horizons converge to flow pressure
as the radius decreases to zero. -/
theorem tendsto_liminf_flowPressureNetSum_dist_lt :
    Tendsto (fun ε : ℝ ↦ liminf (fun t : ℝ ↦
      ENNReal.log (flowPressureNetSum ϕ F {p | dist p.1 p.2 < ε} t) / (t : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (flowTopologicalPressure ϕ F)) := by
  simpa only [liminf_log_flowPressureNetSum_div_eq_expGrowthInf] using
    tendsto_expGrowthInf_flowPressureNetSum_dist_lt ϕ F

/-- For closed Bowen balls, the lower growth rates at real horizons converge to flow pressure
as the radius decreases to zero. -/
theorem tendsto_liminf_flowPressureNetSum_dist_le :
    Tendsto (fun ε : ℝ ↦ liminf (fun t : ℝ ↦
      ENNReal.log (flowPressureNetSum ϕ F {p | dist p.1 p.2 ≤ ε} t) / (t : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (flowTopologicalPressure ϕ F)) := by
  simpa only [liminf_log_flowPressureNetSum_div_eq_expGrowthInf] using
    tendsto_expGrowthInf_flowPressureNetSum_dist_le ϕ F

end Metric

end Flow
