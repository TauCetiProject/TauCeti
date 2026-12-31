/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen.Basic
import TauCeti.Analysis.Asymptotics.ExpGrowth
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
as the radius decreases to zero. Together with `TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen.Basic`
this shows that the growth rate may be taken with `limsup` or `liminf`, over real or natural
horizons, and with either separation convention.

The lower bound comes from the time-one map: its separated sums are dominated by the flow sums,
and the liminf separated form of its pressure is
`TauCeti.topologicalPressure_eq_iSup_expGrowthInf_pressureNetSum`. The upper bound is the
`limsup` formula. Between natural and real horizons, an orbit integral changes by at most `‖F‖`
when rounding the horizon down to an integer, so
`ExpGrowth.liminf_log_div_eq_expGrowthInf_of_le_exp_mul` applies.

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

/-- At each entourage, the lower growth rate at real time horizons agrees with the lower growth
rate at natural horizons. -/
theorem liminf_log_flowPressureNetSum_div_eq_expGrowthInf [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) (U : SetRel X X) :
    liminf (fun t : ℝ ↦ ENNReal.log (flowPressureNetSum ϕ F U t) / (t : EReal)) atTop =
      expGrowthInf (fun n : ℕ ↦ flowPressureNetSum ϕ F U n) :=
  liminf_log_div_eq_expGrowthInf_of_le_exp_mul fun _ _ _ hab ↦
    flowPressureNetSum_le_mul_of_le ϕ F U hab

/-- The lower growth rate of continuous-orbit Bowen net sums at natural horizons is antitone in
the entourage. -/
theorem expGrowthInf_flowPressureNetSum_antitone (ϕ : Flow ℝ X) (F : C(X, ℝ)) :
    Antitone fun U ↦ expGrowthInf fun n : ℕ ↦ flowPressureNetSum ϕ F U n :=
  fun _ _ hUV ↦ expGrowthInf_monotone fun n ↦ flowPressureNetSum_antitone ϕ F n hUV

end FiniteHorizon

variable [UniformSpace X]

/-- Flow pressure is the supremum of the lower growth rates of continuous-orbit Bowen net sums
over natural time horizons. -/
theorem flowTopologicalPressure_eq_iSup_expGrowthInf_flowPressureNetSum [CompactSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) :
    flowTopologicalPressure ϕ F =
      ⨆ U ∈ 𝓤 X, expGrowthInf (fun n : ℕ ↦ flowPressureNetSum ϕ F U n) := by
  refine le_antisymm ?_ ?_
  · rw [flowTopologicalPressure_def, ← ContinuousMap.coe_mk (flowTimeOnePotential ϕ F)
      (continuous_flowTimeOnePotential ϕ F), topologicalPressure_eq_iSup_expGrowthInf_pressureNetSum
        (CompactSpace.uniformContinuous_of_continuous (ϕ.continuous_toFun 1))]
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
  exact h.biInf_mem (β := ERealᵒᵈ) (expGrowthInf_flowPressureNetSum_antitone ϕ F)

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
  exact ((expGrowthInf_flowPressureNetSum_antitone ϕ F).comp_monotone
    Metric.monotone_ofPred_dist_lt).tendsto_nhdsGT_biSup 0

/-- The lower growth rates for disjoint closed continuous-orbit Bowen balls converge to the
flow pressure as the radius decreases to zero. -/
theorem tendsto_expGrowthInf_flowPressureNetSum_dist_le :
    Tendsto (fun ε : ℝ ↦ expGrowthInf fun n : ℕ ↦
      flowPressureNetSum ϕ F {p | dist p.1 p.2 ≤ ε} n) (𝓝[>] 0)
      (𝓝 (flowTopologicalPressure ϕ F)) := by
  rw [flowTopologicalPressure_eq_iSup_basis_expGrowthInf_flowPressureNetSum ϕ F
    Metric.uniformity_basis_dist_le]
  exact ((expGrowthInf_flowPressureNetSum_antitone ϕ F).comp_monotone
    Metric.monotone_ofPred_dist_le).tendsto_nhdsGT_biSup 0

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
