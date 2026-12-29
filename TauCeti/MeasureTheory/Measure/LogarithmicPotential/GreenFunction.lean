/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Equilibrium
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Exterior

/-!
# The logarithmic Green function with pole at infinity

For a probability measure `μ` with logarithmic energy `I(μ)` and logarithmic potential `U^μ`, we
define the extended-real function `g = I(μ) - U^μ`. When `μ` is an equilibrium measure of a compact
set `K ⊆ ℂ` of positive logarithmic capacity, this is the Green function of the complement of `K`
with pole at infinity: it is harmonic off `K`, and `g(z) = log ‖z‖ - log (cap K) + o(1)` as
`z → ∞`.

Harmonicity off a compact carrier holds for every probability measure, and the behaviour at
infinity for every probability measure of finite energy with bounded carrier, with the energy as
the constant. The nonnegativity of `g` and its boundary values on `K` are not treated here.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.logGreenFunction μ`: the function `I(μ) - U^μ`.

## Main statements

In the namespace `MeasureTheory.ProbabilityMeasure`:

* `logGreenFunction_eq_add_measure_logarithmicPotential_of_notMem`: off a compact carrier, `g` is
  the energy plus the real-valued potential `∫ log ‖z - w‖ dμ(w)`.
* `harmonicOnNhd_toReal_logGreenFunction`: the real value of `g` is harmonic off a compact carrier.
* `tendsto_toReal_logGreenFunction_sub_log_norm`: `g(z) - log ‖z‖ → I(μ)` at infinity, for finite
  energy.
* `IsEquilibriumMeasure.logGreenFunction_eq`: for an equilibrium measure of a compact set `K`,
  `g = -log (cap K) - U^μ`.
* `IsEquilibriumMeasure.tendsto_toReal_logGreenFunction_sub_log_norm`: for an equilibrium measure
  of a compact set `K` of positive capacity, `g(z) - log ‖z‖ → -log (cap K)` at infinity.

## References

* H. Stahl and V. Totik, *General Orthogonal Polynomials*, Cambridge University Press, 1992,
  Appendix A.V, pp. 227–228, in particular (A.10).
* J. B. Conway, *Functions of One Complex Variable II*, Springer, 1995, Chapter 19, Theorem 5.3,
  p. 230.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Set Topology

namespace MeasureTheory.ProbabilityMeasure

section Definition

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- The logarithmic Green function `x ↦ I(μ) - U^μ(x)` of a probability measure `μ`, where `I(μ)`
is the logarithmic energy and `U^μ` the logarithmic potential. For an equilibrium measure of a
compact set `K ⊆ ℂ` of positive logarithmic capacity it is the Green function of `Kᶜ` with pole at
infinity. Where the energy and the potential are both `⊤`, the value is `⊥`. -/
def logGreenFunction (μ : ProbabilityMeasure α) (x : α) : EReal :=
  μ.logarithmicEnergy - μ.logPotential x

/-- Defining formula for `MeasureTheory.ProbabilityMeasure.logGreenFunction`. -/
theorem logGreenFunction_def (μ : ProbabilityMeasure α) (x : α) :
    μ.logGreenFunction x = μ.logarithmicEnergy - μ.logPotential x := by
  rw [logGreenFunction]

/-- For an equilibrium measure of a compact set `K`, the logarithmic Green function is
`-log (logarithmicCapacity K)` minus the potential. -/
theorem IsEquilibriumMeasure.logGreenFunction_eq {K : Set α} {μ : ProbabilityMeasure α}
    (hK : IsCompact K) (hμ : IsEquilibriumMeasure K μ) (x : α) :
    μ.logGreenFunction x = -ENNReal.log (TauCeti.logarithmicCapacity K) - μ.logPotential x := by
  rw [logGreenFunction_def, hμ.logarithmicEnergy_eq_neg_log_logarithmicCapacity hK]

end Definition

variable {μ : ProbabilityMeasure ℂ} {K : Set ℂ}

/-- Off a compact carrier, the logarithmic Green function is the logarithmic energy plus the
real-valued potential `∫ log ‖z - w‖ dμ(w)`. -/
theorem logGreenFunction_eq_add_measure_logarithmicPotential_of_notMem (hK : IsCompact K)
    (hμ : (μ : Measure ℂ) Kᶜ = 0) {z : ℂ} (hz : z ∉ K) :
    μ.logGreenFunction z =
      μ.logarithmicEnergy + ((μ : Measure ℂ).logarithmicPotential z : EReal) := by
  rw [logGreenFunction_def, logPotential_eq_neg_measure_logarithmicPotential_of_notMem hK hμ hz,
    sub_eq_add_neg, EReal.coe_neg, neg_neg]

/-- The real value of the logarithmic Green function is harmonic off a compact carrier. For
infinite energy this real value is zero there. -/
theorem harmonicOnNhd_toReal_logGreenFunction (hK : IsCompact K) (hμ : (μ : Measure ℂ) Kᶜ = 0) :
    HarmonicOnNhd (fun z ↦ (μ.logGreenFunction z).toReal) Kᶜ := by
  have hg : ∀ z ∈ Kᶜ, (fun z ↦ (μ.logGreenFunction z).toReal) =ᶠ[𝓝 z] fun z ↦
      (μ.logarithmicEnergy + ((μ : Measure ℂ).logarithmicPotential z : EReal)).toReal := by
    intro z hz
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    rw [logGreenFunction_eq_add_measure_logarithmicPotential_of_notMem hK hμ hw]
  intro z hz
  rw [harmonicAt_congr_nhds (hg z hz)]
  induction μ.logarithmicEnergy with
  | bot => simp
  | top => simp
  | coe I =>
    simp only [← EReal.coe_add, EReal.toReal_coe]
    exact (harmonicAt_const I).add (Measure.harmonicOnNhd_logarithmicPotential hK hμ z hz)

/-- For a probability measure of finite logarithmic energy with bounded carrier, the logarithmic
Green function is `log ‖z‖ + I(μ) + o(1)` at infinity. -/
theorem tendsto_toReal_logGreenFunction_sub_log_norm (hK : IsBounded K)
    (hμ : (μ : Measure ℂ) Kᶜ = 0) (hI : μ.logarithmicEnergy ≠ ⊤) :
    Tendsto (fun z ↦ (μ.logGreenFunction z).toReal - Real.log ‖z‖) (cobounded ℂ)
      (𝓝 μ.logarithmicEnergy.toReal) := by
  have hμcl : (μ : Measure ℂ) (closure K)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr subset_closure) hμ
  have h := (Measure.tendsto_logarithmicPotential_sub_mul_log_norm hK hμ).const_add
    μ.logarithmicEnergy.toReal
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [isBounded_def.mp hK.closure] with z hz
  rw [logGreenFunction_eq_add_measure_logarithmicPotential_of_notMem hK.isCompact_closure hμcl hz,
    EReal.toReal_add hI (logarithmicEnergy_ne_bot hK (mem_ae_iff.mpr hμ)) (EReal.coe_ne_top _)
      (EReal.coe_ne_bot _), EReal.toReal_coe, probReal_univ, one_mul, add_sub_assoc]

/-- For an equilibrium measure of a compact set `K` of positive logarithmic capacity, the
logarithmic Green function is `log ‖z‖ - log (logarithmicCapacity K) + o(1)` at infinity. -/
theorem IsEquilibriumMeasure.tendsto_toReal_logGreenFunction_sub_log_norm (hK : IsCompact K)
    (hcap : TauCeti.logarithmicCapacity K ≠ 0) (hμ : IsEquilibriumMeasure K μ) :
    Tendsto (fun z ↦ (μ.logGreenFunction z).toReal - Real.log ‖z‖) (cobounded ℂ)
      (𝓝 (-Real.log (TauCeti.logarithmicCapacity K).toReal)) := by
  have hI := hμ.logarithmicEnergy_eq_neg_log_logarithmicCapacity hK
  have h := ProbabilityMeasure.tendsto_toReal_logGreenFunction_sub_log_norm hK.isBounded
    (isEquilibriumMeasure_iff.mp hμ).1 (by simpa [hI] using hcap)
  have htop : TauCeti.logarithmicCapacity K ≠ ⊤ :=
    ne_top_of_le_ne_top hK.isBounded.ediam_ne_top (TauCeti.logarithmicCapacity_le_ediam K)
  rwa [hI, ENNReal.log_pos_real hcap htop, ← EReal.coe_neg, EReal.toReal_coe] at h

end MeasureTheory.ProbabilityMeasure
