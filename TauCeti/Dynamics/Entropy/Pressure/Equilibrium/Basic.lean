/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
import TauCeti.Dynamics.TopologicalEntropy.Iterate
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Equilibrium states and measures of maximal entropy

An equilibrium state is an invariant probability whose entropy plus mean potential equals
topological pressure. At zero potential it is a measure of maximal entropy. The definitions
use extended real equalities and retain their meaning when the pressure is infinite.
-/

public section

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [UniformSpace X] [MeasurableSpace X]
  {T : X → X} {φ : X → ℝ} {ν : ProbabilityMeasure X}

/-- An invariant probability whose entropy plus mean potential equals topological pressure. -/
def IsEquilibriumState (T : X → X) (φ : X → ℝ) (ν : ProbabilityMeasure X) : Prop :=
  ν ∈ invariantProbabilities T ∧
    (measureEntropy (ν : Measure X) T : EReal) + (∫ x, φ x ∂(ν : Measure X)) =
      topologicalPressure T φ

/-- An invariant probability whose entropy equals topological entropy. -/
def IsMeasureOfMaximalEntropy (T : X → X) (ν : ProbabilityMeasure X) : Prop :=
  ν ∈ invariantProbabilities T ∧ (measureEntropy (ν : Measure X) T : EReal) = coverEntropy T univ

/-- Invariance and realization of pressure characterize equilibrium states. -/
theorem isEquilibriumState_def : IsEquilibriumState T φ ν ↔
    ν ∈ invariantProbabilities T ∧
      (measureEntropy (ν : Measure X) T : EReal) + (∫ x, φ x ∂(ν : Measure X)) =
        topologicalPressure T φ := Iff.rfl

/-- An invariant probability realizing the pressure is an equilibrium state. -/
theorem IsEquilibriumState.of_mem_invariantProbabilities (hν : ν ∈ invariantProbabilities T)
    (h : (measureEntropy (ν : Measure X) T : EReal) + (∫ x, φ x ∂(ν : Measure X)) =
      topologicalPressure T φ) : IsEquilibriumState T φ ν :=
  isEquilibriumState_def.2 ⟨hν, h⟩

/-- An equilibrium state is invariant. -/
theorem IsEquilibriumState.mem_invariantProbabilities (h : IsEquilibriumState T φ ν) :
    ν ∈ invariantProbabilities T :=
  (isEquilibriumState_def.1 h).1

/-- The free energy of an equilibrium state is the pressure. -/
theorem IsEquilibriumState.pressure_eq (h : IsEquilibriumState T φ ν) :
    topologicalPressure T φ =
      (measureEntropy (ν : Measure X) T : EReal) + (∫ x, φ x ∂(ν : Measure X)) :=
  (isEquilibriumState_def.1 h).2.symm

/-- Invariance and the entropy equality characterize measures of maximal entropy. -/
theorem isMeasureOfMaximalEntropy_def : IsMeasureOfMaximalEntropy T ν ↔
    ν ∈ invariantProbabilities T ∧
      (measureEntropy (ν : Measure X) T : EReal) = coverEntropy T univ :=
  Iff.rfl

/-- An invariant probability realizing the topological entropy has maximal entropy. -/
theorem IsMeasureOfMaximalEntropy.of_mem_invariantProbabilities (hν : ν ∈ invariantProbabilities T)
    (h : (measureEntropy (ν : Measure X) T : EReal) = coverEntropy T univ) :
    IsMeasureOfMaximalEntropy T ν :=
  isMeasureOfMaximalEntropy_def.2 ⟨hν, h⟩

/-- A measure of maximal entropy is invariant. -/
theorem IsMeasureOfMaximalEntropy.mem_invariantProbabilities (h : IsMeasureOfMaximalEntropy T ν) :
    ν ∈ invariantProbabilities T :=
  (isMeasureOfMaximalEntropy_def.1 h).1

/-- The entropy of a measure of maximal entropy equals topological entropy. -/
theorem IsMeasureOfMaximalEntropy.measureEntropy_eq (h : IsMeasureOfMaximalEntropy T ν) :
    (measureEntropy (ν : Measure X) T : EReal) = coverEntropy T univ :=
  (isMeasureOfMaximalEntropy_def.1 h).2

/-- Measures of maximal entropy are the equilibrium states at zero potential. -/
theorem isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero :
    IsMeasureOfMaximalEntropy T ν ↔ IsEquilibriumState T 0 ν := by
  simp [isMeasureOfMaximalEntropy_def, isEquilibriumState_def, topologicalPressure_zero]

/-- Adding a constant to an integrable potential preserves its equilibrium states. -/
theorem isEquilibriumState_add_const_iff (hφ : Integrable φ (ν : Measure X)) (c : ℝ) :
    IsEquilibriumState T (fun x ↦ φ x + c) ν ↔ IsEquilibriumState T φ ν := by
  rw [isEquilibriumState_def, isEquilibriumState_def, topologicalPressure_add_const]
  rw [integral_add hφ (integrable_const c), integral_const, probReal_univ, one_smul,
    EReal.coe_add, ← add_assoc]
  simp only [add_comm _ (c : EReal), (EReal.addLECancellable_coe c).inj_right]

section Compact

variable [CompactSpace X] [OpensMeasurableSpace X]

/-- A continuous coboundary leaves the equilibrium predicate unchanged on a compact space. -/
theorem isEquilibriumState_add_coboundary_iff (hφ : Integrable φ (ν : Measure X))
    (ψ : C(X, ℝ)) :
    IsEquilibriumState T (φ + (ψ ∘ T - ψ)) ν ↔ IsEquilibriumState T φ ν := by
  rw [isEquilibriumState_def, isEquilibriumState_def,
    topologicalPressure_add_coboundary_continuousMap]
  apply and_congr_right
  intro hn
  have hT := mem_invariantProbabilities.1 hn
  have hψ : Integrable ψ (ν : Measure X) := ψ.integrable _
  have hψT : Integrable (ψ ∘ T) (ν : Measure X) := hT.integrable_comp_of_integrable hψ
  have hint : (∫ x, (ψ ∘ T) x ∂(ν : Measure X)) = ∫ x, ψ x ∂(ν : Measure X) := by
    simp only [Function.comp_apply]
    rw [← integral_map hT.measurable.aemeasurable ψ.continuous.aestronglyMeasurable, hT.map_eq]
  rw [integral_add' hφ (hψT.sub hψ), integral_sub' hψT hψ, hint, sub_self, add_zero]

/-- Adding a continuous coboundary and a constant preserves the equilibrium states. -/
theorem isEquilibriumState_add_coboundary_add_const_iff
    (hφ : Integrable φ (ν : Measure X)) (ψ : C(X, ℝ)) (c : ℝ) :
    IsEquilibriumState T (fun x ↦ φ x + (ψ (T x) - ψ x) + c) ν ↔
      IsEquilibriumState T φ ν := by
  by_cases hν : ν ∈ invariantProbabilities T
  · have hψ := ψ.integrable (ν : Measure X)
    have hψT := (mem_invariantProbabilities.1 hν).integrable_comp_of_integrable hψ
    exact (isEquilibriumState_add_const_iff
      (hφ.add (hψT.sub hψ)) c).trans (isEquilibriumState_add_coboundary_iff hφ ψ)
  · simp [isEquilibriumState_def, hν]

omit [OpensMeasurableSpace X] in
/-- At infinite topological entropy, the equilibrium states of any continuous potential are
exactly the invariant measures of infinite entropy. -/
theorem isEquilibriumState_iff_measureEntropy_eq_top (φ : C(X, ℝ))
    (htop : coverEntropy T univ = ⊤) :
    IsEquilibriumState T φ ν ↔
      ν ∈ invariantProbabilities T ∧ measureEntropy (ν : Measure X) T = ∞ := by
  rw [isEquilibriumState_def, (topologicalPressure_continuousMap_eq_top_iff T φ).2 htop,
    EReal.add_coe_eq_top_iff, EReal.coe_ennreal_eq_top_iff]

variable [(ν : Measure X).WeaklyRegular]

/-- Under finite topological entropy, the equilibrium-state equality is equivalent to equality
of the corresponding finite real values. -/
theorem isEquilibriumState_iff_toReal (φ : C(X, ℝ))
    (hfinite : coverEntropy T univ < ⊤) :
    IsEquilibriumState T φ ν ↔ ν ∈ invariantProbabilities T ∧
      (measureEntropy (ν : Measure X) T).toReal + (∫ x, φ x ∂(ν : Measure X)) =
        (topologicalPressure T φ).toReal := by
  rw [isEquilibriumState_def]
  apply and_congr_right
  intro hν
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  have he := measureEntropy_ne_top_of_coverEntropy_lt_top (mem_invariantProbabilities.1 hν) hfinite
  rw [← EReal.coe_ennreal_toReal he, ← EReal.coe_add,
    ← coe_toReal_topologicalPressure hfinite φ, EReal.coe_eq_coe_iff, EReal.toReal_coe]

/-- Under finite topological entropy, the maximal-entropy equality is equivalent to equality
of the corresponding finite real values. -/
theorem isMeasureOfMaximalEntropy_iff_toReal
    (hfinite : coverEntropy T univ < ⊤) :
    IsMeasureOfMaximalEntropy T ν ↔ ν ∈ invariantProbabilities T ∧
      (measureEntropy (ν : Measure X) T).toReal = (coverEntropy T univ).toReal := by
  rw [isMeasureOfMaximalEntropy_def]
  apply and_congr_right
  intro hν
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  have hbot := (EReal.bot_lt_zero.trans_le (coverEntropy_nonneg T univ_nonempty)).ne'
  rw [← EReal.coe_ennreal_toReal (measureEntropy_ne_top_of_coverEntropy_lt_top
    (mem_invariantProbabilities.1 hν) hfinite),
    ← EReal.coe_toReal hfinite.ne hbot, EReal.coe_eq_coe_iff, EReal.toReal_coe]

/-- For a map of a compact uniform space with zero topological entropy, a weakly regular
probability measure is a measure of maximal entropy if and only if it is invariant. -/
theorem isMeasureOfMaximalEntropy_iff_mem_invariantProbabilities_of_coverEntropy_eq_zero
    (h0 : coverEntropy T univ = 0) :
    IsMeasureOfMaximalEntropy T ν ↔ ν ∈ invariantProbabilities T := by
  refine ⟨IsMeasureOfMaximalEntropy.mem_invariantProbabilities, fun hν ↦ ?_⟩
  refine IsMeasureOfMaximalEntropy.of_mem_invariantProbabilities hν ?_
  have hmp : MeasurePreserving T (ν : Measure X) (ν : Measure X) :=
    mem_invariantProbabilities.1 hν
  have hk (k : ℕ) (hk0 : k ≠ 0) :
      measureEntropy (ν : Measure X) T ≤ ENNReal.ofReal (Real.log 2 / k) := by
    have hcov : coverEntropy T^[k] univ ≤ 0 := by
      simpa [h0] using coverEntropy_iterate_le hk0 T univ
    have hle : (measureEntropy (ν : Measure X) T^[k] : EReal) ≤ Real.log 2 := by
      simpa using (measureEntropy_le_log_two_add_coverEntropy (hmp.iterate k)).trans
        (add_le_add_right hcov _)
    rw [EReal.coe_ennreal_le_coe_iff_le_ofReal (Real.log_nonneg one_le_two),
      measureEntropy_iterate hmp] at hle
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0),
      ENNReal.ofReal_natCast,
      ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hk0)) (Or.inl (ENNReal.natCast_ne_top k)),
      mul_comm]
    exact hle
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.log 2 / k)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  have hzero : measureEntropy (ν : Measure X) T = 0 :=
    nonpos_iff_eq_zero.1 <| ge_of_tendsto hlim
      (eventually_atTop.2 ⟨1, fun k hk1 ↦ hk k (by omega)⟩)
  rw [hzero, h0, EReal.coe_ennreal_zero]

/-- For a map of a compact uniform space with zero topological entropy, a weakly regular
probability measure is an equilibrium state of the zero potential if and only if it is
invariant. -/
theorem isEquilibriumState_zero_iff_mem_invariantProbabilities_of_coverEntropy_eq_zero
    (h0 : coverEntropy T univ = 0) :
    IsEquilibriumState T 0 ν ↔ ν ∈ invariantProbabilities T :=
  isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero.symm.trans
    (isMeasureOfMaximalEntropy_iff_mem_invariantProbabilities_of_coverEntropy_eq_zero h0)

end Compact

end TauCeti
