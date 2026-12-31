/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
import TauCeti.Dynamics.Entropy.Pressure.FullShift
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.Specification
import TauCeti.Dynamics.SymbolicDynamics.BowenBall
import TauCeti.Dynamics.SymbolicDynamics.Expansive
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.Examples.Dynamics.Specification.FullShift

/-!
# Gibbs measures on the one-sided full shift

Let `α` be a finite discrete alphabet, and give `ℕ → α` the metric `dist x y = (1/2)^n`,
where `n` is the first coordinate at which `x` and `y` differ (Mathlib's `PiNat.metricSpace`). For
`(1/2)^(m+1) < ε ≤ (1/2)^m` and `n ≥ 1` the Bowen ball `B_n(x, ε)` of the shift is the cylinder
fixing the coordinates `0, …, n + m - 1` (`TauCeti.ball_dynEntourage_shift_piNat`).

* `TauCeti.Examples.isGibbsMeasure_infinitePi`: the Bernoulli measure whose letter `a` has mass
  `p_a = exp (f a) / ∑ b, exp (f b)` is a Gibbs measure for the potential `x ↦ f (x 0)`. The ratio
  in the definition is the product of `p_(x k)` over the `m` coordinates `n ≤ k < n + m`, so it lies
  between `(min p)^m` and `1`.
* `TauCeti.Examples.isGibbsMeasure_infinitePi_uniform`: the uniform Bernoulli measure is a Gibbs
  measure for the potential `0`.
* `TauCeti.Examples.not_isGibbsMeasure_dirac`: if the alphabet has two letters, a Dirac mass is not
  a Gibbs measure for any potential.
* `TauCeti.Examples.exists_isGibbsMeasure_isEquilibriumState_shift`: every continuous potential with
  the Bowen property has an equilibrium state that is a Gibbs measure.
-/

public section

open Dynamics Function MeasureTheory Set SymbolicDynamics.FullShift

namespace TauCeti.Examples

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **Check: Bernoulli measures are Gibbs measures.** On the one-sided full shift over a finite
alphabet, with the metric `dist x y = (1/2)^n`, `n` the first coordinate at which `x` and `y`
differ, the Bernoulli measure whose letter `a` has mass `exp (f a) / ∑ b, exp (f b)` is a Gibbs
measure for the potential `x ↦ f (x 0)`. -/
theorem isGibbsMeasure_infinitePi [Fintype α] (f : α → ℝ) (p : Measure α) [IsProbabilityMeasure p]
    (hp : ∀ a, p.real {a} = Real.exp (f a) / ∑ b, Real.exp (f b)) :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    IsGibbsMeasure (shift (1 : ℕ)) (fun x : ℕ → α ↦ f (x 0))
      (Measure.infinitePi fun _ : ℕ ↦ p) := by
  let := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
  have := nonempty_of_isProbabilityMeasure p
  have hZ : 0 < ∑ b, Real.exp (f b) :=
    Finset.sum_pos (fun a _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hpos (a : α) : 0 < p.real {a} := by rw [hp]; exact div_pos (Real.exp_pos _) hZ
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min fun a ↦ p.real {a}
  refine isGibbsMeasure_iff.2 ⟨1, one_pos, fun ε hε hle ↦ ?_⟩
  obtain ⟨m, h₁, h₂⟩ := exists_nat_pow_near_of_lt_one hε hle (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  refine ⟨(p.real {a₀} ^ m)⁻¹,
    (one_le_inv₀ (pow_pos (hpos a₀) m)).2 (pow_le_one₀ measureReal_nonneg measureReal_le_one),
    fun x n hn ↦ ?_⟩
  have hball : (Measure.infinitePi fun _ : ℕ ↦ p).real
      ((dynEntourage (shift (1 : ℕ)) {p : (ℕ → α) × (ℕ → α) | dist p.1 p.2 < ε} n).ball x) =
        ∏ i ∈ Finset.range (n + m), p.real {x i} := by
    rw [ball_dynEntourage_shift_piNat h₁ h₂ hn, PiNat.cylinder_eq_pi, measureReal_def,
      Measure.infinitePi_pi _ fun i _ ↦ measurableSet_singleton _, ENNReal.toReal_prod]
    simp only [measureReal_def]
  have hexp : Real.exp (-(n * (topologicalPressure (shift (1 : ℕ))
      (fun x : ℕ → α ↦ f (x 0))).toReal) + birkhoffSum (shift (1 : ℕ)) (fun x ↦ f (x 0)) n x) =
        ∏ i ∈ Finset.range n, p.real {x i} := by
    rw [topologicalPressure_shift_piNat_comp_eval_zero]
    simp [birkhoffSum, Real.exp_add, Real.exp_neg, Real.exp_sum, Real.exp_natCast_mul,
      Real.exp_log hZ, hp, div_eq_inv_mul, Finset.prod_mul_distrib]
  rw [hball, hexp, Finset.prod_range_add,
    mul_div_cancel_left₀ _ (Finset.prod_pos fun i _ ↦ hpos _).ne', inv_inv]
  constructor
  · calc p.real {a₀} ^ m = ∏ _i ∈ Finset.range m, p.real {a₀} := by simp
      _ ≤ ∏ i ∈ Finset.range m, p.real {x (n + i)} :=
        Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ ha₀ _
  · exact (Finset.prod_le_one₀ (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦ measureReal_le_one).trans
      ((one_le_inv₀ (pow_pos (hpos a₀) m)).2 (pow_le_one₀ measureReal_nonneg measureReal_le_one))

/-- **Check: the uniform Bernoulli measure** on the one-sided full shift is a Gibbs measure for the
potential `0`. -/
theorem isGibbsMeasure_infinitePi_uniform [Fintype α] (p : Measure α) [IsProbabilityMeasure p]
    (hp : ∀ a, p.real {a} = (Fintype.card α : ℝ)⁻¹) :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    IsGibbsMeasure (shift (1 : ℕ)) (0 : (ℕ → α) → ℝ) (Measure.infinitePi fun _ : ℕ ↦ p) :=
  isGibbsMeasure_infinitePi (fun _ ↦ 0) p fun a ↦ by simp [hp]

/-- **Check: a Dirac mass is not a Gibbs measure** on the one-sided full shift over an alphabet with
at least two letters, for any potential: it gives mass `0` to a nonempty open cylinder that does not
contain `x`. -/
theorem not_isGibbsMeasure_dirac [Nontrivial α] (φ : (ℕ → α) → ℝ) (x : ℕ → α) :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    ¬ IsGibbsMeasure (shift (1 : ℕ)) φ (Measure.dirac x) := by
  let := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
  intro h
  have := h.isOpenPosMeasure
  obtain ⟨a, ha⟩ := exists_ne (x 0)
  have hopen : IsOpen ((fun y : ℕ → α ↦ y 0) ⁻¹' {a}) :=
    (isOpen_discrete {a}).preimage (continuous_apply 0)
  refine IsOpen.measure_ne_zero (Measure.dirac x) hopen ⟨fun _ ↦ a, rfl⟩ ?_
  rw [Measure.dirac_apply' _ ((measurable_pi_apply 0) (measurableSet_singleton a))]
  simp [ha.symm]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **Check: existence of Gibbs equilibrium states on the one-sided full shift.** Over a finite
nonempty alphabet the full shift is positively expansive and has specification, so every continuous
potential with the Bowen property has an equilibrium state that is a Gibbs measure. -/
theorem exists_isGibbsMeasure_isEquilibriumState_shift [Finite α] [Nonempty α]
    [MeasurableSpace (ℕ → α)] [BorelSpace (ℕ → α)] :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    ∀ φ : C(ℕ → α, ℝ), HasBowenProperty (shift (1 : ℕ)) φ →
      ∃ ν : ProbabilityMeasure (ℕ → α),
        IsGibbsMeasure (shift (1 : ℕ)) φ ν ∧ IsEquilibriumState (shift (1 : ℕ)) φ ν := by
  let := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
  intro φ hφ
  exact isPositivelyExpansive_shift_piNat.exists_isGibbsMeasure_isEquilibriumState (by norm_num)
    (continuous_shift _) hasStrongSpecification_shift_piNat.hasWeakSpecification φ hφ

end TauCeti.Examples
