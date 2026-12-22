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
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
import TauCeti.Dynamics.Entropy.Pressure.FullShift
import TauCeti.Dynamics.SymbolicDynamics.Shift

/-!
# Gibbs measures on the one-sided full shift

Let `α` be a finite nonempty discrete alphabet, and give `ℕ → α` the metric `dist x y = (1/2)^n`,
where `n` is the first coordinate at which `x` and `y` differ (Mathlib's `PiNat.metricSpace`). For
`(1/2)^(m+1) < ε ≤ (1/2)^m` and `n ≥ 1` the Bowen ball `B_n(x, ε)` of the shift is the cylinder
fixing the coordinates `0, …, n + m - 1`.

* `TauCeti.Examples.isGibbsMeasure_infinitePi`: the Bernoulli measure whose letter `a` has mass
  `p_a = exp (f a) / ∑ b, exp (f b)` is a Gibbs measure for the potential `x ↦ f (x 0)`. The ratio
  in the definition is the product of `p_(x k)` over the `m` coordinates `n ≤ k < n + m`, so it lies
  between `(min p)^m` and `1`.
* `TauCeti.Examples.isGibbsMeasure_infinitePi_uniform`: the uniform Bernoulli measure is a Gibbs
  measure for the potential `0`.
* `TauCeti.Examples.not_isGibbsMeasure_dirac`: if the alphabet has two letters, a Dirac mass is not
  a Gibbs measure for any potential.
-/

public section

open Dynamics Function MeasureTheory Set SymbolicDynamics.FullShift

namespace TauCeti.Examples

variable {α : Type*}

/-- For the metric `dist x y = (1/2)^n`, the points at distance less than `ε` from `x` are those
that agree with `x` on the first `m + 1` coordinates, if `(1/2)^(m+1) < ε ≤ (1/2)^m`. -/
private theorem dist_lt_iff {ε : ℝ} {m : ℕ} (h₁ : (1 / 2 : ℝ) ^ (m + 1) < ε)
    (h₂ : ε ≤ (1 / 2 : ℝ) ^ m) {x y : ℕ → α} :
    PiNat.dist.dist y x < ε ↔ ∀ i < m + 1, y i = x i := by
  rw [← PiNat.mem_cylinder_iff (E := fun _ ↦ α)]
  refine ⟨fun h ↦ ?_, fun h ↦ (PiNat.mem_cylinder_iff_dist_le.1 h).trans_lt h₁⟩
  rcases eq_or_ne y x with rfl | hne
  · exact PiNat.self_mem_cylinder _ _
  · rw [PiNat.mem_cylinder_iff_le_firstDiff hne]
    rw [PiNat.dist_eq_of_ne hne] at h
    exact (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 (h.trans_le h₂)

variable [TopologicalSpace α] [DiscreteTopology α]

/-- The Bowen balls of the shift are cylinders. -/
private theorem ball_dynEntourage_shift {ε : ℝ} {m : ℕ} (h₁ : (1 / 2 : ℝ) ^ (m + 1) < ε)
    (h₂ : ε ≤ (1 / 2 : ℝ) ^ m) {n : ℕ} (hn : 1 ≤ n) (x : ℕ → α) :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    (dynEntourage (shift (1 : ℕ)) {p : (ℕ → α) × (ℕ → α) | dist p.1 p.2 < ε} n).ball x =
      (Finset.range (n + m) : Set ℕ).pi fun i ↦ {x i} := by
  let := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
  ext y
  simp only [SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq, Set.mem_pi, Finset.coe_range,
    mem_Iio, mem_singleton_iff]
  have key (k : ℕ) := dist_lt_iff h₁ h₂ (x := (shift (1 : ℕ))^[k] x) (y := (shift (1 : ℕ))^[k] y)
  constructor
  · intro h i hi
    have := (key (min i (n - 1))).1 (h _ (by omega)) (i - min i (n - 1)) (by omega)
    simp only [shift_iterate, shift_apply, smul_eq_mul, mul_one] at this
    rwa [show min i (n - 1) + (i - min i (n - 1)) = i by omega] at this
  · intro h k hk
    refine (key k).2 fun i hi ↦ ?_
    simp only [shift_iterate, shift_apply, smul_eq_mul, mul_one]
    exact h _ (by omega)

/-- On the full shift over a finite alphabet, the pressure of `x ↦ f (x 0)` for the metric
`dist x y = (1/2)^n` is `log (∑ a, exp (f a))`. -/
private theorem topologicalPressure_shift_piNat [Fintype α] [Nonempty α] (f : α → ℝ) :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    topologicalPressure (shift (1 : ℕ)) (fun x : ℕ → α ↦ f (x 0)) =
      Real.log (∑ a, Real.exp (f a)) := by
  obtain rfl := DiscreteTopology.eq_bot (X := α)
  let : UniformSpace α := ⊥
  have : DiscreteUniformity α := ⟨rfl⟩
  have h : (PiNat.metricSpace (E := fun _ : ℕ ↦ α)).toUniformSpace = Pi.uniformSpace _ :=
    unique_uniformity_of_compact rfl rfl
  rw [h]
  exact topologicalPressure_shift_nat_comp_eval_zero f

variable [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Check: Bernoulli measures are Gibbs measures.** On the one-sided full shift over a finite
alphabet, with the metric `dist x y = (1/2)^n`, `n` the first coordinate at which `x` and `y`
differ, the Bernoulli measure whose letter `a` has mass `exp (f a) / ∑ b, exp (f b)` is a Gibbs
measure for the potential `x ↦ f (x 0)`. -/
theorem isGibbsMeasure_infinitePi (f : α → ℝ) (p : Measure α) [IsProbabilityMeasure p]
    (hp : ∀ a, p.real {a} = Real.exp (f a) / ∑ b, Real.exp (f b)) :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    IsGibbsMeasure (shift (1 : ℕ)) (fun x : ℕ → α ↦ f (x 0))
      (Measure.infinitePi fun _ : ℕ ↦ p) := by
  let := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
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
    rw [ball_dynEntourage_shift h₁ h₂ hn, measureReal_def,
      Measure.infinitePi_pi _ fun i _ ↦ measurableSet_singleton _, ENNReal.toReal_prod]
    rfl
  have hexp : Real.exp (-(n * (topologicalPressure (shift (1 : ℕ))
      (fun x : ℕ → α ↦ f (x 0))).toReal) + birkhoffSum (shift (1 : ℕ)) (fun x ↦ f (x 0)) n x) =
        ∏ i ∈ Finset.range n, p.real {x i} := by
    rw [topologicalPressure_shift_piNat, EReal.toReal_coe, Real.exp_add, Real.exp_neg,
      Real.exp_natCast_mul, Real.exp_log hZ, birkhoffSum, Real.exp_sum]
    simp only [hp, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, shift_iterate,
      shift_apply, smul_eq_mul, mul_one, add_zero]
    rw [inv_mul_eq_div]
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
theorem isGibbsMeasure_infinitePi_uniform (p : Measure α) [IsProbabilityMeasure p]
    (hp : ∀ a, p.real {a} = (Fintype.card α : ℝ)⁻¹) :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    IsGibbsMeasure (shift (1 : ℕ)) (0 : (ℕ → α) → ℝ) (Measure.infinitePi fun _ : ℕ ↦ p) :=
  isGibbsMeasure_infinitePi (fun _ ↦ 0) p fun a ↦ by simp [hp]

omit [Fintype α] [Nonempty α] in
/-- **Check: a Dirac mass is not a Gibbs measure** on the one-sided full shift over an alphabet with
at least two letters, for any potential: it gives mass `0` to the Bowen balls of other points. -/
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

end TauCeti.Examples
