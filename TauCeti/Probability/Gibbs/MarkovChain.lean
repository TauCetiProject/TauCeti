/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Combinatorics.WeightedDigraph.MarkovChainTree
import TauCeti.Dynamics.Ergodic.NaturalExtension.Markov
import TauCeti.MeasureTheory.Constructions.Cylinder.FullShift
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Stationary Markov chains on `ℤ`

For a finite set `E` of states and a matrix `P` on `E`, a measure `μ` on the two-sided paths
`ℤ → E` is a stationary Markov chain with transition matrix `P` if there is a stationary
probability vector `α` of `P`, that is `α ≥ 0`, `∑ x, α x = 1` and `α P = α`, such that

`μ (ω i = x 0, …, ω (i + n) = x n) = α (x 0) P (x 0, x 1) ⋯ P (x (n - 1), x n)`

for every time `i`, every length `n` and all states `x 0, …, x n`. Such a measure is a
probability measure, invariant under the shift. A stochastic matrix with strictly positive
entries has exactly one stationary Markov chain: its stationary vector is unique because the
matrix is irreducible, the chain exists as the two-sided stationary law
`TauCeti.markovChainLawTwoSided` of the Markov kernel of `P`, and a finite measure on `ℤ → E`
is determined by the masses of the events above.

## Main definitions

* `TauCeti.IsStationaryMarkovChain P μ`: `μ` is a stationary Markov chain on `ℤ` with transition
  matrix `P`.

## Main results

* `TauCeti.measure_ext_of_forall_setOf_add_eq`: over a countable alphabet, a finite measure on
  `ℤ → A` is determined by the masses of the events prescribing finitely many consecutive
  coordinates.
* `TauCeti.IsStationaryMarkovChain.isProbabilityMeasure`,
  `TauCeti.IsStationaryMarkovChain.measurePreserving_shift`: a stationary Markov chain is a
  shift-invariant probability measure.
* `TauCeti.exists_isProbabilityMeasure_forall_setOf_add_eq`: every stationary probability vector
  of a stochastic matrix is the vector of a stationary Markov chain.
* `TauCeti.existsUnique_isStationaryMarkovChain`: a stochastic matrix with strictly positive
  entries has exactly one stationary Markov chain.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd edition, de Gruyter, 2011,
  Chapter 3, (3.3), p. 45.
-/

public section

open MeasureTheory ProbabilityTheory SymbolicDynamics.FullShift TauCeti.Probability
open scoped ENNReal NNReal Matrix

namespace TauCeti

/-- **A finite measure on two-sided paths is determined by its window cylinders.** Over a
countable alphabet with measurable singletons, two measures on `ℤ → A`, the first finite, that
give the same mass to every event `ω (i + k) = x k` for `k = 0, …, n` are equal. -/
theorem measure_ext_of_forall_setOf_add_eq {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] {μ ν : Measure (ℤ → A)} [IsFiniteMeasure μ]
    (h : ∀ (i : ℤ) (n : ℕ) (x : Fin (n + 1) → A),
      μ {ω | ∀ k : Fin (n + 1), ω (i + k) = x k} = ν {ω | ∀ k : Fin (n + 1), ω (i + k) = x k}) :
    μ = ν := by
  have hm (i : ℤ) (n : ℕ) : Measurable fun (ω : ℤ → A) (k : Fin (n + 1)) ↦ ω (i + k) := by
    fun_prop
  -- The laws of every window of consecutive coordinates agree, since they agree on singletons.
  have hw (i : ℤ) (n : ℕ) : μ.map (fun ω (k : Fin (n + 1)) ↦ ω (i + k)) =
      ν.map (fun ω (k : Fin (n + 1)) ↦ ω (i + k)) := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hx : (fun (ω : ℤ → A) (k : Fin (n + 1)) ↦ ω (i + k)) ⁻¹' {x} =
        {ω | ∀ k : Fin (n + 1), ω (i + k) = x k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq]
    rw [Measure.map_apply (hm i n) (measurableSet_singleton x),
      Measure.map_apply (hm i n) (measurableSet_singleton x), hx, h]
  -- A cylinder set on a finite set `U` of coordinates is an event of a window containing `U`.
  refine measure_ext_of_cylinder fun U x ↦ ?_
  have hU : ∀ u ∈ U, u.natAbs ≤ U.sup Int.natAbs := fun u hu ↦ Finset.le_sup hu
  set N := U.sup Int.natAbs
  have hc : SymbolicDynamics.FullShift.cylinder U x =
      (fun (ω : ℤ → A) (k : Fin (2 * N + 1)) ↦ ω (-N + k)) ⁻¹'
        {y | ∀ k : Fin (2 * N + 1), -(N : ℤ) + k ∈ U → y k = x (-N + k)} := by
    ext ω
    simp only [SymbolicDynamics.FullShift.mem_cylinder, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun hω k hk ↦ hω _ hk, fun hω u hu ↦ ?_⟩
    have hu' := hU u hu
    have hk : -(N : ℤ) + ((⟨(u + N).toNat, by omega⟩ : Fin (2 * N + 1)) : ℕ) = u := by
      rw [Fin.val_mk]
      omega
    have := hω ⟨(u + N).toNat, by omega⟩
    rw [hk] at this
    exact this hu
  rw [hc, ← Measure.map_apply (hm _ _) (Set.to_countable _).measurableSet, hw,
    Measure.map_apply (hm _ _) (Set.to_countable _).measurableSet]

variable {E : Type*} [Fintype E] [MeasurableSpace E]

/-- A measure `μ` on `ℤ → E` is a **stationary Markov chain** with transition matrix `P` if there
is a stationary probability vector `α` of `P` such that every event prescribing the states
`x 0, …, x n` at the consecutive times `i, …, i + n` has probability
`α (x 0) P (x 0, x 1) ⋯ P (x (n - 1), x n)` (Georgii, (3.3)). -/
def IsStationaryMarkovChain (P : Matrix E E ℝ) (μ : Measure (ℤ → E)) : Prop :=
  ∃ α : E → ℝ, (∀ x, 0 ≤ α x) ∧ ∑ x, α x = 1 ∧ α ᵥ* P = α ∧
    ∀ (i : ℤ) (n : ℕ) (x : Fin (n + 1) → E),
      μ {ω | ∀ k : Fin (n + 1), ω (i + k) = x k} =
        ENNReal.ofReal (α (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ))

/-- The definition of a stationary Markov chain, unfolded. -/
theorem isStationaryMarkovChain_iff {P : Matrix E E ℝ} {μ : Measure (ℤ → E)} :
    IsStationaryMarkovChain P μ ↔
      ∃ α : E → ℝ, (∀ x, 0 ≤ α x) ∧ ∑ x, α x = 1 ∧ α ᵥ* P = α ∧
        ∀ (i : ℤ) (n : ℕ) (x : Fin (n + 1) → E),
          μ {ω | ∀ k : Fin (n + 1), ω (i + k) = x k} =
            ENNReal.ofReal (α (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ)) :=
  Iff.rfl

variable [MeasurableSingletonClass E] {P : Matrix E E ℝ}

/-- A stationary Markov chain is a probability measure: the events `ω 0 = x` partition the
path space, and their probabilities `α x` sum to `1`. -/
theorem IsStationaryMarkovChain.isProbabilityMeasure {μ : Measure (ℤ → E)}
    (h : IsStationaryMarkovChain P μ) : IsProbabilityMeasure μ := by
  obtain ⟨α, hα₀, hα₁, -, hμ⟩ := h
  have he : Measurable fun ω : ℤ → E ↦ ω 0 := measurable_pi_apply 0
  have hx (x : E) : (μ.map fun ω ↦ ω 0) {x} = ENNReal.ofReal (α x) := by
    have hset : (fun ω : ℤ → E ↦ ω 0) ⁻¹' {x} =
        {ω | ∀ k : Fin 1, ω (0 + k) = (fun _ ↦ x : Fin 1 → E) k} := by
      ext ω
      simp
    rw [Measure.map_apply he (measurableSet_singleton x), hset, hμ 0 0]
    simp
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := fun ω : ℤ → E ↦ ω 0), ← Measure.map_apply he .univ,
    ← Finset.coe_univ, ← sum_measure_singleton]
  simp_rw [hx]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hα₀ x, hα₁, ENNReal.ofReal_one]

/-- A stationary Markov chain is invariant under the shift. -/
theorem IsStationaryMarkovChain.measurePreserving_shift {μ : Measure (ℤ → E)}
    (h : IsStationaryMarkovChain P μ) : MeasurePreserving (shift (1 : ℤ)) μ μ := by
  have := h.isProbabilityMeasure
  obtain ⟨α, -, -, -, hμ⟩ := h
  refine ⟨measurable_shift 1, (measure_ext_of_forall_setOf_add_eq fun i n x ↦ ?_).symm⟩
  have hmeas : MeasurableSet {ω : ℤ → E | ∀ k : Fin (n + 1), ω (i + k) = x k} := by
    rw [Set.ofPred_forall]
    exact .iInter fun k ↦ (measurableSet_singleton (x k)).preimage (measurable_pi_apply (i + k))
  have hset : shift (1 : ℤ) ⁻¹' {ω : ℤ → E | ∀ k : Fin (n + 1), ω (i + k) = x k} =
      {ω | ∀ k : Fin (n + 1), ω (1 + i + k) = x k} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, SymbolicDynamics.FullShift.shift_apply,
      add_assoc]
  rw [Measure.map_apply (measurable_shift 1) hmeas, hset, hμ, hμ]

/-- **Existence of the stationary chain of a stationary vector.** For a stochastic matrix `P`
on a finite set and a stationary probability vector `α` of `P`, there is a probability measure
on `ℤ → E` under which the states `x 0, …, x n` at the consecutive times `i, …, i + n` have
probability `α (x 0) P (x 0, x 1) ⋯ P (x (n - 1), x n)`: the two-sided stationary law of the
Markov kernel of `P` with initial law `α`. -/
theorem exists_isProbabilityMeasure_forall_setOf_add_eq (hP : ∀ x y, 0 ≤ P x y)
    (hs : ∀ x, ∑ y, P x y = 1) {α : E → ℝ} (hα : ∀ x, 0 ≤ α x) (hα₁ : ∑ x, α x = 1)
    (hαP : α ᵥ* P = α) :
    ∃ μ : Measure (ℤ → E), IsProbabilityMeasure μ ∧
      ∀ (i : ℤ) (n : ℕ) (x : Fin (n + 1) → E),
        μ {ω | ∀ k : Fin (n + 1), ω (i + k) = x k} =
          ENNReal.ofReal (α (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ)) := by
  classical
  -- The Markov kernel of `P` and the initial law `α`.
  let M : Matrix.rowStochastic ℝ≥0 E := ⟨Matrix.of fun x y ↦ (P x y).toNNReal, by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun x ↦ NNReal.eq ?_⟩
    simp only [Matrix.of_apply, NNReal.coe_sum, Real.coe_toNNReal _ (hP _ _), hs, NNReal.coe_one]⟩
  let p : PMF E := PMF.ofFintype (fun x ↦ ENNReal.ofReal (α x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hα x, hα₁, ENNReal.ofReal_one])
  have hp (x : E) : p x = ENNReal.ofReal (α x) := PMF.ofFintype_apply _ x
  have hπ : (Matrix.rowStochastic.toKernel M).Invariant p.toMeasure := by
    refine (Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul M p).2 (funext fun y ↦ ?_)
    refine NNReal.eq ?_
    simp only [Matrix.vecMul, dotProduct, hp, ENNReal.ofReal, ENNReal.toNNReal_coe, NNReal.coe_sum,
      NNReal.coe_mul, Real.coe_toNNReal _ (hα _), M, Matrix.of_apply, Real.coe_toNNReal _ (hP _ _)]
    exact congrFun hαP y
  refine ⟨markovChainLawTwoSided hπ, inferInstance, fun i n x ↦ ?_⟩
  -- By stationarity the path read from time `i` on has the law of the one-sided chain.
  have hshift : MeasurePreserving (shift i) (markovChainLawTwoSided hπ)
      (markovChainLawTwoSided hπ) := by
    simpa using (measurePreserving_shift_markovChainLawTwoSided hπ).shift_zsmul i
  have hmap : (markovChainLawTwoSided hπ).map (restrictNat i) =
      markovChainLaw p.toMeasure (Matrix.rowStochastic.toKernel M) := by
    have hi : restrictNat (α := E) i = restrictNat 0 ∘ shift i := by
      funext ω k
      simp only [restrictNat_apply, Function.comp_apply,
        SymbolicDynamics.FullShift.shift_apply, zero_add]
    rw [hi, ← Measure.map_map (measurable_restrictNat 0) hshift.measurable, hshift.map_eq,
      map_restrictNat_markovChainLawTwoSided]
  have hg : Measurable fun (y : ℕ → E) (k : Fin (n + 1)) ↦ y k := by fun_prop
  have hset : {ω : ℤ → E | ∀ k : Fin (n + 1), ω (i + k) = x k} =
      restrictNat i ⁻¹' ((fun (y : ℕ → E) (k : Fin (n + 1)) ↦ y k) ⁻¹' {x}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      restrictNat_apply]
  rw [hset, ← Measure.map_apply (measurable_restrictNat i) (hg (measurableSet_singleton x)), hmap,
    ← Measure.map_apply hg (measurableSet_singleton x), markovChainLaw_map_prefix_apply_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hp,
    ENNReal.ofReal_mul (hα _), ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hP _ _]
  simp only [Matrix.rowStochastic.toKernel_apply_singleton, M, Matrix.of_apply,
    ENNReal.ofReal]

/-- **The stationary Markov chain of a positive stochastic matrix.** A stochastic matrix with
strictly positive entries on a finite nonempty set has exactly one stationary Markov chain on
`ℤ` (Georgii, p. 45). -/
theorem existsUnique_isStationaryMarkovChain [Nonempty E] (P : Matrix E E ℝ)
    (hP : ∀ x y, 0 < P x y) (hs : ∀ x, ∑ y, P x y = 1) :
    ∃! μ : Measure (ℤ → E), IsProbabilityMeasure μ ∧ IsStationaryMarkovChain P μ := by
  classical
  -- A positive stochastic matrix is irreducible, so it has exactly one stationary vector.
  have hmem : P ∈ Matrix.rowStochastic ℝ E :=
    Matrix.mem_rowStochastic_iff_sum.2 ⟨fun x y ↦ (hP x y).le, hs⟩
  have hirr : P.IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos fun x y ↦ (hP x y).le).2 fun x y ↦
      ⟨1, one_pos, by rw [pow_one]; exact hP x y⟩
  have hα := stationary_iff_eq_arborescenceSum_div hmem hirr
  obtain ⟨hα₀, hα₁, hαP⟩ := (hα _).2 fun _ ↦ rfl
  obtain ⟨μ, hμ, hμw⟩ := exists_isProbabilityMeasure_forall_setOf_add_eq
    (fun x y ↦ (hP x y).le) hs hα₀ hα₁ hαP
  refine ⟨μ, ⟨hμ, _, hα₀, hα₁, hαP, hμw⟩, ?_⟩
  rintro ν ⟨hν, β, hβ₀, hβ₁, hβP, hνw⟩
  refine measure_ext_of_forall_setOf_add_eq fun i n x ↦ ?_
  rw [hνw, hμw, (hα β).1 ⟨hβ₀, hβ₁, hβP⟩]

end TauCeti
