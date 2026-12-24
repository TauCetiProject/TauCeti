/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Coupled exploration walks

Let `x₀, x₁, …` be natural numbers. The *exploration walk* `1 + x₀ + ⋯ + x_{s-1} - s` starts at
`1` and moves by `xᵢ - 1 ≥ -1` at each step; read as the numbers of children of the individuals of
a family tree in the order in which they are explored, it counts the individuals found but not yet
explored. It stays positive before time `k`,

  `s < 1 + x₀ + ⋯ + x_{s-1}` for every `s < k`,

exactly when the family has at least `k` members, and this event depends only on
`x₀, …, x_{k-2}`.

This file compares the event for two sequences of offspring numbers that are coupled pair by pair.
Let the pairs `(Xᵢ, Yᵢ)` be independent and let `Xᵢ ≠ Yᵢ` have probability at most `ε`. If the two
events differ, the first index `i` with `Xᵢ ≠ Yᵢ` satisfies `i + 1 < k`, and the walk of the `Yᵢ`
stays positive before time `i + 1`; this event depends only on the pairs before `i`, so it is
independent of `{Xᵢ ≠ Yᵢ}`. Hence the two events differ with probability at most
`ε ∑_{s=1}^{k-1} P(the walk of the Yᵢ stays positive before time s)`.

For the offspring laws `Bin(n, p)` and `Po(n p)`, Le Cam's inequality gives a coupling that
disagrees with probability at most `n p²`. By the walk form of the total progeny of a Galton–Watson
process, the probability that the walk with independent offspring numbers of law `ν` stays positive
before time `k` is the probability that the total progeny with offspring law `ν` is at least `k`;
so the bound below for `Bin(n, p)` and `Po(n p)` is the comparison of the binomial and the Poisson
total progeny.

## Main results

* `TauCeti.Probability.measure_symmDiff_forall_lt_one_add_sum_le`: for pairwise coupled offspring
  numbers with independent pairs, the two walk events differ with probability at most
  `ε ∑_{s=1}^{k-1} P(the walk of the Yᵢ stays positive before time s)`.
* `TauCeti.Probability.abs_measureReal_forall_lt_one_add_sum_sub_le`: the same bound for the
  difference of the two probabilities.
* `TauCeti.Probability.abs_infinitePi_real_forall_lt_one_add_sum_sub_le`: the comparison for
  i.i.d. offspring numbers of laws `ν` and `ν'`, with the disagreement probability of a coupling
  of `ν` and `ν'` as `ε`.
* `TauCeti.Probability.abs_infinitePi_binomial_real_sub_poissonMeasure_real_le`: the comparison of
  the walks with offspring laws `Bin(n, p)` and `Po(n p)`, with `ε = n p²`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorem 2.10 and the proof of Theorem 3.20.
* L. Le Cam, *An approximation theorem for the Poisson binomial distribution*, Pacific Journal of
  Mathematics 10 (1960), 1181–1197.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal symmDiff unitInterval

namespace TauCeti.Probability

/-- Whether the exploration walk stays positive before time `k` depends only on `x₀, …, x_{k-2}`. -/
private theorem forall_lt_one_add_sum_congr {x y : ℕ → ℕ} {k : ℕ}
    (h : ∀ i, i + 1 < k → x i = y i) :
    (∀ s < k, s < 1 + ∑ i ∈ range s, x i) ↔ ∀ s < k, s < 1 + ∑ i ∈ range s, y i := by
  refine forall₂_congr fun s hs ↦ ?_
  rw [sum_congr rfl fun i hi ↦ h i (by rw [mem_range] at hi; omega)]

/-- If the walks of `x` and of `y` do not both stay positive before time `k` or both fail to, then
at the first index `i` where `x` and `y` differ, `i + 1 < k` and the walk of `y` stays positive
before time `i + 1`. -/
private theorem exists_ne_of_not_iff {x y : ℕ → ℕ} {k : ℕ}
    (h : ¬((∀ s < k, s < 1 + ∑ i ∈ range s, x i) ↔ ∀ s < k, s < 1 + ∑ i ∈ range s, y i)) :
    ∃ i, i + 1 < k ∧ (∀ s < i + 1, s < 1 + ∑ j ∈ range s, y j) ∧ x i ≠ y i := by
  classical
  have hex : ∃ i, i + 1 < k ∧ x i ≠ y i := by
    by_contra! hc
    exact h (forall_lt_one_add_sum_congr hc)
  obtain ⟨hik, hne⟩ := Nat.find_spec hex
  have hbelow : ∀ j, j + 1 < Nat.find hex + 1 → x j = y j := fun j hj ↦ by
    by_contra hc
    exact Nat.find_min hex (by omega) ⟨by omega, hc⟩
  refine ⟨Nat.find hex, hik, ?_, hne⟩
  by_cases hy : ∀ s < k, s < 1 + ∑ i ∈ range s, y i
  · exact fun s hs ↦ hy s (by omega)
  · have hx : ∀ s < k, s < 1 + ∑ i ∈ range s, x i := by tauto
    exact (forall_lt_one_add_sum_congr hbelow).1 fun s hs ↦ hx s (by omega)

/-- The event that the exploration walk of a sequence stays positive before time `k` is
measurable. -/
private theorem measurableSet_forall_lt_one_add_sum (k : ℕ) :
    MeasurableSet {x : ℕ → ℕ | ∀ s < k, s < 1 + ∑ i ∈ range s, x i} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun s ↦ .iInter fun _ ↦ measurableSet_lt measurable_const (by fun_prop)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℕ}

/-- **Coupled exploration walks.** Let the pairs `(Xᵢ, Yᵢ)` of natural numbers be independent, and
let `Xᵢ ≠ Yᵢ` have probability at most `ε` for every `i`. Then the events that the exploration
walks `1 + X₀ + ⋯ + X_{s-1} - s` and `1 + Y₀ + ⋯ + Y_{s-1} - s` stay positive before time `k`
differ with probability at most `ε` times the sum over `1 ≤ s < k` of the probability that the walk
of the `Yᵢ` stays positive before time `s`. -/
theorem measure_symmDiff_forall_lt_one_add_sum_le
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) (hX : ∀ i, AEMeasurable (X i) P)
    (hY : ∀ i, AEMeasurable (Y i) P) {ε : ℝ≥0∞} (hε : ∀ i, P {ω | X i ω ≠ Y i ω} ≤ ε) (k : ℕ) :
    P ({ω | ∀ s < k, s < 1 + ∑ i ∈ range s, X i ω} ∆
        {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, Y i ω}) ≤
      ε * ∑ s ∈ Ico 1 k, P {ω | ∀ r < s, r < 1 + ∑ i ∈ range r, Y i ω} := by
  classical
  -- The two events differ only where some pair `i` with `i + 1 < k` disagrees while the walk of
  -- the `Yᵢ` stays positive before time `i + 1`.
  have hsub : {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, X i ω} ∆
      {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, Y i ω} ⊆
        ⋃ i ∈ range (k - 1), {ω | ∀ s < i + 1, s < 1 + ∑ j ∈ range s, Y j ω} ∩
          {ω | X i ω ≠ Y i ω} := by
    intro ω hω
    obtain ⟨i, hik, hpos, hne⟩ := exists_ne_of_not_iff (x := (X · ω)) (y := (Y · ω)) (k := k)
      (by rw [Set.mem_symmDiff] at hω; simp only [Set.mem_ofPred_eq] at hω; tauto)
    exact Set.mem_biUnion (mem_range.2 (by omega)) ⟨hpos, hne⟩
  -- The walk of the `Yᵢ` before time `i + 1` uses only the pairs before `i`, so it is
  -- independent of the pair `i`.
  have hterm (i : ℕ) : P ({ω | ∀ s < i + 1, s < 1 + ∑ j ∈ range s, Y j ω} ∩
      {ω | X i ω ≠ Y i ω}) ≤ P {ω | ∀ s < i + 1, s < 1 + ∑ j ∈ range s, Y j ω} * ε := by
    have hindep := hind.indepFun_finset₀ (range i) {i} (by simp)
      (fun j ↦ (hX j).prodMk (hY j))
    let B : Set (range i → ℕ × ℕ) := {v | ∀ s < i + 1, s < 1 +
      ∑ j ∈ range s, if h : j ∈ range i then (v ⟨j, h⟩).2 else 0}
    let C : Set (({i} : Finset ℕ) → ℕ × ℕ) :=
      {v | (v ⟨i, mem_singleton_self i⟩).1 ≠ (v ⟨i, mem_singleton_self i⟩).2}
    have hB : {ω | ∀ s < i + 1, s < 1 + ∑ j ∈ range s, Y j ω} =
        (fun ω (j : range i) ↦ (X j ω, Y j ω)) ⁻¹' B := by
      ext ω
      refine forall₂_congr fun s hs ↦
        Iff.of_eq (congrArg (s < 1 + ·) (sum_congr rfl fun j hj ↦ ?_))
      rw [mem_range] at hj
      simp [show j < i by omega]
    have hC : {ω | X i ω ≠ Y i ω} = (fun ω (j : ({i} : Finset ℕ)) ↦ (X j ω, Y j ω)) ⁻¹' C := by
      rw [Set.preimage_ofPred_eq]
    rw [hB, hC, hindep.measure_inter_preimage_eq_mul _ _ (Set.to_countable B).measurableSet
      (Set.to_countable C).measurableSet, ← hC]
    exact mul_le_mul_right (hε i) _
  calc _ ≤ P (⋃ i ∈ range (k - 1), {ω | ∀ s < i + 1, s < 1 + ∑ j ∈ range s, Y j ω} ∩
          {ω | X i ω ≠ Y i ω}) := measure_mono hsub
    _ ≤ ∑ i ∈ range (k - 1), P ({ω | ∀ s < i + 1, s < 1 + ∑ j ∈ range s, Y j ω} ∩
          {ω | X i ω ≠ Y i ω}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range (k - 1), P {ω | ∀ s < i + 1, s < 1 + ∑ j ∈ range s, Y j ω} * ε :=
        sum_le_sum fun i _ ↦ hterm i
    _ = ε * ∑ s ∈ Ico 1 k, P {ω | ∀ r < s, r < 1 + ∑ i ∈ range r, Y i ω} := by
        rw [sum_Ico_eq_sum_range, ← sum_mul, mul_comm]
        simp_rw [add_comm 1]

/-- **Coupled exploration walks**, for the difference of the two probabilities. Let the pairs
`(Xᵢ, Yᵢ)` of natural numbers be independent under a finite measure, and let `Xᵢ ≠ Yᵢ` have
probability at most `ε` for every `i`. Then the probabilities that the exploration walks of the
`Xᵢ` and of the `Yᵢ` stay positive before time `k` differ by at most `ε` times the sum over
`1 ≤ s < k` of the probability that the walk of the `Yᵢ` stays positive before time `s`. -/
theorem abs_measureReal_forall_lt_one_add_sum_sub_le [IsFiniteMeasure P]
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) (hX : ∀ i, AEMeasurable (X i) P)
    (hY : ∀ i, AEMeasurable (Y i) P) {ε : ℝ} (hε : ∀ i, P.real {ω | X i ω ≠ Y i ω} ≤ ε) (k : ℕ) :
    |P.real {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, X i ω} -
        P.real {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, Y i ω}| ≤
      ε * ∑ s ∈ Ico 1 k, P.real {ω | ∀ r < s, r < 1 + ∑ i ∈ range r, Y i ω} := by
  have hε0 : 0 ≤ ε := measureReal_nonneg.trans (hε 0)
  have hnull {Z : ℕ → Ω → ℕ} (hZ : ∀ i, AEMeasurable (Z i) P) :
      NullMeasurableSet {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, Z i ω} P :=
    (AEMeasurable.of_eval hZ).nullMeasurableSet_preimage
      (measurableSet_forall_lt_one_add_sum k)
  refine (abs_measureReal_sub_le_measureReal_symmDiff (hnull hX) (hnull hY)).trans ?_
  have h := measure_symmDiff_forall_lt_one_add_sum_le hind hX hY (ε := ENNReal.ofReal ε)
    (fun i ↦ (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε0).2 (hε i)) k
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ _)) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε0,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  simp only [measureReal_def]

/-- **Coupled exploration walks with i.i.d. offspring numbers.** Let `γ` be a coupling of two
probability measures `ν` and `ν'` on `ℕ`. Under the infinite products of copies of `ν` and of `ν'`,
the probabilities that the exploration walk `1 + x₀ + ⋯ + x_{s-1} - s` of the coordinates stays
positive before time `k` differ by at most the disagreement probability `γ {z | z.1 ≠ z.2}` times
the sum over `1 ≤ s < k` of the probability under the product of copies of `ν'` that the walk
stays positive before time `s`. -/
theorem abs_infinitePi_real_forall_lt_one_add_sum_sub_le {ν ν' : Measure ℕ}
    [IsProbabilityMeasure ν] {γ : Measure (ℕ × ℕ)} (hγ : IsCoupling γ ν ν') (k : ℕ) :
    |(Measure.infinitePi fun _ : ℕ ↦ ν).real {x | ∀ s < k, s < 1 + ∑ i ∈ range s, x i} -
        (Measure.infinitePi fun _ : ℕ ↦ ν').real {x | ∀ s < k, s < 1 + ∑ i ∈ range s, x i}| ≤
      γ.real {z | z.1 ≠ z.2} * ∑ s ∈ Ico 1 k,
        (Measure.infinitePi fun _ : ℕ ↦ ν').real {x | ∀ r < s, r < 1 + ∑ i ∈ range r, x i} := by
  have := hγ.isProbabilityMeasure
  have := hγ.isProbabilityMeasure_right
  set Q := Measure.infinitePi fun _ : ℕ ↦ γ
  -- The coordinates of `Q` are independent pairs, and each pair has law `γ`.
  have hind : iIndepFun (fun i (w : ℕ → ℕ × ℕ) ↦ ((w i).1, (w i).2)) Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ γ) (X := fun (_ : ℕ) (z : ℕ × ℕ) ↦ (z.1, z.2))
      fun _ ↦ by fun_prop
  have hne (i : ℕ) : Q.real {w | (w i).1 ≠ (w i).2} = γ.real {z | z.1 ≠ z.2} :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ γ) i).measureReal_preimage
      (s := {z : ℕ × ℕ | z.1 ≠ z.2})
      (measurableSet_eq_fun measurable_fst measurable_snd).compl.nullMeasurableSet
  -- The first and the second coordinates of the pairs have the product laws of `ν` and of `ν'`.
  have hmarg {f : ℕ × ℕ → ℕ} (hf : Measurable f) {ρ : Measure ℕ} (hρ : γ.map f = ρ) (s : ℕ) :
      Q.real {w | ∀ r < s, r < 1 + ∑ i ∈ range r, f (w i)} =
        (Measure.infinitePi fun _ : ℕ ↦ ρ).real {x | ∀ r < s, r < 1 + ∑ i ∈ range r, x i} := by
    rw [← hρ, ← Measure.infinitePi_map_pi _ fun _ ↦ hf,
      map_measureReal_apply (by fun_prop) (measurableSet_forall_lt_one_add_sum s),
      Set.preimage_ofPred_eq]
  have h := abs_measureReal_forall_lt_one_add_sum_sub_le hind
    (fun i ↦ (measurable_fst.comp (measurable_pi_apply i)).aemeasurable)
    (fun i ↦ (measurable_snd.comp (measurable_pi_apply i)).aemeasurable) (fun i ↦ (hne i).le) k
  rwa [hmarg measurable_fst hγ.fst_eq, hmarg measurable_snd hγ.snd_eq,
    sum_congr rfl fun s _ ↦ hmarg measurable_snd hγ.snd_eq s] at h

/-- **Binomial and Poisson exploration walks.** Under the infinite products of copies of
`Bin(n, p)` and of `Po(n p)`, the probabilities that the exploration walk
`1 + x₀ + ⋯ + x_{s-1} - s` of the coordinates stays positive before time `k` differ by at most
`n p²` times the sum over `1 ≤ s < k` of the probability for `Po(n p)` that the walk stays positive
before time `s`. -/
theorem abs_infinitePi_binomial_real_sub_poissonMeasure_real_le (n : ℕ) (p : I) (k : ℕ) :
    |(Measure.infinitePi fun _ : ℕ ↦ binomial n p).real
          {x | ∀ s < k, s < 1 + ∑ i ∈ range s, x i} -
        (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure (n * unitInterval.toNNReal p)).real
          {x | ∀ s < k, s < 1 + ∑ i ∈ range s, x i}| ≤
      n * (p : ℝ) ^ 2 * ∑ s ∈ Ico 1 k,
        (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure (n * unitInterval.toNNReal p)).real
          {x | ∀ r < s, r < 1 + ∑ i ∈ range r, x i} := by
  -- Le Cam's inequality bounds the total variation distance by `2 n p²`.
  have hlecam := tvDist_poissonBinomialMeasure_le_two_mul_sum_sq fun _ : Fin n ↦ p
  simp only [poissonBinomialMeasure_const, Fintype.card_fin, sum_const, card_univ,
    nsmul_eq_mul] at hlecam
  -- A maximal coupling disagrees with probability half the total variation distance.
  obtain ⟨γ, hγ, hγne⟩ := (isLeast_measureReal_ne_of_isCoupling
    (μ := binomial n p) (ν := poissonMeasure (n * unitInterval.toNNReal p))
    (by simp [measure_univ])).1
  refine (abs_infinitePi_real_forall_lt_one_add_sum_sub_le hγ k).trans ?_
  gcongr
  simp only at hγne
  rw [hγne]
  linarith

end TauCeti.Probability
