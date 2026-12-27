/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Approximation.Poisson.LocalDependence
import TauCeti.Data.Fin.PrefixCount
import TauCeti.MeasureTheory.Constructions.Pi.Real
import TauCeti.Probability.Approximation.Poisson.Zero
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Map

/-!
# Poisson approximation of the number of head runs

In `n` coin tosses `y : Fin n → Bool`, with `true` for heads, a run of at least `k` heads is
counted once, at its start: a position `i` with `i + k ≤ n` such that the tosses `i, …, i + k - 1`
are heads and, if `i > 0`, the toss `i - 1` is a tail. This file proves that for independent
tosses with head probability `p` the number `W` of such runs is close to the Poisson law with
mean `λ = p^k ((n - k)(1 - p) + 1)`, the mean of `W`, and deduces that the probability of no run
of `k` heads is close to `e^(-λ)`.

## Main definitions

* `TauCeti.Probability.IsHeadRunStart k y i`: a run of at least `k` heads starts at `i`.
* `TauCeti.Probability.headRunCount k y`: the number of runs of at least `k` heads.

## Main statements

* `TauCeti.Probability.headRunCount_eq_zero_iff`: there is no run exactly when no `k`
  consecutive tosses are heads.
* `TauCeti.Probability.headRunCount_const_true`, `TauCeti.Probability.headRunCount_self`: the
  count is `1` when all of `n ≥ 1` tosses are heads and `k ≤ n`, and for `k = n ≥ 1` it is the
  indicator that all tosses are heads.
* `TauCeti.Probability.tvDist_headRunCount_le`: the law of `W` is within
  `2 (1 - e^(-λ)) (λ (2k + 1) / (n - k + 1) + p^k)` of `Po(λ)` in `MeasureTheory.tvDist`.
* `TauCeti.Probability.abs_measureReal_headRunCount_eq_zero_sub_exp_le`: the probability that no
  `k` consecutive tosses are heads is within half that bound of `e^(-λ)`.

## Implementation notes

The indicator of a run starting at `i` reads only the tosses `i - 1, …, i + k - 1`, so it is
independent of the indicators of runs starting at distance more than `k`, and
`TauCeti.Probability.tvDist_le_of_dependencyNeighbourhoods` applies with the neighbourhoods
`{j | |i - j| ≤ k}`. Two runs cannot start at distance at most `k` from each other, since the
second needs a tail inside the first; so the term `b₂` vanishes. In the term `b₁`, each
neighbourhood has at most `2k + 1` positions, each of probability at most `(1 - p) p^k` except
the position `0` of probability `p^k`; this gives `b₁ ≤ λ (p^k + (2k + 1)(1 - p) p^k)`, and
`(n - k + 1)(1 - p) p^k ≤ λ`.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorem 4.8.
* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Example 3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {n : ℕ}

/-- A run of at least `k` heads starts at position `i` of the tosses `y`: `i + k ≤ n`, the tosses
`i, …, i + k - 1` are heads (`true`), and the toss `i - 1`, if `i > 0`, is a tail. -/
def IsHeadRunStart (k : ℕ) (y : Fin n → Bool) (i : Fin n) : Prop :=
  (i : ℕ) + k ≤ n ∧ (∀ j : Fin n, (i : ℕ) ≤ j → (j : ℕ) < i + k → y j = true) ∧
    ∀ j : Fin n, (j : ℕ) + 1 = i → y j = false

/-- The defining formula of `IsHeadRunStart`. -/
theorem isHeadRunStart_iff {k : ℕ} {y : Fin n → Bool} {i : Fin n} :
    IsHeadRunStart k y i ↔ (i : ℕ) + k ≤ n ∧
      (∀ j : Fin n, (i : ℕ) ≤ j → (j : ℕ) < i + k → y j = true) ∧
        ∀ j : Fin n, (j : ℕ) + 1 = i → y j = false :=
  Iff.rfl

instance (k : ℕ) (y : Fin n → Bool) : DecidablePred (IsHeadRunStart k y) :=
  fun _ ↦ decidable_of_iff _ isHeadRunStart_iff.symm

/-- The number of runs of at least `k` heads in the tosses `y`, each counted once at its
start. -/
def headRunCount (k : ℕ) (y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (IsHeadRunStart k y)).card

/-- The defining formula of `headRunCount`. -/
theorem headRunCount_def (k : ℕ) (y : Fin n → Bool) :
    headRunCount k y = (Finset.univ.filter (IsHeadRunStart k y)).card :=
  (rfl)

/-- Two runs cannot start at distance at most `k` from each other: the toss before the second
start would be a tail inside the first run. -/
theorem IsHeadRunStart.not_of_lt_of_le {k : ℕ} {y : Fin n → Bool} {i j : Fin n}
    (hi : IsHeadRunStart k y i) (hij : i < j) (hjk : (j : ℕ) ≤ i + k) :
    ¬ IsHeadRunStart k y j := by
  rintro ⟨-, -, hj⟩
  have : (i : ℕ) < j := hij
  have h := hj ⟨(j : ℕ) - 1, by omega⟩ (by simp only; omega)
  rw [hi.2.1 ⟨(j : ℕ) - 1, by omega⟩ (by simp only; omega) (by simp only; omega)] at h
  exact Bool.true_eq_false.mp h

/-- There is no run of at least `k` heads exactly when no `k` consecutive tosses are heads: every
window `i, …, i + k - 1` contains a tail. -/
theorem headRunCount_eq_zero_iff {k : ℕ} {y : Fin n → Bool} :
    headRunCount k y = 0 ↔
      ∀ i : Fin n, (i : ℕ) + k ≤ n → ∃ j : Fin n, (i : ℕ) ≤ j ∧ (j : ℕ) < i + k ∧ y j = false := by
  rw [headRunCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i hik
    by_contra! hne
    -- the smallest start of a window of heads is the start of a run
    classical
    have hex : ∃ m, m < n ∧ m + k ≤ n ∧
        ∀ j : Fin n, m ≤ j → (j : ℕ) < m + k → y j = true :=
      ⟨i, i.isLt, hik, fun j h1 h2 ↦ Bool.not_eq_false _ ▸ hne j h1 h2⟩
    obtain ⟨hm, hmk, hmy⟩ := Nat.find_spec hex
    refine h (Finset.mem_univ ⟨Nat.find hex, hm⟩) ⟨hmk, hmy, fun j hj ↦ ?_⟩
    by_contra hyj
    refine Nat.find_min hex (m := j) (by simp only at hj; omega)
      ⟨j.isLt, by simp only at hj; omega, fun l h1 h2 ↦ ?_⟩
    rcases Nat.lt_or_ge (l : ℕ) (Nat.find hex) with hl | hl
    · rw [show l = j from Fin.ext (by simp only at hj; omega)]
      exact Bool.not_eq_false _ ▸ hyj
    · exact hmy l hl (by simp only at hj; omega)
  · rintro h i - ⟨hik, hy, -⟩
    obtain ⟨j, h1, h2, hj⟩ := h i hik
    rw [hy j h1 h2] at hj
    exact Bool.true_eq_false.mp hj

/-- If all of `n ≥ 1` tosses are heads, they form one run, counted once for every `k ≤ n`. -/
@[simp]
theorem headRunCount_const_true [NeZero n] {k : ℕ} (hkn : k ≤ n) :
    headRunCount k (fun _ : Fin n ↦ true) = 1 := by
  rw [headRunCount_def, Finset.card_eq_one]
  refine ⟨0, Finset.ext fun i ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    isHeadRunStart_iff, implies_true, Bool.true_eq_false, imp_false]
  constructor
  · rintro ⟨-, hi⟩
    by_contra h0
    have : (i : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext (by simpa using h))
    exact hi ⟨(i : ℕ) - 1, by omega⟩ (by simp only; omega)
  · rintro rfl
    exact ⟨by simpa using hkn, fun j ↦ by simp⟩

/-- In `n ≥ 1` tosses there is a run of at least `n` heads exactly when all tosses are heads, and
then there is only one. -/
@[simp]
theorem headRunCount_self [NeZero n] (y : Fin n → Bool) :
    headRunCount n y = if ∀ i, y i = true then 1 else 0 := by
  split_ifs with h
  · rw [funext h, headRunCount_const_true le_rfl]
  · rw [headRunCount_eq_zero_iff]
    intro i hi
    obtain ⟨j, hj⟩ := not_forall.1 h
    exact ⟨j, by omega, by omega, Bool.not_eq_true _ ▸ hj⟩

/-! ### The run-start indicators -/

/-- The family of run-start indicators of the tosses `y`. -/
private def headRunStarts (k : ℕ) (y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ decide (IsHeadRunStart k y i)

private theorem occurrences_headRunStarts (k : ℕ) (y : Fin n → Bool) :
    occurrences (headRunStarts k y) = headRunCount k y := by
  simp [occurrences_def, headRunCount_def, headRunStarts]

/-- The tosses read by the run-start indicator at `i`: those at `i - 1, …, i + k - 1`. -/
private def headRunWindow (k : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ (i : ℕ) ≤ j + 1 ∧ (j : ℕ) < i + k

/-- The run-start indicator at `i` depends only on the tosses in its window. -/
private theorem dependsOn_headRunStarts (k : ℕ) (i : Fin n) :
    DependsOn (fun y ↦ headRunStarts k y i) (headRunWindow k i : Set (Fin n)) := by
  have key : ∀ y y' : Fin n → Bool, (∀ j : Fin n, (i : ℕ) ≤ j + 1 → (j : ℕ) < i + k →
      y j = y' j) → IsHeadRunStart k y i → IsHeadRunStart k y' i := by
    rintro y y' h ⟨h1, h2, h3⟩
    exact ⟨h1, fun j hj hj' ↦ by rw [← h j (by omega) hj', h2 j hj hj'],
      fun j hj ↦ by rw [← h j (by omega) (by omega), h3 j hj]⟩
  intro y y' h
  have h' : ∀ j : Fin n, (i : ℕ) ≤ j + 1 → (j : ℕ) < i + k → y j = y' j := fun j h1 h2 ↦
    h j (by simp [headRunWindow, h1, h2])
  simp only [headRunStarts, decide_eq_decide]
  exact ⟨key y y' h', key y' y fun j h1 h2 ↦ (h' j h1 h2).symm⟩

/-- The neighbourhood of a position: the positions at distance at most `k`. -/
private def headRunNbhd (k : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ i + k ∧ (i : ℕ) ≤ j + k

private theorem card_headRunNbhd_le (k : ℕ) (i : Fin n) : (headRunNbhd k i).card ≤ 2 * k + 1 := by
  rw [headRunNbhd, Finset.filter_congr (q := fun j : Fin n ↦ (i : ℕ) - k ≤ j ∧ (j : ℕ) < i + k + 1)
    fun j _ ↦ by omega, Fin.card_filter_le_val_lt]
  omega

/-- Under independent tosses, the run-start indicator at `i` is independent of the indicators
outside the neighbourhood of `i`. -/
private theorem indepFun_headRunStarts (k : ℕ) (p : unitInterval) (i : Fin n) :
    IndepFun (fun x : Fin n → Bool ↦ x i)
      (fun (x : Fin n → Bool) (j : {j // j ∉ headRunNbhd k i}) ↦ x j)
      ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headRunStarts k)) := by
  classical
  rw [indepFun_map_iff_comp (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable]
  set T : Finset (Fin n) := (Finset.univ.filter (· ∉ headRunNbhd k i)).biUnion (headRunWindow k)
  have hST : Disjoint (headRunWindow k i : Set (Fin n)) T := by
    refine Finset.disjoint_coe.2 <| Finset.disjoint_left.2 fun l hl hlT ↦ ?_
    obtain ⟨j, hj, hlj⟩ := Finset.mem_biUnion.1 hlT
    simp only [headRunWindow, headRunNbhd, Finset.mem_filter, Finset.mem_univ, true_and]
      at hl hj hlj
    omega
  have hT : DependsOn (fun y (j : {j // j ∉ headRunNbhd k i}) ↦ headRunStarts k y j)
      (T : Set (Fin n)) := by
    intro y y' h
    funext j
    exact dependsOn_headRunStarts k j.val fun l hl ↦ h l (Finset.mem_coe.2
      (Finset.mem_biUnion.2 ⟨j.val, by simpa using j.property, hl⟩))
  -- the σ-algebra of a block of coordinates is `cylinderEvents` of that block, by definition
  have hblock (U : Set (Fin n)) :
      blockSigma (fun j (y : Fin n → Bool) ↦ y j) U = cylinderEvents U := by
    rw [blockSigma_def]; rfl
  exact indepFun_of_measurable_blockSigma
    ((iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).precomp Subtype.val_injective)
    (fun j _ ↦ measurable_pi_apply j) hST
    (hblock _ ▸ (dependsOn_headRunStarts k i).measurable_cylinderEvents (Finset.finite_toSet _))
    (hblock _ ▸ hT.measurable_cylinderEvents (Finset.finite_toSet _))

/-! ### The probabilities of run starts -/

/-- The probability of a run of at least `k` heads starting at `i`, for `i + k ≤ n`: `p^k` at
`i = 0`, and `(1 - p) p^k` otherwise. -/
private theorem measureReal_isHeadRunStart {k : ℕ} (p : unitInterval) {i : Fin n}
    (hik : (i : ℕ) + k ≤ n) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {y | IsHeadRunStart k y i} =
      (p : ℝ) ^ k * if (i : ℕ) = 0 then 1 else 1 - (p : ℝ) := by
  classical
  set A : Fin n → Prop := fun j ↦ (i : ℕ) ≤ j ∧ (j : ℕ) < i + k
  set s : Fin n → Set Bool := fun j ↦ if A j then {true} else if (j : ℕ) + 1 = i then {false}
    else Set.univ
  have hset : {y : Fin n → Bool | IsHeadRunStart k y i} = Set.univ.pi s := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, isHeadRunStart_iff]
    constructor
    · rintro ⟨-, h1, h2⟩ j
      simp only [s]
      split_ifs with hA hB
      · exact h1 j hA.1 hA.2
      · exact h2 j hB
      · exact Set.mem_univ _
    · intro h
      refine ⟨hik, fun j hj hj' ↦ ?_, fun j hj ↦ ?_⟩
      · have hy := h j
        rw [show s j = {true} by simp only [s, A, hj, hj', and_self, ↓reduceIte]] at hy
        exact hy
      · have hA : ¬ A j := by simp only [A]; omega
        have hy := h j
        rw [show s j = {false} by simp [s, hA, hj]] at hy
        exact hy
  have hprob : ∀ j, (bernoulliMeasure true false p).real (s j) =
      if A j then (p : ℝ) else if (j : ℕ) + 1 = i then 1 - (p : ℝ) else 1 := fun j ↦ by
    simp only [s]
    split_ifs <;> simp
  have hA : (Finset.univ.filter A).card = k := by
    rw [Fin.card_filter_le_val_lt]
    omega
  have hB : ((Finset.univ.filter fun j ↦ ¬ A j).filter fun j : Fin n ↦ (j : ℕ) + 1 = i).card =
      if (i : ℕ) = 0 then 0 else 1 := by
    split_ifs with hi
    · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ ↦ by omega)
    · refine Finset.card_eq_one.2 ⟨⟨(i : ℕ) - 1, by omega⟩, Finset.eq_singleton_iff_unique_mem.2
        ⟨by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          fun j hj ↦ Fin.ext ?_⟩⟩
      simp only [Finset.mem_filter] at hj
      simp only
      omega
  rw [hset, measureReal_pi_pi, Finset.prod_congr rfl fun j _ ↦ hprob j, Finset.prod_ite,
    Finset.prod_const, hA, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, hB, mul_one]
  split_ifs <;> simp

/-- No run of at least `k` heads starts at `i` when `i + k > n`: the set of such toss sequences is
empty. -/
private theorem isHeadRunStart_eq_empty {k : ℕ} {i : Fin n} (hik : n < (i : ℕ) + k) :
    {y : Fin n → Bool | IsHeadRunStart k y i} = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ h ↦ by
    have := h.1
    omega

/-- Each run-start probability is at most `(1 - p) p^k`, plus an extra `p^k` at position `0`. -/
private theorem measureReal_isHeadRunStart_le (k : ℕ) (p : unitInterval) (j : Fin n) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {y | IsHeadRunStart k y j} ≤
      (p : ℝ) ^ k * (1 - p) + if (j : ℕ) = 0 then (p : ℝ) ^ k else 0 := by
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have hq : 0 ≤ (p : ℝ) ^ k * (1 - p) := mul_nonneg (pow_nonneg hp0 k) (by linarith)
  rcases le_or_gt ((j : ℕ) + k) n with hjk | hjk
  · rw [measureReal_isHeadRunStart p hjk]
    split_ifs <;> linarith
  · rw [isHeadRunStart_eq_empty hjk, measureReal_empty]
    split_ifs <;> positivity

/-- The mean number of runs: the run-start probabilities add up to `p^k ((n - k)(1 - p) + 1)`. -/
private theorem sum_measureReal_isHeadRunStart {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : unitInterval) :
    ∑ i : Fin n, (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {y | IsHeadRunStart k y i} = (p : ℝ) ^ k * ((n - k) * (1 - p) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  set g : ℕ → ℝ := fun i ↦ if i + k ≤ m + k then
    (p : ℝ) ^ k * (if i = 0 then 1 else 1 - (p : ℝ)) else 0
  have hg : ∀ i : Fin (m + k), (Measure.pi fun _ : Fin (m + k) ↦ bernoulliMeasure true false p).real
      {y | IsHeadRunStart k y i} = g i := fun i ↦ by
    by_cases hik : (i : ℕ) + k ≤ m + k
    · rw [measureReal_isHeadRunStart p hik]
      simp only [g, hik, ↓reduceIte]
    · rw [isHeadRunStart_eq_empty (by omega), measureReal_empty]
      simp only [g, hik, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ ↦ hg i, Fin.sum_univ_eq_sum_range g,
    show Finset.range (m + k) = Finset.range (m + 1 + (k - 1)) by congr 1; omega,
    Finset.sum_range_add, Finset.sum_range_succ']
  have h0 : ∑ x ∈ Finset.range (k - 1), g (m + 1 + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      simp only [g, show ¬ (m + 1 + x + k ≤ m + k) by omega, ↓reduceIte]
  have h1 : ∑ x ∈ Finset.range m, g (x + 1) = m * ((p : ℝ) ^ k * (1 - p)) := by
    rw [Finset.sum_congr rfl fun x hx ↦ show g (x + 1) = (p : ℝ) ^ k * (1 - p) by
      simp only [Finset.mem_range] at hx
      simp only [g, show x + 1 + k ≤ m + k by omega, Nat.add_one_ne_zero, ↓reduceIte],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h0, h1, add_zero, show g 0 = (p : ℝ) ^ k by simp [g]]
  push_cast
  ring

/-- The term `b₁` of the local dependence theorem for head runs, with `λ` the mean number of
runs: `b₁ ≤ λ (p^k + (2k + 1) λ / (n - k + 1))`. -/
private theorem sum_sum_headRunNbhd_le {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (p : unitInterval) :
    ∑ i, ∑ j ∈ headRunNbhd k i,
        (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
          {y | IsHeadRunStart k y i} *
        (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
          {y | IsHeadRunStart k y j} ≤
      (p : ℝ) ^ k * ((n - k) * (1 - p) + 1) *
        ((p : ℝ) ^ k + (2 * k + 1) * ((p : ℝ) ^ k * ((n - k) * (1 - p) + 1) / (n - k + 1))) := by
  set P := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p
  set q : ℝ := (p : ℝ) ^ k * (1 - p)
  set lam : ℝ := (p : ℝ) ^ k * ((n - k) * (1 - p) + 1)
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  -- each neighbourhood carries probability at most `p^k + (2k + 1) q`
  have hN : ∀ i, ∑ j ∈ headRunNbhd k i, P.real {y | IsHeadRunStart k y j} ≤
      (p : ℝ) ^ k + (2 * k + 1) * q := fun i ↦ by
    refine (Finset.sum_le_sum fun j _ ↦ measureReal_isHeadRunStart_le k p j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : ((headRunNbhd k i).filter fun j : Fin n ↦ (j : ℕ) = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb ↦ Fin.ext (by
        simp only [Finset.mem_filter] at ha hb
        omega)
    have hc' : ((headRunNbhd k i).card : ℝ) ≤ 2 * k + 1 := by
      exact_mod_cast card_headRunNbhd_le k i
    have hq : 0 ≤ q := mul_nonneg (pow_nonneg hp0 k) (by linarith)
    have hpk := pow_nonneg hp0 k
    nlinarith [show (((headRunNbhd k i).filter fun j : Fin n ↦ (j : ℕ) = 0).card : ℝ) ≤ 1 by
      exact_mod_cast hc]
  -- `(n - k + 1) q ≤ λ`, since `q ≤ p^k`
  have hq : (2 * k + 1) * q ≤ (2 * k + 1) * (lam / (n - k + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by linarith)]
    have : q ≤ (p : ℝ) ^ k := mul_le_of_le_one_right (pow_nonneg hp0 k) (by linarith)
    simp only [lam, q] at this ⊢
    nlinarith
  calc ∑ i, ∑ j ∈ headRunNbhd k i, P.real {y | IsHeadRunStart k y i} *
        P.real {y | IsHeadRunStart k y j}
      = ∑ i, P.real {y | IsHeadRunStart k y i} *
          ∑ j ∈ headRunNbhd k i, P.real {y | IsHeadRunStart k y j} := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ i, P.real {y | IsHeadRunStart k y i} * ((p : ℝ) ^ k + (2 * k + 1) * q) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hN i) measureReal_nonneg
    _ = lam * ((p : ℝ) ^ k + (2 * k + 1) * q) := by
        rw [← Finset.sum_mul, sum_measureReal_isHeadRunStart hk hkn]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### The Poisson approximation -/

/-- **Poisson approximation of head runs.** Let `y` be `n` independent tosses with head
probability `p`, let `1 ≤ k ≤ n`, and let `λ = p^k ((n - k)(1 - p) + 1)`, the mean number of runs
of at least `k` heads. Then the law of the number of such runs is within
`2 (1 - e^(-λ)) (λ (2k + 1) / (n - k + 1) + p^k)` of the Poisson law with mean `λ`, in
`MeasureTheory.tvDist`, which on laws on `ℕ` is `∑ₘ |μ{m} - ν{m}|`. -/
theorem tvDist_headRunCount_le {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (p : unitInterval)
    {lam : ℝ≥0} (hlam : (lam : ℝ) = p ^ k * ((n - k) * (1 - p) + 1)) :
    tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headRunCount k))
        (poissonMeasure lam) ≤
      2 * (1 - Real.exp (-lam)) * (lam * (2 * k + 1) / (n - k + 1) + p ^ k) := by
  classical
  set P := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p
  set ξ := P.map (headRunStarts k)
  have hpi : ∀ i, ξ.real {x | x i = true} = P.real {y | IsHeadRunStart k y i} := fun i ↦ by
    rw [map_measureReal_apply (measurable_of_finite _) (.of_discrete)]
    simp [headRunStarts]
  have hlaw : P.map (headRunCount k) = ξ.map occurrences := by
    rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
    exact congrArg P.map (funext fun y ↦ (occurrences_headRunStarts k y).symm)
  have hint : intensity ξ = lam := NNReal.eq (by
    rw [coe_intensity, Finset.sum_congr rfl fun i _ ↦ hpi i,
      sum_measureReal_isHeadRunStart hk hkn, hlam])
  -- two runs never start in a common neighbourhood, so `b₂ = 0`
  have hb₂ : ∀ i, ∀ j ∈ (headRunNbhd k i).erase i, ξ.real {x | x i = true ∧ x j = true} = 0 := by
    intro i j hj
    simp only [Finset.mem_erase, headRunNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [map_measureReal_apply (measurable_of_finite _) (.of_discrete)]
    convert measureReal_empty (μ := P)
    refine Set.eq_empty_iff_forall_notMem.2 fun y ⟨hi, hj'⟩ ↦ ?_
    simp only [headRunStarts, decide_eq_true_eq] at hi hj'
    rcases lt_or_gt_of_ne hj.1 with h | h
    · exact hj'.not_of_lt_of_le h (by omega) hi
    · exact hi.not_of_lt_of_le h (by omega) hj'
  have key := tvDist_le_of_dependencyNeighbourhoods ξ (headRunNbhd k)
    (fun i ↦ by simp [headRunNbhd]) (indepFun_headRunStarts k p)
  rw [← hlaw, hint, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero (hb₂ i), add_zero] at key
  simp_rw [hpi] at key
  refine key.trans ?_
  have hb₁ := sum_sum_headRunNbhd_le hk hkn p
  rw [← hlam] at hb₁
  have he : 0 ≤ 1 - Real.exp (-(lam : ℝ)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 lam.coe_nonneg))
  rcases eq_or_ne (lam : ℝ) 0 with h0 | h0
  · rw [h0, div_zero, mul_zero, zero_mul]
    simp
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc (1 - Real.exp (-(lam : ℝ))) / lam * _ ≤ (1 - Real.exp (-(lam : ℝ))) / lam *
        (lam * ((p : ℝ) ^ k + (2 * k + 1) * (lam / (n - k + 1)))) :=
        mul_le_mul_of_nonneg_left hb₁ (div_nonneg he lam.coe_nonneg)
    _ = _ := by field_simp; ring

/-- **The probability of no run of `k` heads.** Under the hypotheses of
`TauCeti.Probability.tvDist_headRunCount_le`, the probability that no `k` consecutive tosses are
heads, the event `headRunCount k y = 0` (`TauCeti.Probability.headRunCount_eq_zero_iff`), is
within `(1 - e^(-λ)) (λ (2k + 1) / (n - k + 1) + p^k)` of `e^(-λ)`. -/
theorem abs_measureReal_headRunCount_eq_zero_sub_exp_le {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : unitInterval) {lam : ℝ≥0} (hlam : (lam : ℝ) = p ^ k * ((n - k) * (1 - p) + 1)) :
    |(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real {y | headRunCount k y = 0} -
        Real.exp (-lam)| ≤
      (1 - Real.exp (-lam)) * (lam * (2 * k + 1) / (n - k + 1) + p ^ k) := by
  refine (abs_measureReal_eq_zero_sub_exp_le_tvDist_div_two
    (measurable_of_finite _).aemeasurable lam).trans ?_
  linarith [tvDist_headRunCount_le hk hkn p hlam]

end TauCeti.Probability
