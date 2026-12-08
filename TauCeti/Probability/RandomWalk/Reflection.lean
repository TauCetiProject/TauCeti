/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Endpoints

/-!
# The reflection principle for the simple random walk

Let `S n = partialSum ξ n` be the position of a simple random walk and let `a` be a natural number.
Reflecting the steps taken after the walk first reaches level `a` maps the paths of length `n`
that reach `a` onto themselves and sends the endpoint `S n` to `2 * a - S n`. Since every sign
vector has the same probability, this gives

* `IsSimpleRandomWalk.measure_exists_le_partialSum_and_two_mul_sub`: for every property `p` of
  the endpoint, reaching `a` by time `n` and ending at a point with property `p` has the same
  probability as reaching `a` and ending at a point whose reflection `2 * a - S n` has `p`;
* `IsSimpleRandomWalk.measure_exists_le_partialSum_and_partialSum_eq`, the reflection principle:
  for `b ≤ a`, `P(∃ k ≤ n, a ≤ S k, and S n = b) = P(S n = 2 * a - b)`;
* `IsSimpleRandomWalk.measure_exists_le_partialSum`, the law of the maximum:
  `P(max_{k ≤ n} S k ≥ a) = P(S n ≥ a) + P(S n > a)`.

The path counting is done for an arbitrary integer step sequence whose steps are at most `1`:
such a path cannot jump over a level `a ≥ 0`, so it is at `a` exactly at its first visit to
`[a, ∞)`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Theorem 4.9.1.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-! ### Reflecting a deterministic path -/

/-- The path with steps `x` has reached the level `a` by time `i`: one of its positions
`x 0 + ⋯ + x (k - 1)` with `k ≤ i` is at least `a`. -/
private def Reaches (a : ℤ) (x : ℕ → ℤ) (i : ℕ) : Prop :=
  ∃ k ≤ i, a ≤ ∑ j ∈ range k, x j

private instance (a : ℤ) (x : ℕ → ℤ) : DecidablePred (Reaches a x) :=
  fun i ↦ inferInstanceAs (Decidable (∃ k ≤ i, a ≤ ∑ j ∈ range k, x j))

private theorem Reaches.mono {a : ℤ} {x : ℕ → ℤ} {i i' : ℕ} (h : Reaches a x i) (hi : i ≤ i') :
    Reaches a x i' := by
  obtain ⟨k, hk, hak⟩ := h
  exact ⟨k, hk.trans hi, hak⟩

private theorem reaches_succ_iff {a : ℤ} {x : ℕ → ℤ} {i : ℕ} :
    Reaches a x (i + 1) ↔ Reaches a x i ∨ a ≤ ∑ j ∈ range (i + 1), x j := by
  constructor
  · rintro ⟨k, hk, hak⟩
    rcases Nat.lt_or_ge k (i + 1) with hki | hki
    · exact Or.inl ⟨k, by omega, hak⟩
    · obtain rfl : k = i + 1 := by omega
      exact Or.inr hak
  · rintro (hr | hak)
    · exact hr.mono (Nat.le_succ i)
    · exact ⟨i + 1, le_rfl, hak⟩

/-- A path with steps at most `1` that reaches a level `a ≥ 0` is exactly at `a` at some time. -/
private theorem Reaches.exists_eq {a : ℤ} (ha : 0 ≤ a) {x : ℕ → ℤ} (hx : ∀ i, x i ≤ 1) {i : ℕ}
    (h : Reaches a x i) : ∃ k ≤ i, ∑ j ∈ range k, x j = a := by
  induction i with
  | zero =>
    obtain ⟨k, hk, hak⟩ := h
    obtain rfl : k = 0 := by omega
    exact ⟨0, le_rfl, by simp only [range_zero, sum_empty] at hak ⊢; omega⟩
  | succ i ih =>
    by_cases hi : Reaches a x i
    · obtain ⟨k, hk, hka⟩ := ih hi
      exact ⟨k, by omega, hka⟩
    · have hlt : ∑ j ∈ range i, x j < a := not_le.1 fun hle ↦ hi ⟨i, le_rfl, hle⟩
      have hle := (reaches_succ_iff.1 h).resolve_left hi
      rw [sum_range_succ] at hle
      exact ⟨i + 1, le_rfl, by rw [sum_range_succ]; linarith [hx i]⟩

/-- Negate every step taken at or after the first time the path reaches `a`. -/
private def reflectSteps (a : ℤ) (x : ℕ → ℤ) (i : ℕ) : ℤ :=
  if Reaches a x i then -x i else x i

/-- After the path reaches `a`, the reflected path is the mirror image `2 * a - S` of the path;
before, the two paths agree. -/
private theorem sum_range_reflectSteps {a : ℤ} (ha : 0 ≤ a) {x : ℕ → ℤ} (hx : ∀ i, x i ≤ 1)
    (k : ℕ) : ∑ j ∈ range k, reflectSteps a x j =
      if Reaches a x k then 2 * a - ∑ j ∈ range k, x j else ∑ j ∈ range k, x j := by
  induction k with
  | zero =>
    split_ifs with h
    · obtain ⟨k, hk, hak⟩ := h
      obtain rfl : k = 0 := by omega
      simp only [range_zero, sum_empty] at hak ⊢
      omega
    · rfl
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ih, reflectSteps]
    by_cases hk : Reaches a x k
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left (hk.mono (Nat.le_succ k))]
      ring
    · have hlt : ∑ j ∈ range k, x j < a := not_le.1 fun hle ↦ hk ⟨k, le_rfl, hle⟩
      rw [ite_eq_right hk, ite_eq_right hk]
      split_ifs with hk'
      · have hle := (reaches_succ_iff.1 hk').resolve_left hk
        rw [sum_range_succ] at hle
        linarith [hx k]
      · rfl

/-- The reflected path reaches `a` at the same times as the original one. -/
private theorem reaches_reflectSteps_iff {a : ℤ} (ha : 0 ≤ a) {x : ℕ → ℤ} (hx : ∀ i, x i ≤ 1)
    {i : ℕ} : Reaches a (reflectSteps a x) i ↔ Reaches a x i := by
  constructor
  · rintro ⟨k, hk, hak⟩
    rw [sum_range_reflectSteps ha hx] at hak
    split_ifs at hak with hr
    · exact hr.mono hk
    · exact ⟨k, hk, hak⟩
  · intro hr
    obtain ⟨k, hk, hka⟩ := hr.exists_eq ha hx
    refine ⟨k, hk, ?_⟩
    rw [sum_range_reflectSteps ha hx, ite_eq_left ⟨k, le_rfl, hka.ge⟩, hka]
    omega

/-! ### Reflecting sign vectors -/

/-- A vector of the first `n` steps, continued by zero steps. -/
private def extendSteps {n : ℕ} (v : Fin n → ℤ) (i : ℕ) : ℤ :=
  if h : i < n then v ⟨i, h⟩ else 0

private theorem extendSteps_units_le_one {n : ℕ} (ε : Fin n → ℤˣ) (i : ℕ) :
    extendSteps (fun j ↦ (ε j : ℤ)) i ≤ 1 := by
  rw [extendSteps]
  split_ifs with h
  · rcases Int.units_eq_one_or (ε ⟨i, h⟩) with he | he <;> simp [he]
  · exact zero_le_one

/-- Negate every sign at or after the first time the walk with these signs reaches `a`. -/
private def reflectSigns (a : ℤ) {n : ℕ} (ε : Fin n → ℤˣ) (i : Fin n) : ℤˣ :=
  if Reaches a (extendSteps fun j ↦ (ε j : ℤ)) i then -ε i else ε i

private theorem extendSteps_reflectSigns (a : ℤ) {n : ℕ} (ε : Fin n → ℤˣ) :
    extendSteps (fun j ↦ (reflectSigns a ε j : ℤ)) =
      reflectSteps a (extendSteps fun j ↦ (ε j : ℤ)) := by
  funext i
  by_cases hi : i < n
  · simp only [extendSteps, reflectSteps, reflectSigns, dite_eq_left hi]
    split_ifs <;> simp
  · simp [extendSteps, reflectSteps, hi]

private theorem reflectSigns_reflectSigns {a : ℤ} (ha : 0 ≤ a) {n : ℕ} (ε : Fin n → ℤˣ) :
    reflectSigns a (reflectSigns a ε) = ε := by
  have hr : ∀ i, Reaches a (extendSteps fun j ↦ (reflectSigns a ε j : ℤ)) i ↔
      Reaches a (extendSteps fun j ↦ (ε j : ℤ)) i := fun i ↦ by
    rw [extendSteps_reflectSigns, reaches_reflectSteps_iff ha (extendSteps_units_le_one ε)]
  funext i
  rw [reflectSigns]
  simp only [hr]
  by_cases hi : Reaches a (extendSteps fun j ↦ (ε j : ℤ)) i <;> simp [hi, reflectSigns]

/-- Among the sign vectors whose walk reaches `a ≥ 0` by time `n`, as many end at a point with
property `p` as end at a point whose reflection in `a` has property `p`. -/
private theorem card_reaches_and_sum_eq {a : ℤ} (ha : 0 ≤ a) (n : ℕ) (p : ℤ → Prop)
    [DecidablePred p] :
    #{ε : Fin n → ℤˣ | Reaches a (extendSteps fun j ↦ (ε j : ℤ)) n ∧
        p (∑ j ∈ range n, extendSteps (fun j ↦ (ε j : ℤ)) j)} =
      #{ε : Fin n → ℤˣ | Reaches a (extendSteps fun j ↦ (ε j : ℤ)) n ∧
        p (2 * a - ∑ j ∈ range n, extendSteps (fun j ↦ (ε j : ℤ)) j)} := by
  -- The reflection `reflectSigns a` is an involution exchanging the two sets.
  have hmaps (q : ℤ → ℤ) (ε : Fin n → ℤˣ)
      (hε : Reaches a (extendSteps fun j ↦ (ε j : ℤ)) n ∧
        p (q (∑ j ∈ range n, extendSteps (fun j ↦ (ε j : ℤ)) j))) :
      Reaches a (extendSteps fun j ↦ (reflectSigns a ε j : ℤ)) n ∧
        p (q (2 * a - ∑ j ∈ range n, extendSteps (fun j ↦ (reflectSigns a ε j : ℤ)) j)) := by
    have hx := extendSteps_units_le_one ε
    rw [extendSteps_reflectSigns, reaches_reflectSteps_iff ha hx,
      sum_range_reflectSteps ha hx, ite_eq_left hε.1, sub_sub_cancel]
    exact hε
  refine card_nbij' (reflectSigns a) (reflectSigns a) ?_ ?_
    (fun ε _ ↦ reflectSigns_reflectSigns ha ε) (fun ε _ ↦ reflectSigns_reflectSigns ha ε)
  · intro ε hε
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε ⊢
    exact hmaps id ε hε
  · intro ε hε
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε ⊢
    simpa only [sub_sub_cancel] using hmaps (fun s ↦ 2 * a - s) ε hε

/-! ### The reflection principle -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

omit [MeasurableSpace Ω] in
private theorem sum_range_extendSteps (ω : Ω) {n k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ range k, extendSteps (fun i : Fin n ↦ ξ i ω) j = partialSum ξ k ω := by
  rw [partialSum_apply]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [extendSteps, dite_eq_left (by rw [mem_range] at hj; omega)]

/-- **The reflection principle**, for every property `p` of the endpoint. Let `a` be a natural
number. Reaching `a` by time `n` and ending at a point with property `p` has the same probability
as reaching `a` by time `n` and ending at a point whose reflection `2 * a - S n` in `a` has
property `p`. -/
theorem IsSimpleRandomWalk.measure_exists_le_partialSum_and_two_mul_sub
    (h : IsSimpleRandomWalk P ξ) (n a : ℕ) (p : ℤ → Prop) :
    P {ω | (∃ k ≤ n, (a : ℤ) ≤ partialSum ξ k ω) ∧ p (partialSum ξ n ω)} =
      P {ω | (∃ k ≤ n, (a : ℤ) ≤ partialSum ξ k ω) ∧ p (2 * a - partialSum ξ n ω)} := by
  classical
  -- Both events are events about the vector of the first `n` steps.
  have hset (q : ℤ → Prop) :
      {ω | (∃ k ≤ n, (a : ℤ) ≤ partialSum ξ k ω) ∧ q (partialSum ξ n ω)} =
        {ω | (fun i : Fin n ↦ ξ i ω) ∈ {v : Fin n → ℤ | Reaches a (extendSteps v) n ∧
          q (∑ j ∈ range n, extendSteps v j)}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Reaches, sum_range_extendSteps ω le_rfl]
    refine and_congr_left' (exists_congr fun k ↦ and_congr_right fun hk ↦ ?_)
    rw [sum_range_extendSteps ω hk]
  rw [hset p, hset fun s ↦ p (2 * a - s), h.measure_steps_mem_eq_card,
    h.measure_steps_mem_eq_card]
  simp only [Set.mem_ofPred_eq]
  rw [card_reaches_and_sum_eq (Int.natCast_nonneg a)]

/-- **The reflection principle** (Durrett, Theorem 4.9.1). For natural numbers `n` and `a` and
an integer `b ≤ a`, the probability that the walk reaches `a` by time `n` and ends at `b` is the
probability that it ends at `2 * a - b`. -/
theorem IsSimpleRandomWalk.measure_exists_le_partialSum_and_partialSum_eq
    (h : IsSimpleRandomWalk P ξ) (n a : ℕ) {b : ℤ} (hb : b ≤ a) :
    P {ω | (∃ k ≤ n, (a : ℤ) ≤ partialSum ξ k ω) ∧ partialSum ξ n ω = b} =
      P {ω | partialSum ξ n ω = 2 * a - b} := by
  rw [h.measure_exists_le_partialSum_and_two_mul_sub n a (· = b)]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hω⟩
    omega
  · intro hω
    exact ⟨⟨n, le_rfl, by omega⟩, by omega⟩

/-- **The law of the maximum.** For a natural number `a`, the maximum of the positions
`S 0, …, S n` is at least `a` with probability `P(S n ≥ a) + P(S n > a)`. -/
theorem IsSimpleRandomWalk.measure_exists_le_partialSum
    (h : IsSimpleRandomWalk P ξ) (n a : ℕ) :
    P {ω | ∃ k ≤ n, (a : ℤ) ≤ partialSum ξ k ω} =
      P {ω | (a : ℤ) ≤ partialSum ξ n ω} + P {ω | (a : ℤ) < partialSum ξ n ω} := by
  -- Split according to whether the walk ends below `a`; ending at or above `a` reaches `a`.
  have hsplit : {ω | ∃ k ≤ n, (a : ℤ) ≤ partialSum ξ k ω} =
      {ω | (a : ℤ) ≤ partialSum ξ n ω} ∪
        {ω | (∃ k ≤ n, (a : ℤ) ≤ partialSum ξ k ω) ∧ partialSum ξ n ω < a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hω
      by_cases hn : (a : ℤ) ≤ partialSum ξ n ω
      · exact Or.inl hn
      · exact Or.inr ⟨hω, not_le.1 hn⟩
    · rintro (hn | ⟨hω, -⟩)
      · exact ⟨n, le_rfl, hn⟩
      · exact hω
  have hS : AEMeasurable (partialSum ξ n) P :=
    (aestronglyMeasurable_partialSum fun i _ ↦
      (h.hasLaw i).aemeasurable.aestronglyMeasurable).aemeasurable
  have hdisj : Disjoint {ω | (a : ℤ) ≤ partialSum ξ n ω}
      {ω | (∃ k ≤ n, (a : ℤ) ≤ partialSum ξ k ω) ∧ partialSum ξ n ω < a} :=
    Set.disjoint_left.2 fun ω hle hlt ↦ (not_lt.2 hle) hlt.2
  have hnull : NullMeasurableSet {ω | (a : ℤ) ≤ partialSum ξ n ω} P :=
    hS.nullMeasurable (MeasurableSet.of_discrete (s := Set.Ici (a : ℤ)))
  rw [hsplit, measure_union₀' hnull hdisj.aedisjoint,
    h.measure_exists_le_partialSum_and_two_mul_sub n a (· < a)]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hω⟩
    omega
  · intro hω
    exact ⟨⟨n, le_rfl, hω.le⟩, by omega⟩

end TauCeti.Probability
