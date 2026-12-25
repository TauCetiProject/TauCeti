/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Endpoints
import TauCeti.MeasureTheory.Constructions.Cylinder.Events

/-!
# The reflection principle for the simple random walk

Let `S n = partialSum ξ n` be the position of a simple random walk and let `a` be a natural number.
Reflecting the steps taken after the walk first reaches level `a` maps the paths of length `n`
that reach `a` onto themselves and sends the endpoint `S n` to `2 * a - S n`. This gives

* `card_exists_le_sum_and_two_mul_sub`, the counting form: among the sign vectors
  `ε : Fin n → ℤˣ` whose partial sums reach an integer level `a ≥ 0`, as many have total sum
  with a property `p` as have total sum whose reflection in `a` has `p`.

Since every sign vector has the same probability, it gives in turn

* `IsSimpleRandomWalk.measure_exists_le_partialSum_and_two_mul_sub`: for every property `p` of
  the endpoint, reaching `a` by time `n` and ending at a point with property `p` has the same
  probability as reaching `a` and ending at a point whose reflection `2 * a - S n` has `p`;
* `IsSimpleRandomWalk.measure_exists_le_partialSum_and_partialSum_eq`, the reflection principle:
  for `b ≤ a`, `P(∃ k ≤ n, a ≤ S k, and S n = b) = P(S n = 2 * a - b)`;
* `IsSimpleRandomWalk.measure_exists_le_partialSum`, the law of the maximum:
  `P(max_{k ≤ n} S k ≥ a) = P(S n ≥ a) + P(S n > a)`;
* `IsSimpleRandomWalk.measureReal_forall_nonneg_and_add_partialSum_eq`, the transition
  probabilities of the walk killed at `-1`: from `x ≥ 0`, the walk stays nonnegative up to time `n`
  and ends at `y ≥ 0` with probability `P(S n = y - x) - P(S n = x + y + 2)`.

Applying the law of the maximum to the negated walk gives
`IsSimpleRandomWalk.measure_forall_nonneg_eq`. At an even horizon, staying nonnegative
has the same probability as ending at zero.

The path counting is done for an arbitrary integer step sequence whose steps are at most `1`:
such a path cannot jump over a level `a ≥ 0`, so it is at `a` exactly at its first visit to
`[a, ∞)`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Theorem 4.9.1 and the proof of Theorem 4.9.6.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), 155–211, arXiv:1101.4856v2, p. 14, for the transition
  probabilities of the killed walk.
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

private theorem reaches_zero_iff {a : ℤ} {x : ℕ → ℤ} : Reaches a x 0 ↔ a ≤ 0 := by
  simp [Reaches]

/-- A path with steps at most `1` cannot jump over a level: if it first reaches `a` at time
`i + 1`, then it is exactly at `a` at that time. -/
private theorem sum_range_succ_eq_of_not_reaches {a : ℤ} {x : ℕ → ℤ} (hx : ∀ i, x i ≤ 1)
    {i : ℕ} (hi : ¬Reaches a x i) (h : Reaches a x (i + 1)) : ∑ j ∈ range (i + 1), x j = a := by
  have hlt : ∑ j ∈ range i, x j < a := not_le.1 fun hle ↦ hi ⟨i, le_rfl, hle⟩
  have hle := (reaches_succ_iff.1 h).resolve_left hi
  rw [sum_range_succ] at hle ⊢
  linarith [hx i]

/-- A path with steps at most `1` that reaches a level `a ≥ 0` is exactly at `a` at some time. -/
private theorem Reaches.exists_eq {a : ℤ} (ha : 0 ≤ a) {x : ℕ → ℤ} (hx : ∀ i, x i ≤ 1) {i : ℕ}
    (h : Reaches a x i) : ∃ k ≤ i, ∑ j ∈ range k, x j = a := by
  induction i with
  | zero => exact ⟨0, le_rfl, by rw [range_zero, sum_empty]; linarith [reaches_zero_iff.1 h]⟩
  | succ i ih =>
    by_cases hi : Reaches a x i
    · obtain ⟨k, hk, hka⟩ := ih hi
      exact ⟨k, by omega, hka⟩
    · exact ⟨i + 1, le_rfl, sum_range_succ_eq_of_not_reaches hx hi h⟩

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
    · rw [range_zero, sum_empty, sum_empty]
      linarith [reaches_zero_iff.1 h]
    · rfl
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ih, reflectSteps]
    by_cases hk : Reaches a x k
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left (hk.mono (Nat.le_succ k))]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk]
      split_ifs with hk'
      · rw [← sum_range_succ, sum_range_succ_eq_of_not_reaches hx hk hk']
        ring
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

/-- The sum of the first `k ≤ n` entries of a vector, computed along the vector continued by
zero steps. -/
private theorem sum_range_extendSteps {n k : ℕ} (v : Fin n → ℤ) (hk : k ≤ n) :
    ∑ j ∈ range k, extendSteps v j = ∑ j : Fin n with j.val < k, v j := by
  symm
  refine sum_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun _ _ _ _ ↦ Fin.ext) (fun i hi ↦ ?_)
    fun j _ ↦ ?_
  · simpa using hj
  · rw [mem_range] at hi
    exact ⟨⟨i, by omega⟩, by simpa using hi, rfl⟩
  · rw [extendSteps, dite_eq_left j.isLt]

/-- **The reflection principle for sign vectors.** Let `a ≥ 0` be an integer. Among the sign
vectors `ε : Fin n → ℤˣ` whose partial sums `∑_{j < k} ε j` reach `a` for some `k ≤ n`, as many
have total sum with property `p` as have total sum whose reflection `2 * a - ∑ j, ε j` in `a` has
property `p`. -/
theorem card_exists_le_sum_and_two_mul_sub {a : ℤ} (ha : 0 ≤ a) (n : ℕ) (p : ℤ → Prop)
    [DecidablePred p] :
    #{ε : Fin n → ℤˣ | (∃ k ≤ n, a ≤ ∑ j : Fin n with j.val < k, (ε j : ℤ)) ∧
        p (∑ j, (ε j : ℤ))} =
      #{ε : Fin n → ℤˣ | (∃ k ≤ n, a ≤ ∑ j : Fin n with j.val < k, (ε j : ℤ)) ∧
        p (2 * a - ∑ j, (ε j : ℤ))} := by
  -- Restate both conditions along the steps continued by zeros.
  have hreach (ε : Fin n → ℤˣ) : (∃ k ≤ n, a ≤ ∑ j : Fin n with j.val < k, (ε j : ℤ)) ↔
      Reaches a (extendSteps fun j ↦ (ε j : ℤ)) n :=
    exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [sum_range_extendSteps _ hk]
  have hsum (ε : Fin n → ℤˣ) :
      ∑ j, (ε j : ℤ) = ∑ j ∈ range n, extendSteps (fun j ↦ (ε j : ℤ)) j := by
    rw [sum_range_extendSteps _ le_rfl, filter_true_of_mem fun (j : Fin n) _ ↦ j.isLt]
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
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hreach, hsum] at hε ⊢
    exact hmaps id ε hε
  · intro ε hε
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hreach, hsum] at hε ⊢
    simpa only [sub_sub_cancel] using hmaps (fun s ↦ 2 * a - s) ε hε

/-! ### The reflection principle -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

omit [MeasurableSpace Ω] in
private theorem partialSum_eq_sum_fin (ω : Ω) {n k : ℕ} (hk : k ≤ n) :
    partialSum ξ k ω = ∑ j : Fin n with j.val < k, ξ j ω := by
  rw [← sum_range_extendSteps (fun j : Fin n ↦ ξ j ω) hk, partialSum_apply]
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
        {ω | (fun i : Fin n ↦ ξ i ω) ∈ {v : Fin n → ℤ |
          (∃ k ≤ n, (a : ℤ) ≤ ∑ j : Fin n with j.val < k, v j) ∧ q (∑ j, v j)}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [partialSum_eq_sum_fin (n := n) ω le_rfl, filter_true_of_mem fun (j : Fin n) _ ↦ j.isLt]
    refine and_congr_left' (exists_congr fun k ↦ and_congr_right fun hk ↦ ?_)
    rw [partialSum_eq_sum_fin ω hk]
  rw [hset p, hset fun s ↦ p (2 * a - s), h.measure_steps_mem_eq_card,
    h.measure_steps_mem_eq_card]
  simp only [Set.mem_ofPred_eq]
  rw [card_exists_le_sum_and_two_mul_sub (Int.natCast_nonneg a)]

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

/-- **The transition probabilities of the walk killed at `-1`.** For natural numbers `x` and `y`,
the walk started at `x` stays nonnegative up to time `n` and ends at `y` with probability
`P(S n = y - x) - P(S n = x + y + 2)`. -/
theorem IsSimpleRandomWalk.measureReal_forall_nonneg_and_add_partialSum_eq
    (h : IsSimpleRandomWalk P ξ) (n x y : ℕ) :
    P.real {ω | (∀ j ≤ n, 0 ≤ (x : ℤ) + partialSum ξ j ω) ∧ (x : ℤ) + partialSum ξ n ω = y} =
      P.real {ω | partialSum ξ n ω = (y : ℤ) - x} -
        P.real {ω | partialSum ξ n ω = (x : ℤ) + y + 2} := by
  have := (h.hasLaw 0).isProbabilityMeasure
  -- The paths from `x` to `y` that reach `-1` are counted by reflecting the negated walk.
  have hbad : P.real {ω | partialSum ξ n ω = (x : ℤ) + y + 2} =
      P.real {ω | (∃ j ≤ n, (x : ℤ) + partialSum ξ j ω < 0) ∧ (x : ℤ) + partialSum ξ n ω = y} := by
    have hrefl := h.neg.measure_exists_le_partialSum_and_partialSum_eq n (x + 1)
      (b := (x : ℤ) - y) (by omega)
    rw [show 2 * ((x + 1 : ℕ) : ℤ) - (x - y) = x + y + 2 by push_cast; ring] at hrefl
    simp only [partialSum_neg, Pi.neg_apply, neg_eq_iff_eq_neg, h.measure_partialSum_eq_neg]
      at hrefl
    rw [measureReal_def, ← hrefl, ← measureReal_def]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact and_congr (exists_congr fun j ↦ and_congr_right fun _ ↦ by omega) (by omega)
  have hsplit := measureReal_inter_add_sdiff₀ (s := {ω | (x : ℤ) + partialSum ξ n ω = y})
    (DependsOn.nullMeasurableSet_setOf (Δ := Set.Iic n) (q := fun s ↦ ∀ j ≤ n, 0 ≤ (x : ℤ) + s j)
      (fun s t hst ↦ propext <| forall₂_congr fun j hj ↦ by rw [hst j hj]) (Set.finite_Iic n)
      fun j _ ↦ h.aemeasurable_partialSum j)
  rw [hbad, eq_sub_iff_add_eq]
  convert hsplit using 3
  · rw [Set.inter_comm, ← Set.ofPred_and]
  · ext ω
    simp [and_comm]
  · ext ω
    omega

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
  have hS : AEMeasurable (partialSum ξ n) P := h.aemeasurable_partialSum n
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

/-- At an even horizon, staying nonnegative has the same probability as ending at zero. -/
theorem IsSimpleRandomWalk.measure_forall_nonneg_eq (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | ∀ j ∈ Icc 1 (2 * n), 0 ≤ partialSum ξ j ω} =
      P {ω | partialSum ξ (2 * n) ω = 0} := by
  have := (h.hasLaw 0).isProbabilityMeasure
  -- Apply the law of the maximum to the negated walk, then reflect at zero.
  have hmax := h.neg.measure_exists_le_partialSum (2 * n) 1
  have hzero (ω : Ω) : ∃ k ≤ 2 * n, 0 ≤ partialSum (-ξ) k ω := ⟨0, by simp, by simp⟩
  have hsym := h.neg.measure_exists_le_partialSum_and_two_mul_sub (2 * n) 0 (1 < ·)
  simp only [Nat.cast_zero, hzero, true_and, mul_zero, zero_sub] at hsym
  rw [Nat.cast_one, hsym] at hmax
  simp only [partialSum_neg, Pi.neg_apply, neg_neg] at hmax
  have hbad : {ω | ∀ j ∈ Icc 1 (2 * n), 0 ≤ partialSum ξ j ω}ᶜ =
      {ω | ∃ k ≤ 2 * n, 1 ≤ -partialSum ξ k ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop, mem_Icc]
    refine exists_congr fun k ↦ ?_
    by_cases hk : k = 0
    · simp [hk]
    · omega
  have hS := h.aemeasurable_partialSum (2 * n)
  have hneg : NullMeasurableSet {ω | 1 ≤ -partialSum ξ (2 * n) ω} P :=
    hS.nullMeasurable (MeasurableSet.of_discrete (s := {x : ℤ | 1 ≤ -x}))
  have hdisj : Disjoint {ω | 1 ≤ -partialSum ξ (2 * n) ω}
      {ω | 1 < partialSum ξ (2 * n) ω} := by
    rw [Set.disjoint_left]
    simp only [Set.mem_ofPred_eq]
    intro ω
    omega
  -- The two tails miss only zero, since the endpoint is even.
  have htails : {ω | 1 ≤ -partialSum ξ (2 * n) ω} ∪ {ω | 1 < partialSum ξ (2 * n) ω} =ᵐ[P]
      {ω | partialSum ξ (2 * n) ω = 0}ᶜ := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h.ae_exists_partialSum_eq_sub_two_mul (2 * n)] with ω hω
    obtain ⟨j, -, hj⟩ := hω
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  have hn : NullMeasurableSet {ω | ∀ j ∈ Icc 1 (2 * n), 0 ≤ partialSum ξ j ω} P := by
    simp only [Set.ofPred_forall]
    exact .biInter (Set.to_countable _) fun j _ ↦
      (h.aemeasurable_partialSum j).nullMeasurable (MeasurableSet.of_discrete (s := Set.Ici 0))
  have he : NullMeasurableSet {ω | partialSum ξ (2 * n) ω = 0} P :=
    hS.nullMeasurableSet_preimage (measurableSet_singleton 0)
  rw [← hbad, ← measure_union₀' hneg hdisj.aedisjoint, measure_congr htails] at hmax
  rw [← compl_compl {ω | ∀ j ∈ Icc 1 (2 * n), 0 ≤ partialSum ξ j ω},
    prob_compl_eq_one_sub₀ hn.compl, hmax, ← prob_compl_eq_one_sub₀ he.compl, compl_compl]

end TauCeti.Probability
