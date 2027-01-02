/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Card
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Positivity

/-!
# A pigeonhole on scales

A point `a` forbids scales with `A y ≥ a` and `y < B a`. If `A > 0` and `A B ≥ 1`, a
finite set `T` of such points leaves a scale in `[U / (A B) ^ #T, U]` for every `U ≥ 0`.

Consider the largest point `a`. If `B a ≤ U`, the right endpoint works for every point.
Otherwise, delete `a` and search below `U / (A B)`: there `A y ≤ U / B < a`, and the
remaining points cost at most one factor `A B` each.

With `A = 2` and upper endpoint `U / 2`, the lower endpoint is `U / (2 * (2 * B) ^ #T)`.
Taking `U = log X` and `T` a set of logarithms gives a window `[Y, Y ^ 2]` below `X`
that avoids finitely many exceptional values.

A multiset of `n` points misses one of any `n + 1` pairwise disjoint sets. For `b ≥ 1`, the
`n + 1` intervals `[bᵏ, bᵏ⁺¹)`, `k ≤ n`, are pairwise disjoint, so the values `f a` of a multiset
`s` of `n` points miss one of them. With `f a = ‖z - a‖` this selects an annulus
`bᵏ ≤ ‖w - z‖ < bᵏ⁺¹` about `z` containing no point of `s`, which is how scales free of zeros are
chosen around a point in estimates for vortices.

## Main results

* `Finset.exists_mem_Icc_forall_mul_lt_or_mul_le`: the pigeonhole with a variable scale ratio.
* `Finset.exists_mem_Icc_forall_two_mul_lt_or_mul_le`: the dyadic statement used for power windows.
* `Multiset.exists_le_card_forall_notMem`: one of `card s + 1` pairwise disjoint sets contains no
  point of the multiset `s`.
* `Multiset.exists_le_card_forall_notMem_Ico_pow`: one of the `card s + 1` intervals
  `[bᵏ, bᵏ⁺¹)` misses every value `f a`, `a ∈ s`.

## References

* The statement follows, for `B > 1`, `UpperTheory.V.Win.window1`
  (`src/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Window1.lean`)
  of L. Alpöge, Lean formalization of the Riemann hypothesis for Dirichlet L-functions,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005>.
-/

public section

open Function Set

namespace Finset

variable {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {B : 𝕜}

/-- A finite set of obstructions leaves a scale between `U / (A * B) ^ #T` and `U`:
each point lies above `A * y` or at most at `y / B`. -/
theorem exists_mem_Icc_forall_mul_lt_or_mul_le (T : Finset 𝕜) {A U : 𝕜} (hA : 0 < A)
    (hAB : 1 ≤ A * B) (hU : 0 ≤ U) :
    ∃ y ∈ Icc (U / (A * B) ^ #T) U, ∀ a ∈ T, A * y < a ∨ B * a ≤ y := by
  have hB : 0 < B := pos_of_mul_pos_right (one_pos.trans_le hAB) hA.le
  induction T using Finset.induction_on_max generalizing U with
  | empty => exact ⟨U, by simp, by simp⟩
  | insert a s has ih =>
    rw [card_insert_of_notMem fun h ↦ (has a h).false]
    by_cases h : B * a ≤ U
    · refine ⟨U, ⟨div_le_self hU (one_le_pow₀ hAB), le_rfl⟩, ?_⟩
      intro b hb
      have hba : b ≤ a := (mem_insert.1 hb).elim le_of_eq fun h ↦ (has b h).le
      exact Or.inr ((mul_le_mul_of_nonneg_left hba hB.le).trans h)
    · obtain ⟨y, ⟨hlo, hhi⟩, hy⟩ := ih (U := U / (A * B)) (by positivity)
      refine ⟨y, ⟨?_, hhi.trans (div_le_self hU hAB)⟩, ?_⟩
      · simpa only [pow_succ', div_div] using hlo
      · intro b hb
        rcases mem_insert.1 hb with rfl | hb
        · left
          calc A * y ≤ A * (U / (A * B)) := mul_le_mul_of_nonneg_left hhi hA.le
            _ = U / B := by rw [← mul_div_assoc, mul_div_mul_left _ _ hA.ne']
            _ < b := (div_lt_iff₀' hB).2 (lt_of_not_ge h)
        · exact hy b hb

/-- **A pigeonhole on scales.** Let `2 B ≥ 1`, `U ≥ 0` and let `T` be a finite set of at most `R`
elements of a linearly ordered semifield. Then some `y ∈ [U / (2 * (2 * B) ^ R), U / 2]` has
`2 y < a` or `B a ≤ y` for every `a ∈ T`, that is, no point of `T` lies in `(y / B, 2 y]`. -/
theorem exists_mem_Icc_forall_two_mul_lt_or_mul_le (T : Finset 𝕜) (hB : 1 ≤ 2 * B) {U : 𝕜}
    (hU : 0 ≤ U) {R : ℕ} (hT : #T ≤ R) :
    ∃ y ∈ Icc (U / (2 * (2 * B) ^ R)) (U / 2), ∀ a ∈ T, 2 * y < a ∨ B * a ≤ y := by
  obtain ⟨y, ⟨hlo, hhi⟩, hy⟩ := T.exists_mem_Icc_forall_mul_lt_or_mul_le
    (U := U / 2) two_pos hB (by positivity)
  refine ⟨y, ⟨?_, hhi⟩, hy⟩
  rw [← div_div]
  exact (div_le_div_of_nonneg_left (by positivity) (pow_pos (one_pos.trans_le hB) _)
    (pow_le_pow_right₀ hB hT)).trans hlo

end Finset

namespace Multiset

/-- **Pigeonhole for disjoint sets.** Among `card s + 1` pairwise disjoint sets, one contains no
point of the multiset `s`. -/
theorem exists_le_card_forall_notMem {α : Type*} (s : Multiset α) {I : ℕ → Set α}
    (hI : _root_.Pairwise (Disjoint on I)) : ∃ k ≤ card s, ∀ a ∈ s, a ∉ I k := by
  classical
  by_contra! h
  have hcard := Finset.card_le_card_of_forall_subsingleton (fun k a ↦ a ∈ I k)
    (s := Finset.range (card s + 1)) (t := s.toFinset)
    (fun k hk ↦ by simpa using h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    fun a _ ↦ (subsingleton_setOfPred_mem_iff_pairwise_disjoint.2 hI a).anti fun _ hk ↦ hk.2
  rw [Finset.card_range] at hcard
  exact (hcard.trans (toFinset_card_le s)).not_gt (Nat.lt_succ_self _)

/-- **An interval of a geometric sequence avoiding a multiset.** For `b ≥ 1`, one of the
`card s + 1` intervals `[bᵏ, bᵏ⁺¹)`, `k ≤ card s`, contains no value `f a`, `a ∈ s`. -/
theorem exists_le_card_forall_notMem_Ico_pow {α R : Type*} [Semiring R] [LinearOrder R]
    [IsOrderedRing R] (s : Multiset α) (f : α → R) {b : R} (hb : 1 ≤ b) :
    ∃ k ≤ card s, ∀ a ∈ s, f a ∉ Set.Ico (b ^ k) (b ^ (k + 1)) :=
  s.exists_le_card_forall_notMem (I := fun k ↦ f ⁻¹' Set.Ico (b ^ k) (b ^ (k + 1))) fun _ _ h ↦
    (Monotone.pairwise_disjoint_on_Ico_succ (pow_right_mono₀ hb) h).preimage f

end Multiset
