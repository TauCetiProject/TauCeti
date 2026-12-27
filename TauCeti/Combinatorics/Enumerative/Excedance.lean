/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Eulerian
public import TauCeti.Combinatorics.Enumerative.FundamentalBijection

/-!
# Excedances of permutations

An *excedance* of a permutation `σ` of a finite linear order is an element `i` with `i < σ i`, and a
*weak excedance* is an element `i` with `i ≤ σ i`. This file defines the number of excedances and
the number of weak excedances of a permutation, and shows that on the symmetric group both are
Eulerian statistics: `A(n, k)` permutations of `Fin n` have `k` excedances, and for `n ≥ 1` as many
have `k + 1` weak excedances, where `A(n, k)` is the number of permutations with `k` descents.

The link with descents is the fundamental bijection `σ ↦ σ.fundamentalWord`, which writes the
cycles of `σ` one after another: a position of the fundamental word is a descent exactly when `σ`
decreases the letter there. So the descents of the fundamental word of `σ` correspond to the
excedances of `σ⁻¹`, and the other positions to the weak excedances of `σ`.

## Main definitions

* `Equiv.Perm.excedanceCount`: the number of `i` with `i < σ i`.
* `Equiv.Perm.weakExcedanceCount`: the number of `i` with `i ≤ σ i`.

## Main results

* `Equiv.Perm.excedanceCount_inv_add_weakExcedanceCount`: the excedances of `σ⁻¹` and the weak
  excedances of `σ` together number the elements of the linear order.
* `Equiv.Perm.mem_descentSet_fundamentalWord_iff`: the descents of the fundamental word are the
  positions of the letters that `σ` decreases.
* `Equiv.Perm.descentCount_fundamentalWord`, `Equiv.Perm.sub_descentCount_fundamentalWord`: the
  fundamental word of `σ` has as many descents as `σ⁻¹` has excedances, and the number of the
  remaining positions is the number of weak excedances of `σ`.
* `TauCeti.card_excedanceCount_eq_eulerianNumber`,
  `TauCeti.card_weakExcedanceCount_eq_eulerianNumber`: the Eulerian numbers count permutations by
  excedances and by weak excedances.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, p. 40 and
  Proposition 1.4.3.
* D. Foata and M.-P. Schützenberger, *Théorie géométrique des polynômes eulériens*, Lecture Notes
  in Mathematics 138, Springer, 1970, Ch. I §4.
* The statements and the plan of the proofs are adapted from
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant, Apache-2.0: the definitions
  `EnumerativeCombinatorics.excedances` and `EnumerativeCombinatorics.weakExcedances` in
  `EnumerativeCombinatorics/Definitions.lean`,
  `EnumerativeCombinatorics.exists_descent_fundamentalWord_iff` in
  `EnumerativeCombinatorics/Permutation/FundamentalWord.lean`, and
  `EnumerativeCombinatorics.sub_des_fundamentalWord`,
  `EnumerativeCombinatorics.card_excedances_add_card_weakExcedances_inv`,
  `EnumerativeCombinatorics.one_le_card_weakExcedances`,
  `EnumerativeCombinatorics.card_weakExcedances_eq_eulerian` and
  `EnumerativeCombinatorics.card_excedances_eq_eulerian` in
  `EnumerativeCombinatorics/Permutation/EulerianNumber.lean`.
-/

public section

open Finset TauCeti

namespace Equiv.Perm

variable {α : Type*} [Fintype α]

/-- The **number of excedances** of a permutation `σ`: the number of `i` with `i < σ i`. -/
def excedanceCount [LT α] [DecidableLT α] (σ : Perm α) : ℕ :=
  #{i | i < σ i}

/-- The **number of weak excedances** of a permutation `σ`: the number of `i` with `i ≤ σ i`. -/
def weakExcedanceCount [LE α] [DecidableLE α] (σ : Perm α) : ℕ :=
  #{i | i ≤ σ i}

/-- `σ.excedanceCount` is the number of `i` with `i < σ i`. -/
theorem excedanceCount_def [LT α] [DecidableLT α] (σ : Perm α) :
    σ.excedanceCount = #{i | i < σ i} :=
  (rfl)

/-- `σ.weakExcedanceCount` is the number of `i` with `i ≤ σ i`. -/
theorem weakExcedanceCount_def [LE α] [DecidableLE α] (σ : Perm α) :
    σ.weakExcedanceCount = #{i | i ≤ σ i} :=
  (rfl)

/-- The number of excedances of `σ⁻¹` is the number of `i` with `σ i < i`. -/
theorem excedanceCount_inv [LT α] [DecidableLT α] (σ : Perm α) :
    σ⁻¹.excedanceCount = #{i | σ i < i} := by
  rw [excedanceCount_def]
  exact card_equiv σ⁻¹ fun i => by simp

/-- The number of weak excedances of `σ⁻¹` is the number of `i` with `σ i ≤ i`. -/
theorem weakExcedanceCount_inv [LE α] [DecidableLE α] (σ : Perm α) :
    σ⁻¹.weakExcedanceCount = #{i | σ i ≤ i} := by
  rw [weakExcedanceCount_def]
  exact card_equiv σ⁻¹ fun i => by simp

/-- The identity permutation has no excedances. -/
@[simp]
theorem excedanceCount_one [Preorder α] [DecidableLT α] : (1 : Perm α).excedanceCount = 0 := by
  simp [excedanceCount_def]

/-- Every element is a weak excedance of the identity permutation. -/
@[simp]
theorem weakExcedanceCount_one [Preorder α] [DecidableLE α] :
    (1 : Perm α).weakExcedanceCount = Fintype.card α := by
  simp [weakExcedanceCount_def]

/-- The number of weak excedances of a permutation is at most the number of elements. -/
theorem weakExcedanceCount_le_card [LE α] [DecidableLE α] (σ : Perm α) :
    σ.weakExcedanceCount ≤ Fintype.card α := by
  rw [weakExcedanceCount_def]
  exact card_le_univ _

/-- A permutation has at most as many excedances as weak excedances. -/
theorem excedanceCount_le_weakExcedanceCount [Preorder α] [DecidableLE α] [DecidableLT α]
    (σ : Perm α) : σ.excedanceCount ≤ σ.weakExcedanceCount := by
  rw [excedanceCount_def, weakExcedanceCount_def]
  exact card_le_card (monotone_filter_right _ fun _ _ => le_of_lt)

/-- The weak excedances of a permutation are its excedances and its fixed points. -/
theorem excedanceCount_add_card_filter_apply_eq [PartialOrder α] [DecidableLE α] [DecidableLT α]
    [DecidableEq α] (σ : Perm α) :
    σ.excedanceCount + #{i | σ i = i} = σ.weakExcedanceCount := by
  rw [excedanceCount_def, weakExcedanceCount_def, ← card_union_of_disjoint, ← filter_or]
  · simp only [le_iff_lt_or_eq, eq_comm (a := σ _)]
  · exact disjoint_filter.2 fun _ _ h => h.ne'

/-- Every element is a weak excedance of a permutation of a finite partial order if and only if the
permutation is the identity. -/
@[simp]
theorem weakExcedanceCount_eq_card_iff [PartialOrder α] [DecidableLE α] {σ : Perm α} :
    σ.weakExcedanceCount = Fintype.card α ↔ σ = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ weakExcedanceCount_one⟩
  rw [weakExcedanceCount_def, ← card_univ, card_filter_eq_iff] at h
  -- the iterates `i ≤ σ i ≤ σ (σ i) ≤ ⋯` return to `i`, so they are all equal to `i`
  refine Perm.ext fun i => by_contra fun hi =>
    Function.not_monotone_of_mem_periodicPts (σ.injective.mem_periodicPts i) hi fun _ _ hkl =>
      Function.monotone_iterate_of_id_le (fun j => h j (mem_univ j)) hkl i

/-- Not every element of a nonempty finite order is an excedance of a permutation. -/
theorem excedanceCount_lt_card [Preorder α] [DecidableLT α] [Nonempty α] (σ : Perm α) :
    σ.excedanceCount < Fintype.card α := by
  obtain ⟨m, hm⟩ := (univ : Finset α).exists_maximal univ_nonempty
  rw [excedanceCount_def]
  exact card_lt_univ_of_notMem (x := m) (by simpa using hm.not_gt (mem_univ _))

section LinearOrder

variable [LinearOrder α] (σ : Perm α)

/-- **Excedances and weak excedances are complementary**: the excedances of `σ⁻¹` and the weak
excedances of `σ` together number the elements of the linear order. -/
theorem excedanceCount_inv_add_weakExcedanceCount :
    σ⁻¹.excedanceCount + σ.weakExcedanceCount = Fintype.card α := by
  simpa [excedanceCount_inv, weakExcedanceCount_def] using
    card_filter_add_card_filter_not (s := univ) fun i => σ i < i

/-- A permutation of a finite linear order has no excedances if and only if it is the identity. -/
@[simp]
theorem excedanceCount_eq_zero_iff {σ : Perm α} : σ.excedanceCount = 0 ↔ σ = 1 := by
  rw [← inv_eq_one, ← weakExcedanceCount_eq_card_iff,
    ← σ⁻¹.excedanceCount_inv_add_weakExcedanceCount, inv_inv, right_eq_add]

/-- A permutation of a nonempty finite linear order has a weak excedance. -/
theorem weakExcedanceCount_pos [Nonempty α] : 0 < σ.weakExcedanceCount := by
  have h := σ.excedanceCount_inv_add_weakExcedanceCount
  have := σ⁻¹.excedanceCount_lt_card
  omega

end LinearOrder

section RevPerm

variable {n : ℕ} (σ : Perm (Fin n))

/-- Reversing both positions and values has the same effect on the number of excedances as
inversion. -/
@[simp]
theorem excedanceCount_revPerm_mul_mul_revPerm :
    (Fin.revPerm * σ * Fin.revPerm).excedanceCount = σ⁻¹.excedanceCount := by
  rw [excedanceCount_def, excedanceCount_inv]
  exact card_equiv Fin.revPerm fun i => by simp [Fin.lt_rev_iff]

/-- Reversing both positions and values has the same effect on the number of weak excedances as
inversion. -/
@[simp]
theorem weakExcedanceCount_revPerm_mul_mul_revPerm :
    (Fin.revPerm * σ * Fin.revPerm).weakExcedanceCount = σ⁻¹.weakExcedanceCount := by
  rw [weakExcedanceCount_def, weakExcedanceCount_inv]
  exact card_equiv Fin.revPerm fun i => by simp [Fin.le_rev_iff]

end RevPerm

section FundamentalWord

variable {n : ℕ} (σ : Perm (Fin n))

/-- **The descents of the fundamental word** of `σ` are the positions of the letters that `σ`
decreases. -/
theorem mem_descentSet_fundamentalWord_iff {i : Fin n} :
    (i : ℕ) ∈ descentSet σ.fundamentalWord ↔ σ (σ.fundamentalWord i) < σ.fundamentalWord i := by
  by_cases hi : ∀ j : Fin n, (j : ℕ) = i + 1 → j ∈ ltrMaxima σ.fundamentalWord
  · -- the letter at `i` ends its cycle: it is followed by a larger letter, if any
    rw [σ.apply_fundamentalWord_of_forall_mem_ltrMaxima hi]
    refine iff_of_false (fun h => ?_) (le_partialSups _ i).not_gt
    have hj := lt_of_mem_descentSet h
    have hmax := mem_ltrMaxima.1 (hi ⟨i + 1, hj⟩ rfl) i (Nat.lt_succ_self i)
    exact hmax.not_gt ((mem_descentSet_iff_lt rfl).1 h)
  · push Not at hi
    obtain ⟨j, hij, hj⟩ := hi
    rw [mem_descentSet_iff_lt hij, σ.apply_fundamentalWord_of_notMem_ltrMaxima hij hj]

/-- **The fundamental word of `σ` has as many descents as `σ⁻¹` has excedances.** -/
@[simp]
theorem descentCount_fundamentalWord :
    σ.fundamentalWord.descentCount = σ⁻¹.excedanceCount := by
  rw [descentCount_eq_card_fin, excedanceCount_inv]
  exact card_equiv σ.fundamentalWord fun i => by
    simp [← mem_descentSet_fundamentalWord_iff]

/-- **The positions of the fundamental word of `σ` that are not descents**, the last position
included, are as many as the weak excedances of `σ`. -/
theorem sub_descentCount_fundamentalWord :
    n - σ.fundamentalWord.descentCount = σ.weakExcedanceCount := by
  have h := σ.excedanceCount_inv_add_weakExcedanceCount
  rw [Fintype.card_fin] at h
  rw [descentCount_fundamentalWord]
  omega

end FundamentalWord

end Equiv.Perm

namespace TauCeti

/-- **Permutations by number of excedances**: the number of permutations of `Fin n` with `k`
excedances is the Eulerian number `A(n, k)`. -/
@[simp]
theorem card_excedanceCount_eq_eulerianNumber (n k : ℕ) :
    #{σ : Equiv.Perm (Fin n) | σ.excedanceCount = k} = eulerianNumber n k := by
  rw [eulerianNumber_def]
  exact card_equiv ((Equiv.inv _).trans (Equiv.Perm.fundamentalBijection n)) fun σ => by simp

/-- **Permutations by number of weak excedances**: for `n ≥ 1`, the number of permutations of
`Fin n` with `k + 1` weak excedances is the Eulerian number `A(n, k)`. -/
@[simp]
theorem card_weakExcedanceCount_eq_eulerianNumber {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    #{σ : Equiv.Perm (Fin n) | σ.weakExcedanceCount = k + 1} = eulerianNumber n k := by
  rw [← card_ascentCount_eq_eulerianNumber]
  refine card_equiv (Equiv.Perm.fundamentalBijection n) fun σ => ?_
  have hdes := σ.fundamentalWord.descentCount_add_ascentCount
  have hweak := σ.sub_descentCount_fundamentalWord
  simp only [mem_filter_univ, Equiv.Perm.fundamentalBijection_apply]
  omega

end TauCeti
