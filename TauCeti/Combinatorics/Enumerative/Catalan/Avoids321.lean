/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord
public import TauCeti.Combinatorics.Enumerative.DyckWord.OrderHom
public import TauCeti.Combinatorics.Enumerative.PermutationPattern
public import TauCeti.Combinatorics.Enumerative.Records
import TauCeti.Algebra.BigOperators.Finset.Swap
import TauCeti.Order.PartialSups

/-!
# `321`-avoiding permutations and Dyck paths

A permutation `σ` of `Fin n` avoids the pattern `321`, the reversal `Fin.revPerm` of `Fin 3`, when
its one-line notation has no decreasing subsequence of length three. Such a permutation is
determined by its running maximum `partialSups σ`, and the running maxima that arise are exactly the
order-preserving maps `f : Fin n → Fin n` with `i ≤ f i` for every `i`.

With `m₀ = 0` and `mᵢ = 1 + max (σ 0, …, σ (i - 1))` for `1 ≤ i ≤ n`, the *lattice path* of `σ` is
the Dyck path with the steps `U ^ (m₁ - m₀) D U ^ (m₂ - m₁) D ⋯ U ^ (mₙ - mₙ₋₁) D`. It follows that
the lattice path is a bijection from the `321`-avoiding permutations of `Fin n` onto the Dyck words
of semilength `n`, so that there are `catalan n` such permutations.

For instance the lattice path of `1 0 2` is `U U D D U D`.

## Main definitions

* `Equiv.Perm.prefixMax σ i`: the number `mᵢ`.
* `Equiv.Perm.toDyckWord σ`: the Dyck word of the lattice path of `σ`.

## Main results

* `Equiv.Perm.prefixMax_val_add_one`: the prefix maxima in terms of the running maximum.
* `Equiv.Perm.toList_toDyckWord`: the steps of the lattice path.
* `TauCeti.bijOn_partialSups_avoids_321`: the running maximum is a bijection from the
  `321`-avoiding permutations of `Fin n` onto the order-preserving maps `f` with `i ≤ f i`.
* `TauCeti.bijOn_toDyckWord_avoids_321`: the lattice path is a bijection from the `321`-avoiding
  permutations of `Fin n` onto the Dyck words of semilength `n`.
* `TauCeti.card_avoids_321`: exactly `catalan n` permutations of `Fin n` avoid `321`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.5, pp. 48–49, and
  equation (1.52).
* The definitions and statements follow the file
  `EnumerativeCombinatorics/Permutation/PatternAvoidance.lean` of the Lean library
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa): `prefixMax`, `latticePath`, `bijOn_latticePath` and
  `card_noDecreasingSubseq_three`. The proof that the running maximum determines a `321`-avoiding
  permutation follows `not_lt_of_prefixMax_eq` and `eq_of_prefixMax_eq` there.
-/

public section

open Finset

namespace Equiv.Perm

variable {n : ℕ}

/-! ### Prefix maxima -/

/-- The **prefix maxima** of a permutation `σ` of `Fin n`: `σ.prefixMax i` is `0` for `i = 0`, and
one more than the largest of the first `i` letters `σ 0, …, σ (i - 1)` for `1 ≤ i ≤ n`. In other
words, it is the least number that is larger than each of the first `i` letters. -/
def prefixMax (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  ({j | (j : ℕ) < i} : Finset (Fin n)).sup fun j => (σ j : ℕ) + 1

/-- The prefix maximum of the first `i` letters is at most `k` exactly when these letters are
smaller than `k`. -/
theorem prefixMax_le_iff {σ : Equiv.Perm (Fin n)} {i k : ℕ} :
    σ.prefixMax i ≤ k ↔ ∀ j : Fin n, (j : ℕ) < i → (σ j : ℕ) < k := by
  simp [prefixMax]

/-- The prefix maximum of no letters is `0`. -/
@[simp]
theorem prefixMax_zero (σ : Equiv.Perm (Fin n)) : σ.prefixMax 0 = 0 := by
  simp [prefixMax]

/-- The prefix maximum of the letters up to position `i` is one more than their maximum. -/
@[simp]
theorem prefixMax_val_add_one (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    σ.prefixMax (i + 1) = partialSups σ i + 1 := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [prefixMax_le_iff, Nat.succ_le_iff,
    partialSups_iff_forall (fun x : Fin n => (x : ℕ) < k) (by simp)]
  simp only [Fin.le_def, Nat.lt_succ_iff]

/-- The prefix maxima of a permutation are weakly increasing. -/
theorem prefixMax_mono (σ : Equiv.Perm (Fin n)) : Monotone σ.prefixMax := fun _ _ h =>
  prefixMax_le_iff.2 fun j hj => prefixMax_le_iff.1 le_rfl j (hj.trans_le h)

/-- The first `i` letters of a permutation are distinct, so their prefix maximum is at least `i`. -/
theorem le_prefixMax (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≤ n) : i ≤ σ.prefixMax i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [σ.prefixMax_val_add_one ⟨i, hi⟩]
    exact Nat.succ_le_succ (Fin.le_def.1 (σ.injective.le_partialSups_apply ⟨i, hi⟩))

/-- The prefix maximum of all the letters of a permutation of `Fin n` is `n`. -/
@[simp]
theorem prefixMax_self (σ : Equiv.Perm (Fin n)) : σ.prefixMax n = n :=
  (prefixMax_le_iff.2 fun j _ => (σ j).isLt).antisymm (σ.le_prefixMax le_rfl)

/-! ### The lattice path -/

/-- The Dyck word of the **lattice path** of a permutation `σ` of `Fin n`. Its steps are
`U ^ (m₁ - m₀) D U ^ (m₂ - m₁) D ⋯ U ^ (mₙ - mₙ₋₁) D`, where `mᵢ = σ.prefixMax i`
(`Equiv.Perm.toList_toDyckWord`). -/
def toDyckWord (σ : Equiv.Perm (Fin n)) : DyckWord :=
  ((TauCeti.DyckArea.equivOrderHom n).symm
    ⟨partialSups σ, σ.injective.le_partialSups_apply⟩).toDyckWord.reverse

/-- The lattice path of a permutation of `Fin n` has semilength `n`. -/
@[simp]
theorem semilength_toDyckWord (σ : Equiv.Perm (Fin n)) : σ.toDyckWord.semilength = n := by
  simp [toDyckWord]

/-- The steps of the lattice path of a permutation. -/
theorem toList_toDyckWord (σ : Equiv.Perm (Fin n)) :
    σ.toDyckWord.toList = (List.range n).flatMap fun i =>
      List.replicate (σ.prefixMax (i + 1) - σ.prefixMax i) DyckStep.U ++ [DyckStep.D] := by
  have hrev : (List.range n).reverse = (List.range n).map (n - 1 - ·) := by
    simp [List.range_eq_range', List.reverse_range']
  rw [toDyckWord, DyckWord.toList_reverse,
    TauCeti.DyckArea.toList_toDyckWord_eq_flatMap (f := fun j => σ.prefixMax (n - j) - (n - j)) _
      (fun j => ?_) (by simp)]
  · rw [List.map_flatMap, List.reverse_flatMap, hrev, List.flatMap_map]
    refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    have h₁ := σ.le_prefixMax (i := i + 1) hi
    have h₂ := σ.le_prefixMax hi.le
    have e₁ : n - (n - 1 - i) = i + 1 := by omega
    have e₂ : n - (n - 1 - i + 1) = i := by omega
    have e₃ : σ.prefixMax (i + 1) - (i + 1) + 1 - (σ.prefixMax i - i) =
        σ.prefixMax (i + 1) - σ.prefixMax i := by omega
    simp [e₁, e₂, e₃]
  · rw [TauCeti.DyckArea.equivOrderHom_symm_apply]
    have : n - (j : ℕ) = j.rev + 1 := by rw [Fin.val_rev]; omega
    rw [this, prefixMax_val_add_one, Nat.add_sub_add_right]

end Equiv.Perm

namespace TauCeti

variable {n : ℕ}

/-! ### The bijections -/

/-- A `321`-avoiding permutation is determined by its running maximum. -/
private theorem partialSups_injOn :
    Set.InjOn (fun σ : Equiv.Perm (Fin n) => partialSups σ)
      {σ | ¬σ.ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 3))} := by
  -- At the first position where they differ, neither letter can be the smaller one.
  have key {σ τ : Equiv.Perm (Fin n)}
      (hσ : ¬σ.ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 3)))
      (h : partialSups σ = partialSups τ) {j : Fin n} (hj : ∀ i < j, σ i = τ i) : σ j ≤ τ j := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := σ.surjective (τ j)
    have hjk : j < k := by
      by_contra! hkj
      obtain rfl | hkj := hkj.eq_or_lt
      · exact hlt.ne' hk
      · exact hkj.ne (τ.injective ((hj k hkj).symm.trans hk))
    obtain ⟨i, hi, hmax⟩ := exists_partialSups_eq τ j
    have hle : σ j ≤ τ i := hmax ▸ h ▸ le_partialSups σ j
    obtain rfl | hij := hi.eq_or_lt
    · exact hle.not_gt hlt
    · rw [← hj i hij] at hle
      exact hσ (σ.containsPattern_revPerm_three_iff.2
        ⟨i, j, k, hij, hjk, hk ▸ hlt, hle.lt_of_ne (σ.injective.ne hij.ne')⟩)
  intro σ hσ τ hτ h
  ext1 j
  induction j using WellFoundedLT.induction with
  | ind j ih => exact (key hσ h ih).antisymm (key hτ h.symm fun i hi => (ih i hi).symm)

/-- For an order-preserving map `f` with `i ≤ f i` for every `i`, there is a permutation `σ ≤ f`
that agrees with `f` at the left-to-right maxima of `f` and is increasing on the other positions. -/
private theorem exists_perm_le_eq_on_ltrMaxima (f : Fin n →o Fin n) (hf : ∀ i, i ≤ f i) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, σ i ≤ f i) ∧ (∀ i ∈ ltrMaxima f, σ i = f i) ∧
      StrictMonoOn σ {i | i ∉ ltrMaxima f} := by
  -- Among the permutations below `f`, take one that maximizes a weighted sum of its letters. The
  -- weight of a left-to-right maximum of `f` is larger than all later weights, and the weights of
  -- the other positions increase.
  let c (i : Fin n) : ℤ := if i ∈ ltrMaxima f then 2 * n - i else i
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image ({σ | ∀ i, σ i ≤ f i} : Finset (Equiv.Perm (Fin n)))
    (fun σ => ∑ i, c i * (σ i : ℕ)) ⟨1, by simpa using hf⟩
  replace hσ : ∀ i, σ i ≤ f i := by simpa using hσ
  -- Exchanging two letters does not increase the sum, if the result is still below `f`.
  have hswap {j k : Fin n} (hjk : j < k) (h : σ k ≤ f j) :
      (c j - c k) * ((σ k : ℤ) - (σ j : ℕ)) ≤ 0 := by
    have hle := hmax (σ * Equiv.swap j k) (by
      simp only [mem_filter_univ, Equiv.Perm.mul_apply]
      intro i
      rcases eq_or_ne i j with rfl | hij
      · simpa using h
      rcases eq_or_ne i k with rfl | hik
      · simpa using (hσ j).trans (f.monotone hjk.le)
      · simpa [Equiv.swap_apply_of_ne_of_ne hij hik] using hσ i)
    have hsum := sum_swap_apply_add (fun i l => c i * (σ l : ℕ)) (mem_univ j) (mem_univ k)
    simp only [Equiv.Perm.mul_apply] at hle
    linarith
  refine ⟨σ, hσ, fun j hj => ?_, fun j (hj : j ∉ ltrMaxima f) k
    (hk : k ∉ ltrMaxima f) hjk => ?_⟩
  · obtain ⟨k, hk⟩ := σ.surjective (f j)
    have hjk : j ≤ k := not_lt.1 fun hkj => ((hσ k).trans_lt (mem_ltrMaxima.1 hj k hkj)).ne hk
    obtain rfl | hjk := hjk.eq_or_lt
    · exact hk
    have hc : 0 < c j - c k := by
      simp only [c, hj, ite_true]
      split_ifs <;> omega
    have := nonpos_of_mul_nonpos_right (hswap hjk hk.le) hc
    exact (hσ j).antisymm (Fin.le_def.2 (by rw [← hk]; omega))
  · by_contra! hle
    have hlt : σ k < σ j := hle.lt_of_ne (σ.injective.ne hjk.ne')
    have := hswap hjk (hle.trans (hσ j))
    simp only [c, hj, hk, ite_false] at this
    rw [Fin.lt_def] at hjk hlt
    exact this.not_gt (mul_pos_of_neg_of_neg (by omega) (by omega))

/-- Every order-preserving map `f` with `i ≤ f i` for every `i` is the running maximum of a
`321`-avoiding permutation. -/
private theorem exists_not_containsPattern_partialSups_eq (f : Fin n →o Fin n)
    (hf : ∀ i, i ≤ f i) :
    ∃ σ : Equiv.Perm (Fin n), ¬σ.ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 3)) ∧
      partialSups σ = f := by
  obtain ⟨σ, hσ, hrec, hincr⟩ := exists_perm_le_eq_on_ltrMaxima f hf
  refine ⟨σ, fun h => ?_, OrderHom.ext _ _ (funext fun j => le_antisymm ?_ ?_)⟩
  · obtain ⟨i, j, k, hij, hjk, hkj, hji⟩ := σ.containsPattern_revPerm_three_iff.1 h
    refine (hincr (fun hj => ?_) (fun hk => ?_) hjk).asymm hkj
    · exact (hrec j hj ▸ hji).not_ge ((hσ i).trans (f.monotone hij.le))
    · exact (hrec k hk ▸ hkj).not_ge ((hσ j).trans (f.monotone hjk.le))
  · exact partialSups_le σ j _ fun i hi => (hσ i).trans (f.monotone hi)
  · obtain ⟨i, hi, hij, hfi⟩ := exists_mem_ltrMaxima_eq_partialSups f j
    rw [f.monotone.partialSups_eq] at hfi
    rw [← hfi, ← hrec i hi]
    exact le_partialSups_of_le σ hij

/-- **The running maximum is a bijection** from the `321`-avoiding permutations of `Fin n` onto the
order-preserving maps `f : Fin n → Fin n` with `i ≤ f i` for every `i`. -/
theorem bijOn_partialSups_avoids_321 (n : ℕ) :
    Set.BijOn (fun σ : Equiv.Perm (Fin n) => partialSups σ)
      {σ | ¬σ.ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 3))} {f | ∀ i, i ≤ f i} :=
  ⟨fun σ _ => σ.injective.le_partialSups_apply, partialSups_injOn,
    fun f hf => exists_not_containsPattern_partialSups_eq f hf⟩

/-- **The lattice path is a bijection** from the `321`-avoiding permutations of `Fin n` onto the
Dyck words of semilength `n`. -/
theorem bijOn_toDyckWord_avoids_321 (n : ℕ) :
    Set.BijOn (Equiv.Perm.toDyckWord (n := n))
      {σ | ¬σ.ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 3))} {p | p.semilength = n} := by
  refine ⟨fun σ _ => σ.semilength_toDyckWord, fun σ hσ τ hτ h => ?_, fun p hp => ?_⟩
  · rw [Equiv.Perm.toDyckWord, Equiv.Perm.toDyckWord, DyckWord.reverse_inj, DyckArea.toDyckWord_inj,
      Equiv.apply_eq_iff_eq, Subtype.mk.injEq] at h
    exact (bijOn_partialSups_avoids_321 n).injOn hσ hτ h
  · set f := DyckArea.equivOrderHom n
      (DyckArea.ofDyckWord p.reverse (p.semilength_reverse.trans hp)) with hf
    obtain ⟨σ, hσ, h⟩ := (bijOn_partialSups_avoids_321 n).surjOn f.property
    have h' : (⟨partialSups σ, σ.injective.le_partialSups_apply⟩ :
        {f : Fin n →o Fin n // ∀ i, i ≤ f i}) = f := Subtype.ext h
    exact ⟨σ, hσ, by simp [Equiv.Perm.toDyckWord, h', hf]⟩

/-- **`321`-avoiding permutations are counted by the Catalan numbers.** Exactly `catalan n`
permutations of `Fin n` avoid the pattern `321` (Stanley, *Enumerative Combinatorics* 1, equation
(1.52)). -/
theorem card_avoids_321 (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // ¬σ.ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 3))} =
      catalan n := by
  rw [← card_orderHom_le_apply]
  exact Nat.card_congr (bijOn_partialSups_avoids_321 n).equiv

end TauCeti
