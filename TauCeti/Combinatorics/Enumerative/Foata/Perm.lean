/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Combinatorics.Enumerative.Foata.Basic
import TauCeti.Data.List.Pairwise
import TauCeti.GroupTheory.Perm.List
import TauCeti.GroupTheory.Perm.Poincare

/-!
# Foata's bijection of the symmetric group

A permutation `σ` of `Fin n` is read as the word `σ 0, …, σ (n - 1)`. The Foata map on words,
`List.foata`, rearranges the letters of a word, so it sends permutations to permutations, and it is
a bijection `φ` of the symmetric group. The number of inversions of `φ(σ)` is the major index of
`σ`, so the two statistics have the same distribution, whose generating function is the
`q`-factorial.

The map also preserves the descent set of the inverse permutation. Indeed `i` is a descent of `σ⁻¹`
when `i + 1` stands to the left of `i` in the word of `σ`, and the Foata map keeps the order of two
letters with no letter between them. Hence `φ` preserves the inverse major index
`imaj(σ) = maj(σ⁻¹)`, and each of the pairs `(maj, imaj)`, `(inv, imaj)` and `(inv, maj)` has a
symmetric joint distribution.

## Main definitions

* `Equiv.Perm.foataBijection`: Foata's bijection of the permutations of `Fin n`.

## Main results

* `Equiv.Perm.card_univ_inversions_foataBijection`: `inv(φ(σ)) = maj(σ)`.
* `Equiv.Perm.descentSet_inv_foataBijection`: `φ(σ)⁻¹` and `σ⁻¹` have the same descent set.
* `TauCeti.sum_pow_maj_descentSet`: `∑ q ^ maj(σ)`, over the permutations `σ` of `Fin n`, is
  `[n]_q!`.
* `TauCeti.card_filter_maj_imaj_comm`, `TauCeti.card_filter_inversions_imaj_comm`,
  `TauCeti.card_filter_inversions_maj_comm`: the pairs `(maj, imaj)`, `(inv, imaj)` and
  `(inv, maj)` have symmetric joint distributions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Proposition 1.4.6, Theorem
  1.4.8 and Corollary 1.4.9.
* D. Foata, *On the Netto inversion number of a sequence*, Proc. Amer. Math. Soc. 19 (1968),
  236–240.
* The statements and the plan of the proofs follow `maj_eq_numInversions_foataWord`,
  `exists_equiv_foataWord`, `sum_X_pow_maj`, `pair_sublist_iff`, `pair_sublist_filter_iff`,
  `invDescentSet_foata`, `hasSymmJointDistrib_maj_imaj`, `hasSymmJointDistrib_numInversions_imaj`
  and `hasSymmJointDistrib_numInversions_maj`
  (`EnumerativeCombinatorics/Permutation/MajorIndex.lean`) of AxiomMath/EnumerativeCombinatorics by
  Colin Defant (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa.
-/

public section

open Finset

namespace Equiv.Perm

open TauCeti

variable {n : ℕ}

/-- **Foata's bijection** of the symmetric group: it sends a permutation `σ` of `Fin n` to the
permutation whose word is the image of the word of `σ` under the Foata map `List.foata`. -/
noncomputable def foataBijection (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) :=
  (permutationWordEquiv n).trans <|
    ((Equiv.ofBijective _ List.foata_bijective).subtypeEquiv fun w ↦
      (List.foata_perm w).congr_left _ |>.symm).trans (permutationWordEquiv n).symm

/-- The word of the image of `σ` under Foata's bijection is the image of the word of `σ` under the
Foata map. -/
@[simp]
theorem ofFn_foataBijection (σ : Perm (Fin n)) :
    List.ofFn (foataBijection n σ) = (List.ofFn σ).foata := by
  rw [← permutationWordEquiv_apply_coe, foataBijection]
  simp

/-- The `i`-th letter of the image of `σ` under Foata's bijection is the `i`-th letter of the image
of the word of `σ` under the Foata map. -/
theorem foataBijection_apply (σ : Perm (Fin n)) (i : Fin n) :
    foataBijection n σ i = (List.ofFn σ).foata[i]'(by simp) := by
  simp [← ofFn_foataBijection]

/-- The Foata map sends the word of the preimage of `τ` under Foata's bijection to the word of
`τ`. -/
@[simp]
theorem foata_ofFn_foataBijection_symm (τ : Perm (Fin n)) :
    (List.ofFn ((foataBijection n).symm τ)).foata = List.ofFn τ := by
  rw [← ofFn_foataBijection, Equiv.apply_symm_apply]

/-- **Foata's theorem** for permutations: the number of inversions of the image of `σ` under Foata's
bijection is the major index of `σ`. -/
@[simp]
theorem card_univ_inversions_foataBijection (σ : Perm (Fin n)) :
    #(univ.inversions (foataBijection n σ)) = maj (descentSet σ) := by
  rw [← List.card_univ_inversions_get_ofFn, ofFn_foataBijection,
    List.card_univ_inversions_get_foata, List.descentSet_get_ofFn]

/-- **Foata's bijection preserves the descent set of the inverse permutation.** -/
theorem descentSet_inv_foataBijection (σ : Perm (Fin n)) :
    descentSet ⇑(foataBijection n σ)⁻¹ = descentSet ⇑σ⁻¹ := by
  -- The letter `x` stands to the left of `y` in the word of `τ` when `τ⁻¹ x < τ⁻¹ y`.
  have hleft (τ : Perm (Fin n)) (x y : Fin n) :
      τ⁻¹ x < τ⁻¹ y ↔ [x, y].Sublist (List.ofFn τ) := by
    simpa using ((List.nodup_ofFn.2 τ.injective).pair_sublist_getElem_iff
      (i := τ⁻¹ x) (j := τ⁻¹ y) (by simp) (by simp)).symm
  ext i
  simp only [mem_descentSet, hleft, ofFn_foataBijection]
  refine exists_congr fun h ↦ ?_
  -- No letter lies strictly between `i` and `i + 1`, so the Foata map keeps the order of the two.
  let q : Fin n → Bool := fun x ↦ x = ⟨i, by omega⟩ ∨ x = ⟨i + 1, h⟩
  have hq (l : List (Fin n)) : [⟨i + 1, h⟩, ⟨i, by omega⟩].Sublist (l.filter q) ↔
      [⟨i + 1, h⟩, ⟨i, by omega⟩].Sublist l :=
    ⟨fun hs ↦ hs.trans List.filter_sublist, fun hs ↦ by simpa [q] using hs.filter q⟩
  rw [← hq, List.filter_foata (List.nodup_ofFn.2 σ.injective), hq]
  simp only [q, decide_eq_true_eq]
  rintro x - y - z - (rfl | rfl) (rfl | rfl) ⟨hxz, hzy⟩ <;>
    simp only [Fin.lt_def] at hxz hzy <;> omega

/-- Foata's bijection preserves the inverse major index. -/
@[simp]
theorem imaj_foataBijection (σ : Perm (Fin n)) : (foataBijection n σ).imaj = σ.imaj := by
  rw [imaj_def, imaj_def, descentSet_inv_foataBijection]

end Equiv.Perm

namespace TauCeti

open Equiv.Perm

/-- **The generating function of the major index** over the permutations of `Fin n` is the
`q`-factorial `[n]_q!` (MacMahon). -/
theorem sum_pow_maj_descentSet {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), q ^ maj (descentSet σ) = qFactorial q n := by
  rw [qFactorial_eq_prod_Icc, ← sum_pow_permCoxeterSystem_length,
    ← (foataBijection n).sum_comp fun σ ↦ q ^ (permCoxeterSystem n).length σ]
  simp [permCoxeterSystem_length_eq_card_inversion, ← inversions_univ]

/-- **The major index and the inverse major index have a symmetric joint distribution**: as many
permutations of `Fin n` have `maj = j` and `imaj = k` as have `maj = k` and `imaj = j`. -/
theorem card_filter_maj_imaj_comm (n j k : ℕ) :
    #{σ : Equiv.Perm (Fin n) | maj (descentSet σ) = j ∧ σ.imaj = k} =
      #{σ : Equiv.Perm (Fin n) | maj (descentSet σ) = k ∧ σ.imaj = j} :=
  card_equiv (Equiv.inv _) fun σ ↦ by simp [imaj_def, and_comm]

/-- **The number of inversions and the inverse major index have a symmetric joint distribution**: as
many permutations of `Fin n` have `inv = j` and `imaj = k` as have `inv = k` and `imaj = j`. -/
theorem card_filter_inversions_imaj_comm (n j k : ℕ) :
    #{σ : Equiv.Perm (Fin n) | #(univ.inversions σ) = j ∧ σ.imaj = k} =
      #{σ : Equiv.Perm (Fin n) | #(univ.inversions σ) = k ∧ σ.imaj = j} := by
  -- Foata's bijection turns `(maj, imaj)` into `(inv, imaj)`.
  have h (j k : ℕ) : #{σ : Equiv.Perm (Fin n) | maj (descentSet σ) = j ∧ σ.imaj = k} =
      #{σ : Equiv.Perm (Fin n) | #(univ.inversions σ) = j ∧ σ.imaj = k} :=
    card_equiv (foataBijection n) fun σ ↦ by simp
  rw [← h, ← h, card_filter_maj_imaj_comm]

/-- **The number of inversions and the major index have a symmetric joint distribution**: as many
permutations of `Fin n` have `inv = j` and `maj = k` as have `inv = k` and `maj = j`. -/
theorem card_filter_inversions_maj_comm (n j k : ℕ) :
    #{σ : Equiv.Perm (Fin n) | #(univ.inversions σ) = j ∧ maj (descentSet σ) = k} =
      #{σ : Equiv.Perm (Fin n) | #(univ.inversions σ) = k ∧ maj (descentSet σ) = j} := by
  -- `σ` and `σ⁻¹` have as many inversions, so inversion turns `(inv, imaj)` into `(inv, maj)`.
  have hinv (σ : Equiv.Perm (Fin n)) : #(univ.inversions ⇑σ⁻¹) = #(univ.inversions σ) := by
    simpa using card_inversions_map_symm σ univ
  have h (j k : ℕ) : #{σ : Equiv.Perm (Fin n) | #(univ.inversions σ) = j ∧ σ.imaj = k} =
      #{σ : Equiv.Perm (Fin n) | #(univ.inversions σ) = j ∧ maj (descentSet σ) = k} :=
    card_equiv (Equiv.inv _) fun σ ↦ by
      simp only [mem_filter_univ, Equiv.inv_apply, hinv, imaj_def]
  rw [← h, ← h, card_filter_inversions_imaj_comm]

end TauCeti
