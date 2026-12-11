/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj.Prod
public import TauCeti.RepresentationTheory.Tensor.External
public import TauCeti.RepresentationTheory.CharacterTable.External.Product
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Irreducible.ExternalTensor
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Irreducible representations of product groups

Over an algebraically closed field whose characteristic divides neither group order, every
irreducible representation of a finite product group `G × H` is equivalent to the external tensor
product of the irreducible models `TauCeti.irreducibleRepresentation` in a unique pair of rows of
the character tables of `G` and `H`. The representation being classified may have its carrier in
any universe. The proof combines factorization of the character pairing with the count of
conjugacy classes, using the existing completeness theorem for irreducible families. For
arbitrary monoids, the classification of irreducible representations of a product by external
tensor products is `FDRep.externalTensor_classification`.

The same classification organizes the character table of `G × H`. Its rows correspond to pairs
of rows of the tables of `G` and `H`, the row of `(i, j)` carrying the character
`(g, h) ↦ χᵢ(g) χⱼ(h)`. Its columns correspond to pairs of conjugacy classes. Under these two
relabellings the table of `G × H` is the Kronecker product of the two tables.

Class functions of the two factors combine in the same way: for two characters, their external
product `TauCeti.ClassFunction.externalProduct`, `(g, h) ↦ f(g) f'(h)`, is the character of the
external tensor product.

## Main definitions

* `TauCeti.irreducibleIndexProdEquiv`: the rows of the character table of `G × H` as pairs of
  rows of the tables of `G` and `H`.

## Main results

* `TauCeti.ClassFunction.ofCharacter_externalTensor`: the class function of an external tensor
  product is the external product of the class functions of the factors.
* `Representation.characterPairing_externalTensor`: the character pairing of external tensor
  products is the product of the pairings of the factors.
* `Representation.existsUnique_nonempty_equiv_externalTensor`: every irreducible representation
  of `G × H` is the external tensor product of the irreducible models in a unique pair of rows.
* `TauCeti.irreducibleCharacter_irreducibleIndexProdEquiv_symm` and
  `TauCeti.nonempty_equiv_irreducibleRepresentation_irreducibleIndexProdEquiv_symm`: the row of
  `(i, j)` carries the product character, afforded by the external tensor product of the
  representations in the rows `i` and `j`.
* `TauCeti.characterDegree_irreducibleIndexProdEquiv_symm` and `TauCeti.characterDegree_prod`:
  degrees multiply.
* `TauCeti.irreducibleCharacter_irreducibleIndexProdEquiv_symm_eq_one_iff`: the trivial character
  of `G × H` is the row of the pair of trivial rows.
* `TauCeti.submatrix_characterTable_prod` and `TauCeti.reindex_characterTable_prod`: the
  character table of `G × H` is the Kronecker product of the tables of `G` and `H`.
* `TauCeti.inv_natCard_mul_sum_mul_apply_mem_virtualCharacters`: pairing a virtual character of
  `G × H` in the first variable with an irreducible character of `G` leaves a virtual character
  of `H`.
* `FDRep.exists_character_eq_inv_natCard_mul_sum_mul_apply`: pairing a character of `G × H` in
  the first variable with an irreducible character of `G` leaves a character of `H`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Exercise 2.36, with the
  uniqueness of the factors from Theorem 2.12.
-/

public section

open TauCeti

/-! ### External products of class functions -/

namespace TauCeti.ClassFunction

/-- The class function of an external tensor product of finite-dimensional representations is the
external product of the class functions of the factors. -/
@[simp]
theorem ofCharacter_externalTensor {k G H V W : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k V]
    [FiniteDimensional k W] (ρ : Representation k G V) (σ : Representation k H W) :
    ofCharacter (ρ.externalTensor σ) = externalProduct (ofCharacter ρ) (ofCharacter σ) :=
  Subtype.ext (funext fun p => by simp)

end TauCeti.ClassFunction

namespace Representation

section Pairing

variable {k G H V W V' W' : Type*} [Field k] [Group G] [Group H] [Fintype G] [Fintype H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
  [FiniteDimensional k V] [FiniteDimensional k W]
  [FiniteDimensional k V'] [FiniteDimensional k W']
  (ρ : Representation k G V) (σ : Representation k H W)
  (ρ' : Representation k G V') (σ' : Representation k H W')

/-- The character pairing of external products factors as the product of the two pairings. -/
theorem characterPairing_externalTensor :
    ClassFunction.characterPairing (ClassFunction.ofCharacter (ρ.externalTensor σ))
        (ClassFunction.ofCharacter (ρ'.externalTensor σ')) =
      ClassFunction.characterPairing (ClassFunction.ofCharacter ρ) (ClassFunction.ofCharacter ρ') *
        ClassFunction.characterPairing (ClassFunction.ofCharacter σ)
          (ClassFunction.ofCharacter σ') := by
  simp only [ClassFunction.ofCharacter_externalTensor,
    ClassFunction.characterPairing_externalProduct]

end Pairing

section Classification

variable {k G H : Type*} [Field k] [Group G] [Group H]
  [IsAlgClosed k] [Invertible (Nat.card G : k)] [Invertible (Nat.card H : k)]

/-- External products of native irreducible models are equivalent only for equal index pairs. -/
private theorem eq_of_nonempty_equiv_externalTensor
    {p q : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H))}
    (h : Nonempty (((irreducibleRepresentation k p.1).externalTensor
      (irreducibleRepresentation k p.2)).Equiv
        ((irreducibleRepresentation k q.1).externalTensor (irreducibleRepresentation k q.2)))) :
    p = q := by
  obtain ⟨hG, hH⟩ := (nonempty_equiv_externalTensor_iff _ _ _ _).mp h
  exact Prod.ext
    ((TauCeti.Representation.nonempty_equiv_iff_eq _
      (pairwise_isEmpty_equiv_irreducibleRepresentation k)).mp hG)
    ((TauCeti.Representation.nonempty_equiv_iff_eq _
      (pairwise_isEmpty_equiv_irreducibleRepresentation k)).mp hH)

/-- Every irreducible of a product group is an external product of a unique pair of native
irreducible models. No restriction is imposed on the universe of its carrier. -/
theorem existsUnique_nonempty_equiv_externalTensor {U : Type*} [AddCommGroup U] [Module k U]
    (τ : Representation k (G × H) U) [τ.IsIrreducible] :
    ∃! p : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H)),
      Nonempty (τ.Equiv ((irreducibleRepresentation k p.1).externalTensor
        (irreducibleRepresentation k p.2))) := by
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card H : k))
  let R := fun p : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H)) =>
    (irreducibleRepresentation k p.1).externalTensor (irreducibleRepresentation k p.2)
  have : ∀ p, (R p).IsIrreducible := fun p =>
    isIrreducible_externalTensor _ _ inferInstance inferInstance
  have hinj : ∀ p q, Nonempty ((R p).Equiv (R q)) → p = q := fun _ _ =>
    eq_of_nonempty_equiv_externalTensor
  have hind : Pairwise fun p q => IsEmpty ((R p).Equiv (R q)) :=
    fun p q hpq => not_nonempty_iff.mp (fun h => hpq (hinj p q h))
  have hcard : Nat.card (Fin (Nat.card (ConjClasses G)) ×
      Fin (Nat.card (ConjClasses H))) = Nat.card (ConjClasses (G × H)) := by
    simp [ConjClasses.natCard_prod]
  let _ : Invertible (Nat.card (G × H) : k) := invertibleOfNonzero <| by
    rw [Nat.card_prod, Nat.cast_mul]
    exact mul_ne_zero (Invertible.ne_zero _) (Invertible.ne_zero _)
  obtain ⟨p, hp⟩ := ClassFunction.exists_nonempty_equiv R hind hcard τ
  refine ⟨p, hp, fun q hq => ?_⟩
  exact hinj q p ⟨hq.some.symm.trans hp.some⟩

end Classification

end Representation

namespace TauCeti

/-! ### The character table of a product group -/

section ProductTable

open scoped Kronecker

variable (k : Type*) {G H : Type*} [Field k] [Group G] [Group H]
  [IsAlgClosed k] [Invertible (Nat.card G : k)] [Invertible (Nat.card H : k)]

/-- The product of the `i`-th irreducible character of `G` and the `j`-th one of `H` is an
irreducible character of `G × H`, that of the external tensor product. -/
private theorem mul_irreducibleCharacter_mem (i : Fin (Nat.card (ConjClasses G)))
    (j : Fin (Nat.card (ConjClasses H))) :
    (fun x : G × H => irreducibleCharacter k i x.1 * irreducibleCharacter k j x.2) ∈
      irreducibleCharacters k (G × H) := by
  have := Representation.isIrreducible_externalTensor (irreducibleRepresentation k i)
    (irreducibleRepresentation k j) inferInstance inferInstance
  have hchar : ((irreducibleRepresentation k i).externalTensor
      (irreducibleRepresentation k j)).character =
        fun x : G × H => irreducibleCharacter k i x.1 * irreducibleCharacter k j x.2 :=
    funext fun x => by simp
  exact hchar ▸ character_mem_irreducibleCharacters _

variable [Invertible (Nat.card (G × H) : k)]

/-- The product characters of distinct pairs of indices are distinct. -/
private theorem injective_mul_irreducibleCharacter :
    Function.Injective fun p : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H)) =>
      fun x : G × H => irreducibleCharacter k p.1 x.1 * irreducibleCharacter k p.2 x.2 := by
  intro p q hpq
  let R := fun p : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H)) =>
    (irreducibleRepresentation k p.1).externalTensor (irreducibleRepresentation k p.2)
  have hR : ∀ p, (R p).IsIrreducible := fun p =>
    Representation.isIrreducible_externalTensor _ _ inferInstance inferInstance
  have := hR p
  have := hR q
  have hchar : (R q).character = (R p).character := funext fun x => by
    simpa [R] using (congrFun hpq x).symm
  exact Representation.eq_of_nonempty_equiv_externalTensor
    (Representation.nonempty_equiv_of_character_eq_of_isIrreducible (R q) (R p) hchar)

variable (G H)

/-- **The rows of the character table of `G × H` are the pairs of rows of the two tables.** The
row of the pair `(i, j)` is the irreducible character `(g, h) ↦ χᵢ(g) χⱼ(h)` of the external
tensor product of the `i`-th irreducible of `G` and the `j`-th irreducible of `H`
(`TauCeti.irreducibleCharacter_irreducibleIndexProdEquiv_symm`). -/
noncomputable def irreducibleIndexProdEquiv :
    Fin (Nat.card (ConjClasses (G × H))) ≃
      Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H)) :=
  (Equiv.ofBijective
    (fun p => (finEquivIrreducibleCharacters k (G × H)).symm
      ⟨_, mul_irreducibleCharacter_mem k p.1 p.2⟩)
    ((Nat.bijective_iff_injective_and_card _).2
      ⟨fun p q hpq => injective_mul_irreducibleCharacter k
          (congrArg Subtype.val ((finEquivIrreducibleCharacters k (G × H)).symm.injective hpq)),
        by simp [ConjClasses.natCard_prod]⟩)).symm

variable {G H}

/-- The irreducible character in the row of the pair `(i, j)` is the product of the `i`-th
irreducible character of `G` and the `j`-th one of `H`. -/
@[simp]
theorem irreducibleCharacter_irreducibleIndexProdEquiv_symm
    (q : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H))) (x : G × H) :
    irreducibleCharacter k ((irreducibleIndexProdEquiv k G H).symm q) x =
      irreducibleCharacter k q.1 x.1 * irreducibleCharacter k q.2 x.2 := by
  simp [irreducibleIndexProdEquiv, ← coe_finEquivIrreducibleCharacters_apply]

/-- Every irreducible character of `G × H` is the product of the irreducible characters of `G`
and `H` in the rows of its pair of indices. -/
theorem irreducibleCharacter_prod_apply (p : Fin (Nat.card (ConjClasses (G × H)))) (x : G × H) :
    irreducibleCharacter k p x = irreducibleCharacter k (irreducibleIndexProdEquiv k G H p).1 x.1 *
      irreducibleCharacter k (irreducibleIndexProdEquiv k G H p).2 x.2 := by
  rw [← irreducibleCharacter_irreducibleIndexProdEquiv_symm, Equiv.symm_apply_apply]

/-- The pair of indices of a row of the character table of `G × H` is characterized by its
character. -/
theorem irreducibleIndexProdEquiv_eq_iff (p : Fin (Nat.card (ConjClasses (G × H))))
    (q : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H))) :
    irreducibleIndexProdEquiv k G H p = q ↔
      irreducibleCharacter k p =
        fun x : G × H => irreducibleCharacter k q.1 x.1 * irreducibleCharacter k q.2 x.2 := by
  rw [← Equiv.eq_symm_apply, ← (irreducibleCharacter_injective k).eq_iff]
  exact Eq.congr_right (funext fun x => irreducibleCharacter_irreducibleIndexProdEquiv_symm k _ x)

/-- **The representation in the row of the pair `(i, j)` is the external tensor product** of the
representations in the rows `i` and `j`, up to equivalence. -/
theorem nonempty_equiv_irreducibleRepresentation_irreducibleIndexProdEquiv_symm
    (q : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H))) :
    Nonempty ((irreducibleRepresentation k ((irreducibleIndexProdEquiv k G H).symm q)).Equiv
      ((irreducibleRepresentation k q.1).externalTensor (irreducibleRepresentation k q.2))) := by
  have := Representation.isIrreducible_externalTensor (irreducibleRepresentation k q.1)
    (irreducibleRepresentation k q.2) inferInstance inferInstance
  refine Representation.nonempty_equiv_of_character_eq_of_isIrreducible _ _ (funext fun x => ?_)
  simp

/-- The pair of indices of a row of the character table of `G × H` is the unique pair whose
external tensor product is equivalent to the representation in that row. -/
theorem irreducibleIndexProdEquiv_eq_iff_nonempty_equiv
    (p : Fin (Nat.card (ConjClasses (G × H))))
    (q : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H))) :
    irreducibleIndexProdEquiv k G H p = q ↔
      Nonempty ((irreducibleRepresentation k p).Equiv
        ((irreducibleRepresentation k q.1).externalTensor (irreducibleRepresentation k q.2))) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => (irreducibleIndexProdEquiv_eq_iff k p q).2 ?_⟩
  · rw [← (irreducibleIndexProdEquiv k G H).symm_apply_apply p, h]
    exact nonempty_equiv_irreducibleRepresentation_irreducibleIndexProdEquiv_symm k q
  · rw [← character_irreducibleRepresentation, Representation.char_iso e]
    exact funext fun x => by simp

/-- Every representation in a row of the character table of `G × H` is equivalent to the external
tensor product of the representations of `G` and `H` in the rows of its pair of indices. -/
theorem nonempty_equiv_irreducibleRepresentation_prod (p : Fin (Nat.card (ConjClasses (G × H)))) :
    Nonempty ((irreducibleRepresentation k p).Equiv
      ((irreducibleRepresentation k (irreducibleIndexProdEquiv k G H p).1).externalTensor
        (irreducibleRepresentation k (irreducibleIndexProdEquiv k G H p).2))) :=
  (irreducibleIndexProdEquiv_eq_iff_nonempty_equiv k p _).1 rfl

/-- **Degrees multiply**: the degree in the row of the pair `(i, j)` is the product of the degrees
in the rows `i` and `j`. -/
@[simp]
theorem characterDegree_irreducibleIndexProdEquiv_symm
    (q : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H))) :
    characterDegree k ((irreducibleIndexProdEquiv k G H).symm q) =
      characterDegree k q.1 * characterDegree k q.2 := by
  obtain ⟨e⟩ := nonempty_equiv_irreducibleRepresentation_irreducibleIndexProdEquiv_symm k q
  simpa using e.toLinearEquiv.finrank_eq

/-- Every degree of `G × H` is the product of the degrees of `G` and `H` in the rows of its pair
of indices. -/
theorem characterDegree_prod (p : Fin (Nat.card (ConjClasses (G × H)))) :
    characterDegree k p = characterDegree k (irreducibleIndexProdEquiv k G H p).1 *
      characterDegree k (irreducibleIndexProdEquiv k G H p).2 := by
  rw [← characterDegree_irreducibleIndexProdEquiv_symm, Equiv.symm_apply_apply]

/-- **The trivial character of `G × H` sits in the row of the pair of trivial rows**: the row of
`(i, j)` is the trivial character exactly when the rows `i` and `j` are. -/
@[simp]
theorem irreducibleCharacter_irreducibleIndexProdEquiv_symm_eq_one_iff
    (q : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H))) :
    irreducibleCharacter k ((irreducibleIndexProdEquiv k G H).symm q) = (fun _ => 1) ↔
      irreducibleCharacter k q.1 = (fun _ => 1) ∧ irreducibleCharacter k q.2 = (fun _ => 1) := by
  obtain ⟨i, j⟩ := q
  obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq_one k G
  obtain ⟨j₀, hj₀⟩ := exists_irreducibleCharacter_eq_one k H
  have h₀ : irreducibleCharacter k ((irreducibleIndexProdEquiv k G H).symm (i₀, j₀)) =
      fun _ => 1 := funext fun x => by simp [hi₀, hj₀]
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ((irreducibleIndexProdEquiv k G H).symm.injective
      (irreducibleCharacter_injective k (h.trans h₀.symm)))
    exact ⟨hi₀, hj₀⟩
  · rintro ⟨hi, hj⟩
    exact funext fun x => by simp [hi, hj]

/-- A row of the character table of `G × H` is the trivial character exactly when the rows of
its pair of indices are. -/
theorem irreducibleCharacter_prod_eq_one_iff (p : Fin (Nat.card (ConjClasses (G × H)))) :
    irreducibleCharacter k p = (fun _ => 1) ↔
      irreducibleCharacter k (irreducibleIndexProdEquiv k G H p).1 = (fun _ => 1) ∧
        irreducibleCharacter k (irreducibleIndexProdEquiv k G H p).2 = (fun _ => 1) := by
  rw [← irreducibleCharacter_irreducibleIndexProdEquiv_symm_eq_one_iff, Equiv.symm_apply_apply]

/-- The entry of the character table of `G × H` in the row of the pair `(i, j)` and the column of
the pair of classes `(C, D)` is the product of the corresponding entries of the two tables. -/
@[simp]
theorem characterTable_irreducibleIndexProdEquiv_symm_prodEquiv_symm
    (q : Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H)))
    (K : ConjClasses G × ConjClasses H) :
    characterTable k (G × H) ((irreducibleIndexProdEquiv k G H).symm q)
        ((ConjClasses.prodEquiv G H).symm K) =
      characterTable k G q.1 K.1 * characterTable k H q.2 K.2 := by
  obtain ⟨C, D⟩ := K
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective D
  simp

/-- Every entry of the character table of `G × H` is the product of the entries of the tables of
`G` and `H` in the rows of its pair of indices and the columns of its pair of classes. -/
theorem characterTable_prod_apply (p : Fin (Nat.card (ConjClasses (G × H))))
    (C : ConjClasses (G × H)) :
    characterTable k (G × H) p C =
      characterTable k G (irreducibleIndexProdEquiv k G H p).1 (ConjClasses.prodEquiv G H C).1 *
        characterTable k H (irreducibleIndexProdEquiv k G H p).2
          (ConjClasses.prodEquiv G H C).2 := by
  rw [← characterTable_irreducibleIndexProdEquiv_symm_prodEquiv_symm, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

variable (G H)

/-- The character table of `G × H`, with its rows and columns relabelled by pairs of rows and
pairs of conjugacy classes, is the Kronecker product of the tables of `G` and `H`. -/
@[simp]
theorem submatrix_characterTable_prod :
    (characterTable k (G × H)).submatrix (irreducibleIndexProdEquiv k G H).symm
        (ConjClasses.prodEquiv G H).symm =
      characterTable k G ⊗ₖ characterTable k H := by
  ext ⟨i, j⟩ ⟨C, D⟩
  simp

/-- **The character table of `G × H` is the Kronecker product of the tables of `G` and `H`**,
once its rows are indexed by pairs of rows (`TauCeti.irreducibleIndexProdEquiv`) and its columns
by pairs of conjugacy classes (`ConjClasses.prodEquiv`). -/
theorem reindex_characterTable_prod :
    Matrix.reindex (irreducibleIndexProdEquiv k G H) (ConjClasses.prodEquiv G H)
        (characterTable k (G × H)) =
      characterTable k G ⊗ₖ characterTable k H := by
  simp

end ProductTable

/-! ### Pairing in one variable -/

section PartialPairing

variable {k G H : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Group H] [Fintype G]
  [Finite H]

open scoped Classical in
/-- Pairing an irreducible character `χ × μ` of `G × H` in the first variable with an irreducible
character `β` of `G` gives `μ` when `χ = β` and `0` otherwise. -/
private theorem inv_natCard_mul_sum_mul_irreducibleCharacter_apply
    (i : Fin (Nat.card (ConjClasses G))) (p : Fin (Nat.card (ConjClasses (G × H)))) :
    (fun h => (Nat.card G : k)⁻¹ * ∑ g, irreducibleCharacter k i g *
        irreducibleCharacter k p (g⁻¹, h)) =
      if irreducibleCharacter k i = irreducibleCharacter k (irreducibleIndexProdEquiv k G H p).1
      then irreducibleCharacter k (irreducibleIndexProdEquiv k G H p).2 else 0 := by
  funext h
  have hsum := sum_mul_inv_of_mem_irreducibleCharacters (irreducibleCharacter_mem k i)
    (irreducibleCharacter_mem k (irreducibleIndexProdEquiv k G H p).1)
  simp only [irreducibleCharacter_prod_apply] at hsum ⊢
  rw [Finset.sum_congr rfl fun g _ => (mul_assoc _ _ _).symm, ← Finset.sum_mul, hsum]
  split_ifs <;> simp

/-- **Pairing in the first variable preserves virtual characters.** For a virtual character `Φ` of
`G × H` and an irreducible character `β` of `G`, the function
`h ↦ |G|⁻¹ ∑ g, β g Φ (g⁻¹, h)`, the character pairing of `β` with `Φ (·, h)`, is a virtual
character of `H`. For a genuine character `Φ` it is a genuine character, by
`FDRep.exists_character_eq_inv_natCard_mul_sum_mul_apply`. -/
theorem inv_natCard_mul_sum_mul_apply_mem_virtualCharacters {Φ : G × H → k}
    (hΦ : Φ ∈ virtualCharacters k (G × H)) {β : G → k} (hβ : β ∈ irreducibleCharacters k G) :
    (fun h => (Nat.card G : k)⁻¹ * ∑ g, β g * Φ (g⁻¹, h)) ∈ virtualCharacters k H := by
  classical
  let _ : Invertible (Nat.card H : k) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  let _ : Invertible (Nat.card (G × H) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  -- The pairing with `β` in the first variable is additive in `Φ`.
  let L : (G × H → k) →+ (H → k) :=
    { toFun := fun Φ h => (Nat.card G : k)⁻¹ * ∑ g, β g * Φ (g⁻¹, h)
      map_zero' := funext fun h => by simp
      map_add' := fun Φ Ψ => funext fun h => by
        simp [mul_add, Finset.sum_add_distrib] }
  suffices hle : virtualCharacters k (G × H) ≤ (virtualCharacters k H).comap L from
    AddSubgroup.mem_comap.1 (hle hΦ)
  rw [virtualCharacters_eq_closure_irreducibleCharacters, AddSubgroup.closure_le]
  intro _ hΨ
  obtain ⟨p, rfl⟩ := exists_irreducibleCharacter_eq k hΨ
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq k hβ
  -- On the product character `χ × μ`, the pairing is `μ` when `χ = β` and `0` otherwise.
  rw [SetLike.mem_coe, AddSubgroup.mem_comap]
  simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [inv_natCard_mul_sum_mul_irreducibleCharacter_apply i p]
  split_ifs
  · exact irreducibleCharacter_mem_virtualCharacters _
  · exact zero_mem _

/-- **Pairing in the first variable preserves characters.** For a representation `V` of `G × H`
and an irreducible character `β` of `G`, the function `h ↦ |G|⁻¹ ∑ g, β g χ_V (g⁻¹, h)` is the
character of a representation of `H` (mathematically, of the multiplicity space of `β` in `V`). -/
theorem _root_.FDRep.exists_character_eq_inv_natCard_mul_sum_mul_apply (V : FDRep k (G × H))
    {β : G → k} (hβ : β ∈ irreducibleCharacters k G) :
    ∃ W : FDRep k H,
      W.character = fun h => (Nat.card G : k)⁻¹ * ∑ g, β g * V.character (g⁻¹, h) := by
  classical
  let _ : Invertible (Nat.card (G × H) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq k hβ
  -- Expand `χ_V` over the irreducible characters `χ × μ` of `G × H`, with natural coefficients;
  -- pairing with `β` keeps the terms with `χ = β`, each contributing its multiplicity times `μ`.
  set q := irreducibleIndexProdEquiv k G H
  let n p := Module.finrank k
    (Representation.IntertwiningMap V.ρ (irreducibleRepresentation k p))
  obtain ⟨W, hW⟩ := FDRep.exists_character_eq_sum_nsmul
    {p | irreducibleCharacter k i = irreducibleCharacter k (q p).1}
    (fun p => FDRep.of (irreducibleRepresentation k (q p).2)) n
  refine ⟨W, hW.trans (funext fun h => ?_)⟩
  rw [character_eq_sum_nsmul_irreducibleCharacter V, Finset.sum_filter]
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := congrFun (inv_natCard_mul_sum_mul_irreducibleCharacter_apply (k := k) i p) h
  have hg (g : G) : (Nat.card G : k)⁻¹ * (irreducibleCharacter k i g *
      ((n p : k) * irreducibleCharacter k p (g⁻¹, h))) = (n p : k) * ((Nat.card G : k)⁻¹ *
      (irreducibleCharacter k i g * irreducibleCharacter k p (g⁻¹, h))) := by ring
  rw [Finset.sum_congr rfl fun g _ => hg g, ← Finset.mul_sum, ← Finset.mul_sum, hp]
  split_ifs <;> simp [q, character_irreducibleRepresentation]

end PartialPairing

end TauCeti
