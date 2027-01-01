/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.EigenvectorSearch
public import TauCeti.RepresentationTheory.CharacterTable.Specification

/-!
# Exact certificates for character tables

This file gives a coefficient-independent certificate for the exact stage of the
Burnside--Dixon--Schneider character-table algorithm.  A numbered central-character table and
ordinary table over a commutative ring with a chosen conjugation are certified by division-free
identities: normalized common eigenrows, positive degrees of the right total size,
central-to-ordinary conversion, and Hermitian row orthogonality.

The certificate is executable whenever equality in the coefficient ring is decidable.  Its
soundness theorem is stated for a ring homomorphism to `ℂ` that preserves `star`; consequently the
same proof serves both the integer-valued stage and the exact cyclotomic stage.

## Main definitions

* `TauCeti.ClassData.IsExactCharacterTableSpec`: an exact numbered certificate over a
  commutative ring with a chosen conjugation operation.
* `TauCeti.ClassData.exactCharacterTableChecker`: its executable Boolean checker.

## Main result

* `TauCeti.ClassData.IsExactCharacterTableSpec.isCharacterTableSpec`: a certified exact table
  maps to the complex character-table specification under any star-preserving ring homomorphism.
* `TauCeti.ClassData.IsExactCharacterTableSpec.sum_characterDegree_eq_sum_degree`: its supplied
  degree vector sums to the character degrees of the group.
* `TauCeti.ClassData.IsExactCharacterTableSpec.exists_equiv_characterTable`: the rows of the
  character table, numbered along a certified exact table, with their values and degrees.
* `TauCeti.ClassData.IsExactCharacterTableSpec.irreducibleCharacters_eq_range`: the irreducible
  characters are the mapped rows of a certified exact table, read through the class numbering.
* `TauCeti.ClassData.IsExactCharacterTableSpec.exists_simple_fdRep` and
  `TauCeti.ClassData.IsExactCharacterTableSpec.existsUnique_character_eq`: every row of a certified
  exact table is the character of a simple object of `FDRep ℂ G`, and every simple object has
  exactly one row.
* `TauCeti.ClassData.IsExactCharacterTableSpec.finrank_eq_degree`: a representation whose character
  is a row has the supplied degree of that row as its dimension.
* `TauCeti.ClassData.IsExactCharacterTableSpec.map_central_injective`: central rows remain
  distinct under maps to rings without zero divisors in which the group order is nonzero.

The certificate follows J. D. Dixon, *High speed computation of group characters*, Numer. Math.
10 (1967), 446--450, and G. Schneider, *Dixon's character table algorithm revisited*, J. Symbolic
Comput. 9 (1990), 601--606.
-/

public section

namespace TauCeti

open Matrix

namespace ClassData

universe u v

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
variable (d : ClassData G)
variable {R : Type v} [CommRing R]

/-- **An exact certificate for a numbered character table over a commutative ring.**

`omega` is the central-character table, `table` is the ordinary table, and `degree` gives their
common row indexing of the character degrees.  The `conj` argument is the exact operation that
maps to complex conjugation: it specializes to the identity over `ℤ` and to exact cyclotomic
conjugation over a cyclotomic coefficient ring. -/
structure IsExactCharacterTableSpec
    (conj : R → R)
    (omega table : Matrix (Fin d.numClasses) (Fin d.numClasses) R)
    (degree : Fin d.numClasses → ℕ) : Prop where
  /-- Every central-character row is normalized at the identity class. -/
  central_one : ∀ i, omega i (d.index 1) = 1
  /-- Every central-character row is a common left eigenrow of the class-multiplication matrices. -/
  central_eigen : ∀ i, d.IsModularEigenrow (omega i)
  /-- Character degrees are positive. -/
  degree_pos : ∀ i, 0 < degree i
  /-- Character degrees divide the group order. -/
  degree_dvd : ∀ i, degree i ∣ Fintype.card G
  /-- The squares of the character degrees sum to the group order. -/
  sum_degree_sq : ∑ i, degree i ^ 2 = Fintype.card G
  /-- Division-free conversion from the central table to the ordinary table. -/
  degree_mul_central : ∀ i j,
    (degree i : R) * omega i j = (d.classFinset j).card * table i j
  /-- Class-size weighted Hermitian row orthogonality for the ordinary table. -/
  row_orthogonal : ∀ i j,
    ∑ k, (d.classFinset k).card * table i k * conj (table j k) =
      if i = j then (Fintype.card G : R) else 0

/-- The exact certificate is decidable when equality in the coefficient ring is decidable. -/
instance instDecidableIsExactCharacterTableSpec [DecidableEq R]
    (conj : R → R)
    (omega table : Matrix (Fin d.numClasses) (Fin d.numClasses) R)
    (degree : Fin d.numClasses → ℕ) :
    Decidable (d.IsExactCharacterTableSpec conj omega table degree) :=
  decidable_of_iff
    ((∀ i, omega i (d.index 1) = 1) ∧
      (∀ i a b, ∑ k, (d.structureConstant a b k : R) * omega i k =
        omega i a * omega i b) ∧
      (∀ i, 0 < degree i) ∧
      (∀ i, degree i ∣ Fintype.card G) ∧
      (∑ i, degree i ^ 2 = Fintype.card G) ∧
      (∀ i j, (degree i : R) * omega i j = (d.classFinset j).card * table i j) ∧
      (∀ i j, ∑ k, (d.classFinset k).card * table i k * conj (table j k) =
        if i = j then (Fintype.card G : R) else 0))
    ⟨fun h =>
      ⟨h.1, fun i => (d.isModularEigenrow_iff (omega i)).mpr (h.2.1 i), h.2.2.1,
        h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
      fun h =>
        ⟨h.central_one, fun i => (d.isModularEigenrow_iff (omega i)).mp (h.central_eigen i),
          h.degree_pos, h.degree_dvd, h.sum_degree_sq, h.degree_mul_central,
          h.row_orthogonal⟩⟩

/-- The executable Boolean checker for an exact central-character table, ordinary table, and
their character degrees. -/
def exactCharacterTableChecker [DecidableEq R]
    (conj : R → R)
    (omega table : Matrix (Fin d.numClasses) (Fin d.numClasses) R)
    (degree : Fin d.numClasses → ℕ) : Bool :=
  decide (d.IsExactCharacterTableSpec conj omega table degree)

/-- The Boolean exact checker succeeds precisely when the exact certificate holds. -/
@[simp]
theorem exactCharacterTableChecker_eq_true_iff [DecidableEq R]
    (conj : R → R)
    (omega table : Matrix (Fin d.numClasses) (Fin d.numClasses) R)
    (degree : Fin d.numClasses → ℕ) :
    d.exactCharacterTableChecker conj omega table degree = true ↔
      d.IsExactCharacterTableSpec conj omega table degree := by
  simp [exactCharacterTableChecker]

namespace IsExactCharacterTableSpec

variable {d : ClassData G}
variable {conj : R → R}
variable {omega table : Matrix (Fin d.numClasses) (Fin d.numClasses) R}
variable {degree : Fin d.numClasses → ℕ}
variable (h : d.IsExactCharacterTableSpec conj omega table degree)
include h

/-- A ring homomorphism commuting with the specified conjugations transports an exact
character-table certificate, leaving the degrees unchanged. -/
theorem map {S : Type*} [CommRing S] {conj' : S → S} (f : R →+* S)
    (hf : ∀ x, f (conj x) = conj' (f x)) :
    d.IsExactCharacterTableSpec conj' (fun i j ↦ f (omega i j))
      (fun i j ↦ f (table i j)) degree where
  central_one i := by rw [h.central_one, map_one]
  central_eigen i := (h.central_eigen i).map f
  degree_pos := h.degree_pos
  degree_dvd := h.degree_dvd
  sum_degree_sq := h.sum_degree_sq
  degree_mul_central i j := by
    simpa only [map_mul, map_natCast] using congrArg f (h.degree_mul_central i j)
  row_orthogonal i j := by
    simpa only [map_sum, map_mul, map_natCast, hf, apply_ite, map_zero] using
      congrArg f (h.row_orthogonal i j)

/-- The identity column of a certified ordinary table is its supplied degree vector. -/
theorem table_index_one (i : Fin d.numClasses) : table i (d.index 1) = (degree i : R) := by
  have hcard : (d.classFinset (d.index 1)).card = 1 := by
    rw [d.card_classFinset, d.classOf_index, ConjClasses.card_carrier_mk_one]
  have hconvert := h.degree_mul_central i (d.index 1)
  simpa only [h.central_one, mul_one, hcard, Nat.cast_one, one_mul] using hconvert.symm

/-- Permuting the rows of a certified central-character table, of its ordinary table and of its
degree vector by the same permutation gives a certified table. -/
theorem submatrix (σ : Equiv.Perm (Fin d.numClasses)) :
    d.IsExactCharacterTableSpec conj (omega.submatrix σ id) (table.submatrix σ id)
      (degree ∘ σ) where
  -- `Matrix.submatrix_apply` and `Function.comp_apply` hold by `rfl`, so each field is the
  -- corresponding field of `h` at the permuted rows.
  central_one i := h.central_one (σ i)
  central_eigen i := h.central_eigen (σ i)
  degree_pos i := h.degree_pos (σ i)
  degree_dvd i := h.degree_dvd (σ i)
  sum_degree_sq := (Equiv.sum_comp σ fun i ↦ degree i ^ 2).trans h.sum_degree_sq
  degree_mul_central i := h.degree_mul_central (σ i)
  row_orthogonal i j := (h.row_orthogonal (σ i) (σ j)).trans (if_congr σ.injective.eq_iff rfl rfl)

/-- A ring homomorphism into a finite field maps every certified central-character row into the
modular central-character search. -/
theorem map_mem_centralCharacterSearch {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : R →+* F) (i : Fin d.numClasses) : (fun k ↦ f (omega i k)) ∈ d.centralCharacterSearch :=
  d.mem_centralCharacterSearch.mpr ⟨by rw [h.central_one, map_one], (h.central_eigen i).map f⟩

/-- Mapping the central rows of an exact certificate into a commutative ring without zero divisors
preserves their distinctness whenever the group order is nonzero in the target. No compatibility
between the target map and the certificate's conjugation operation is needed. -/
theorem map_central_injective {S : Type*} [CommRing S] [NoZeroDivisors S]
    (f : R →+* S) (hG : (Fintype.card G : S) ≠ 0) :
    Function.Injective fun i k ↦ f (omega i k) := by
  intro i j hij
  by_contra hne
  -- Equal central rows make the ordinary rows proportional, since class sizes divide |G|.
  have hproportional (k : Fin d.numClasses) :
      (degree j : S) * f (table i k) = (degree i : S) * f (table j k) := by
    have hi := congrArg f (h.degree_mul_central i k)
    have hj := congrArg f (h.degree_mul_central j k)
    simp only [map_mul, map_natCast] at hi hj
    have hk : f (omega i k) = f (omega j k) := congrFun hij k
    rw [hk] at hi
    have hcard : ((d.classFinset k).card : S) ≠ 0 := by
      rw [d.card_classFinset]
      exact (d.classOf k).card_carrier_cast_ne_zero (by simpa using hG)
    apply mul_left_cancel₀ hcard
    linear_combination (degree i : S) * hj - (degree j : S) * hi
  -- Pair the proportional rows with the same conjugate row and use exact orthogonality.
  have hscaled :
      (degree j : S) * f (∑ k, (d.classFinset k).card * table i k * conj (table i k)) =
        (degree i : S) * f (∑ k, (d.classFinset k).card * table j k * conj (table i k)) := by
    simp only [map_sum, map_mul, map_natCast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = (d.classFinset k).card * ((degree j : S) * f (table i k)) *
          f (conj (table i k)) := by ring
      _ = (d.classFinset k).card * ((degree i : S) * f (table j k)) *
          f (conj (table i k)) := by rw [hproportional k]
      _ = _ := by ring
  rw [h.row_orthogonal i i, h.row_orthogonal j i] at hscaled
  simp [Ne.symm hne] at hscaled
  exact hscaled.elim (ne_zero_of_dvd_ne_zero hG (Nat.cast_dvd_cast (h.degree_dvd j))) hG

/-- Mapping a certified central row preserves the common-eigenrow condition. -/
private theorem central_eigen_map (f : R →+* ℂ) (i : Fin d.numClasses) :
    d.IsModularEigenrow (fun j => f (omega i j)) :=
  (h.central_eigen i).map f

/-- The normalized row of the mapped ordinary table is the corresponding mapped central row,
with both transported from the numbering of `d` to conjugacy classes. -/
theorem centralCharacterRow_reindexTableOfMap (f : R →+* ℂ)
    (i : Fin (Nat.card (ConjClasses G))) :
    centralCharacterRow (d.reindexTableOfMap f table) i =
      d.reindexModularRow
        (fun j => f (omega ((finCongr d.numClasses_eq_card_conjClasses).symm i) j)) := by
  let i' := (finCongr d.numClasses_eq_card_conjClasses).symm i
  funext C
  obtain ⟨j, rfl⟩ := d.equivConjClasses.surjective C
  rw [d.equivConjClasses_apply]
  have hdeg : (degree i' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (h.degree_pos i').ne'
  have hconvert := congrArg f (h.degree_mul_central i' j)
  rw [centralCharacterRow_apply, d.reindexTableOfMap_classOf, ← d.classOf_index (1 : G),
    d.reindexTableOfMap_classOf, h.table_index_one, map_natCast, d.reindexModularRow_classOf,
    ← d.card_classFinset]
  apply (div_eq_iff hdeg).2
  simpa only [map_mul, map_natCast, mul_comm] using hconvert.symm

/-- The mapped rows of a certified exact table are orthonormal for the complex Hermitian
character pairing. -/
private theorem row_orthonormal_reindexTableOfMap (f : R →+* ℂ)
    (hf : ∀ x, f (conj x) = star (f x))
    (i j : Fin (Nat.card (ConjClasses G))) :
    (Nat.card G : ℂ)⁻¹ * ∑ C : ConjClasses G,
        (Nat.card C.carrier : ℂ) * d.reindexTableOfMap f table i C *
          (starRingEnd ℂ) (d.reindexTableOfMap f table j C) = if i = j then 1 else 0 := by
  let i' := (finCongr d.numClasses_eq_card_conjClasses).symm i
  let j' := (finCongr d.numClasses_eq_card_conjClasses).symm j
  have hsum := congrArg f (h.row_orthogonal i' j')
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [Nat.card_eq_fintype_card]
  rw [← d.equivConjClasses.sum_comp]
  simp only [d.equivConjClasses_apply, d.reindexTableOfMap_classOf, starRingEnd_apply]
  have hsum' :
      (∑ k, (Fintype.card (d.classOf k).carrier : ℂ) * f (table i' k) *
          star (f (table j' k))) =
        if i' = j' then (Fintype.card G : ℂ) else 0 := by
    have hcard (k : Fin d.numClasses) :
        Fintype.card (d.classOf k).carrier = (d.classFinset k).card := by
      rw [← Nat.card_eq_fintype_card, ← d.card_classFinset]
    simp only [hcard]
    by_cases hij' : i' = j'
    · rw [ite_eq_left hij'] at hsum ⊢
      simpa only [map_sum, map_mul, map_natCast, hf] using hsum
    · rw [ite_eq_right hij'] at hsum ⊢
      simpa only [map_sum, map_mul, map_natCast, map_zero, hf] using hsum
  rw [hsum']
  have hij : i' = j' ↔ i = j :=
    (finCongr d.numClasses_eq_card_conjClasses).symm.injective.eq_iff
  rw [if_congr hij rfl rfl]
  split_ifs <;> simp [hG]

/-- **A certified exact table satisfies the complex character-table specification after mapping
through a star-preserving ring homomorphism.** -/
theorem isCharacterTableSpec (f : R →+* ℂ) (hf : ∀ x, f (conj x) = star (f x)) :
    IsCharacterTableSpec G (d.reindexTableOfMap f table) where
  exists_degree i := by
    let i' := (finCongr d.numClasses_eq_card_conjClasses).symm i
    refine ⟨degree i', h.degree_pos i', ?_, ?_⟩
    · rw [← d.classOf_index (1 : G), d.reindexTableOfMap_classOf, h.table_index_one,
        map_natCast]
    · simpa only [Nat.card_eq_fintype_card] using h.degree_dvd i'
  sum_degree_sq := by
    rw [@Nat.card_eq_fintype_card G, ← h.sum_degree_sq,
      ← (finCongr d.numClasses_eq_card_conjClasses).sum_comp]
    simp only [← d.classOf_index (1 : G), d.reindexTableOfMap_apply_classOf,
      h.table_index_one, map_natCast]
    exact_mod_cast rfl
  row_orthonormal := h.row_orthonormal_reindexTableOfMap f hf
  row_eigen i := by
    rw [h.centralCharacterRow_reindexTableOfMap f i]
    exact (d.isModularEigenrow_iff_isClassEigenrow _).mp
      (h.central_eigen_map f ((finCongr d.numClasses_eq_card_conjClasses).symm i))

/-- **The supplied degree vector of a certified exact table sums to the sum of the character
degrees of `G`.** -/
theorem sum_characterDegree_eq_sum_degree (f : R →+* ℂ)
    (hf : ∀ x, f (conj x) = star (f x)) :
    ∑ i, characterDegree ℂ (G := G) i = ∑ j, degree j := by
  have hcol : ∑ i, d.reindexTableOfMap f table i (ConjClasses.mk 1) =
      ∑ j, (degree j : ℂ) := by
    rw [← (finCongr d.numClasses_eq_card_conjClasses).sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← d.classOf_index 1, d.reindexTableOfMap_apply_classOf, h.table_index_one,
      map_natCast]
  have key := (h.isCharacterTableSpec f hf).sum_apply_mk_one_eq_sum_characterDegree
  rw [hcol] at key
  exact_mod_cast key.symm

/-- **The rows of a certified exact table are the irreducible characters** of `G`: for a
star-preserving ring homomorphism `f` to `ℂ`, the irreducible complex characters are exactly the
functions `g ↦ f (table i (d.index g))`. -/
theorem irreducibleCharacters_eq_range (f : R →+* ℂ) (hf : ∀ x, f (conj x) = star (f x)) :
    irreducibleCharacters ℂ G = Set.range fun i g => f (table i (d.index g)) := by
  rw [(h.isCharacterTableSpec f hf).irreducibleCharacters_eq_range,
    ← (finCongr d.numClasses_eq_card_conjClasses).surjective.range_comp]
  simp [Function.comp_def, ClassData.equivConjClasses_symm_apply]

/-- **The rows of the character table, numbered along a certified exact table**: for a
star-preserving ring homomorphism `f` to `ℂ`, some bijection `τ` from the numbering of `d` to the
rows of `TauCeti.characterTable` sends each row `j` of `table` to a row of the character table whose
value at `g` is `f (table j (d.index g))` and whose degree is `degree j`. -/
theorem exists_equiv_characterTable (f : R →+* ℂ) (hf : ∀ x, f (conj x) = star (f x)) :
    ∃ τ : Fin d.numClasses ≃ Fin (Nat.card (ConjClasses G)),
      (∀ j g, characterTable ℂ G (τ j) (ConjClasses.mk g) = f (table j (d.index g))) ∧
        ∀ j, characterDegree ℂ (τ j) = degree j := by
  obtain ⟨σ, hσ⟩ := characterTable_unique_rows (h.isCharacterTableSpec f hf)
  let τ := (finCongr d.numClasses_eq_card_conjClasses).trans σ
  have hval (j : Fin d.numClasses) (g : G) :
      characterTable ℂ G (τ j) (ConjClasses.mk g) = f (table j (d.index g)) := by
    have hj : d.reindexTableOfMap f table (finCongr d.numClasses_eq_card_conjClasses j)
          (d.classOf (d.index g)) =
        (characterTable ℂ G).submatrix σ id (finCongr d.numClasses_eq_card_conjClasses j)
          (d.classOf (d.index g)) := by
      rw [hσ]
    rw [d.reindexTableOfMap_apply_classOf, Matrix.submatrix_apply, id_eq, d.classOf_index] at hj
    rw [hj, Equiv.trans_apply]
  refine ⟨τ, hval, fun j => Nat.cast_injective (R := ℂ) ?_⟩
  rw [← characterTable_one, hval, h.table_index_one, map_natCast]

/-- **Every row of a certified exact table is the character of a simple object** of `FDRep ℂ G`. -/
theorem exists_simple_fdRep (f : R →+* ℂ) (hf : ∀ x, f (conj x) = star (f x))
    (i : Fin d.numClasses) :
    ∃ X : FDRep ℂ G, CategoryTheory.Simple X ∧ ∀ g, X.character g = f (table i (d.index g)) := by
  have hi : (fun g ↦ f (table i (d.index g))) ∈ irreducibleCharacters ℂ G := by
    rw [h.irreducibleCharacters_eq_range f hf]
    exact ⟨i, rfl⟩
  obtain ⟨n, ρ, hρ, hχ⟩ := mem_irreducibleCharacters_iff.mp hi
  refine ⟨FDRep.of ρ, FDRep.simple_of_of_isIrreducible ρ, fun g ↦ ?_⟩
  rw [FDRep.character_of, hχ]

/-- **A representation whose character is a row of a certified exact table has the supplied degree
of that row as its dimension.** -/
theorem finrank_eq_degree (f : R →+* ℂ) {X : FDRep ℂ G} {i : Fin d.numClasses}
    (hX : ∀ g, X.character g = f (table i (d.index g))) : Module.finrank ℂ X = degree i := by
  have h1 := hX 1
  rw [FDRep.char_one, h.table_index_one, map_natCast] at h1
  exact_mod_cast h1

/-- **Every simple object of `FDRep ℂ G` has exactly one row** in a certified exact table. -/
theorem existsUnique_character_eq (f : R →+* ℂ) (hf : ∀ x, f (conj x) = star (f x))
    (X : FDRep ℂ G) [CategoryTheory.Simple X] :
    ∃! i, ∀ g, X.character g = f (table i (d.index g)) := by
  obtain ⟨i, hi⟩ : X.character ∈ Set.range fun i g ↦ f (table i (d.index g)) := by
    rw [← h.irreducibleCharacters_eq_range f hf]
    exact X.character_mem_irreducibleCharacters
  refine ⟨i, fun g ↦ (congrFun hi g).symm, fun j hj ↦ ?_⟩
  obtain ⟨τ, hτ, -⟩ := h.exists_equiv_characterTable f hf
  refine τ.injective (irreducibleCharacter_injective ℂ (funext fun g ↦ ?_))
  rw [← characterTable_apply, ← characterTable_apply, hτ, hτ, ← hj, ← hi]

end IsExactCharacterTableSpec

end ClassData

end TauCeti
