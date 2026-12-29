/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisGroups.Degree
public import TauCeti.FieldTheory.GaloisGroups.Discriminant.Field
public import TauCeti.FieldTheory.GaloisGroups.Orbits
public import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Basic
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Parity
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Primitive
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Solvable

/-!
# The transitive-group label of a polynomial

A separable polynomial `f` of degree `n` over a field `F` has `n` distinct roots in its splitting
field, and its Galois group acts faithfully on them. Choosing a numbering
`e : f.rootSet f.SplittingField ≃ Fin n` turns the image of that action into a subgroup of
`Equiv.Perm (Fin n)`, which can then be compared with the reference subgroups of
`TauCeti.referenceSubgroup`. The predicate `TauCeti.HasGaloisLabel f j` says that some numbering
carries the Galois image to a subgroup with the label `j`, that is, onto a conjugate of the
reference subgroup `referenceSubgroup n j`. This is the label `nT(j+1)` that the LMFDB attaches to
`f`.

The numbering is only a device for the comparison. The main result
`TauCeti.hasGaloisLabel_iff_forall` shows that the label does not depend on it: if one numbering
exhibits the label then every numbering does. The predicate is therefore a property of `f`.

A label records the permutation invariants of the Galois group. `f.Gal` has the order of the
reference subgroup, and it is solvable, respectively acts primitively on the roots, exactly when
the reference subgroup is solvable, respectively primitive. The Galois image consists of even
permutations exactly when the reference subgroup does, and so, away from characteristic `2`,
the discriminant of `f` is a square exactly when the reference subgroup lies in the
alternating group. Away from characteristic `2`, irreducibility over its discriminant field is
equivalent to transitivity of the even part of the reference subgroup. Since every reference
subgroup is transitive, a polynomial with a label is irreducible.

Separability and the degree are part of the predicate, so an inseparable polynomial, or one of
degree other than `n`, has no label in degree `n`; nor does a polynomial of degree zero or of degree
above seven, where there are no reference subgroups. In degree one the label is determined by the
degree alone, and in degree two by separability and irreducibility.

## Main definitions

* `TauCeti.HasGaloisLabel`: the Galois image of `f`, read through some numbering of the roots,
  carries a given transitive-group label.

## Main results

* `TauCeti.hasGaloisLabel_iff_forall`: the label does not depend on the numbering of the roots.
* `TauCeti.HasGaloisLabel.natCard_gal`: the order of the Galois group is that of the reference,
  and `TauCeti.hasGaloisLabel_iff_natCard_gal`: conversely, the order determines the label in every
  degree where it determines the label of a transitive subgroup.
* `TauCeti.HasGaloisLabel.range_le_alternatingGroup_iff` and
  `TauCeti.HasGaloisLabel.isSquare_discr_iff`: the parity of the Galois image.
* `TauCeti.HasGaloisLabel.range_le_alternatingGroup_iff_label` and
  `TauCeti.HasGaloisLabel.isSquare_discr_iff_label`: the complete parity column in degree at most
  five, read as explicit conditions on the degree and label index.
* `TauCeti.HasGaloisLabel.irreducible_map_discrField_iff`: irreducibility over the discriminant
  field, read on the even part of the reference subgroup.
* `TauCeti.HasGaloisLabel.isPreprimitive_iff`, `TauCeti.HasGaloisLabel.isPreprimitive_gal_iff`:
  primitivity of the Galois image, respectively of the Galois group, on the roots, and
  `TauCeti.HasGaloisLabel.isPreprimitive_gal_iff_ne_four_or_three_le`: in degree at most five the
  Galois group acts primitively unless the label is `4T1`, `4T2` or `4T3`.
* `TauCeti.HasGaloisLabel.isSolvable_iff`: solvability of the Galois group.
* `TauCeti.HasGaloisLabel.isSolvable_iff_ne_five_or_lt_three`: the Galois group of a polynomial with
  a label of degree at most five is solvable unless the label is `5T4` or `5T5`.
* `TauCeti.isSolvable_gal_iff_exists_le_map_conj_referenceSubgroup_five_two`: the Galois group of
  an irreducible polynomial whose root set is numbered by `Fin 5` is solvable exactly when its
  permutation image lies in a conjugate of `F₂₀`.
* `TauCeti.HasGaloisLabel.eq_one_of_smul_eq_self`: a regular label acts freely on the roots.
* `TauCeti.HasGaloisLabel.irreducible`: a polynomial with a label is irreducible, and
  `TauCeti.exists_hasGaloisLabel_of_irreducible`: conversely, an irreducible separable polynomial
  has a label in every degree where each transitive subgroup has one.
* `TauCeti.HasGaloisLabel.eq_of` and `TauCeti.existsUnique_hasGaloisLabel`: uniqueness of the
  label, in every degree where a subgroup carries at most one.
* `TauCeti.hasGaloisLabel_one_iff`, `TauCeti.hasGaloisLabel_two_iff`: the labels in degrees one
  and two.

## References

* LMFDB, *Galois group labels*, <https://www.lmfdb.org/GaloisGroup/>.
-/

public section

open Polynomial Equiv MulAction

namespace TauCeti

universe u

variable {F : Type u} [Field F]

section GalActionHom

/-- A polynomial splits in its splitting field, recorded as the `Fact` that
`Polynomial.Gal.galActionHom` asks for. It stays local: as a global instance it would give
`f.rootSet f.SplittingField` the action `Polynomial.Gal.galAction` in addition to Mathlib's
intrinsic `Polynomial.Gal.galActionAux`, and the two are different actions. -/
local instance factSplitsSplittingField (f : F[X]) :
    Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
  ⟨SplittingField.splits f⟩

/-- The Galois group of `f` carries the transitive-group label `j` of degree `n`: `f` is
separable of degree `n`, and some numbering of its roots in the splitting field by `Fin n` carries
the image of the Galois action on the roots to a conjugate of the reference subgroup
`referenceSubgroup n j`. By `TauCeti.hasGaloisLabel_iff_forall`, every numbering then does. -/
def HasGaloisLabel (f : F[X]) {n : ℕ} (j : TransitiveGroupIndex n) : Prop :=
  f.Separable ∧ f.natDegree = n ∧
    ∃ e : f.rootSet f.SplittingField ≃ Fin n,
      TransitiveGroupLabel j
        ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom)

variable {f : F[X]} {n : ℕ} {j : TransitiveGroupIndex n}

/-- The Galois image of a separable polynomial of positive degree, read through any numbering
of its roots, is transitive exactly when the polynomial is irreducible. -/
theorem isPretransitive_map_range_galActionHom_iff (hsep : f.Separable) (hdeg : 0 < f.natDegree)
    (e : f.rootSet f.SplittingField ≃ Fin n) :
    IsPretransitive ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom)
      (Fin n) ↔ Irreducible f := by
  rw [Equiv.isPretransitive_map_permCongrHom_iff, Gal.galActionHom,
    isPretransitive_range_toPermHom_iff]
  exact isPretransitive_iff_irreducible f.SplittingField hsep hdeg

/-- Construct a Galois label from one numbering of the roots that exhibits it. The degree of the
separable polynomial `f` is the number of its roots, so it is `n`. -/
theorem HasGaloisLabel.mk (hsep : f.Separable) (e : f.rootSet f.SplittingField ≃ Fin n)
    (he : TransitiveGroupLabel j
      ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom)) :
    HasGaloisLabel f j :=
  ⟨hsep, by rw [← card_rootSet_eq_natDegree hsep (SplittingField.splits f), Fintype.card_congr e,
    Fintype.card_fin], e, he⟩

/-- A polynomial with a label is separable. -/
theorem HasGaloisLabel.separable (h : HasGaloisLabel f j) : f.Separable :=
  h.1

/-- A polynomial with a label in degree `n` has degree `n`. -/
theorem HasGaloisLabel.natDegree_eq (h : HasGaloisLabel f j) : f.natDegree = n :=
  h.2.1

/-- A label is exhibited by every numbering of the roots. -/
theorem HasGaloisLabel.transitiveGroupLabel (h : HasGaloisLabel f j)
    (e : f.rootSet f.SplittingField ≃ Fin n) :
    TransitiveGroupLabel j
      ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom) := by
  obtain ⟨-, -, e', he'⟩ := h
  exact (Subgroup.transitiveGroupLabel_map_permCongrHom_iff _ e' e).mp he'

/-- **The label does not depend on the numbering of the roots.** A separable polynomial of degree
`n` has the label `j` exactly when every numbering of its roots by `Fin n` carries its Galois image
to a subgroup with the label `j`. -/
theorem hasGaloisLabel_iff_forall :
    HasGaloisLabel f j ↔ f.Separable ∧ f.natDegree = n ∧
      ∀ e : f.rootSet f.SplittingField ≃ Fin n,
        TransitiveGroupLabel j
          ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom) := by
  refine ⟨fun h => ⟨h.separable, h.natDegree_eq, h.transitiveGroupLabel⟩, ?_⟩
  rintro ⟨hsep, rfl, h⟩
  obtain ⟨e⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits f)
  exact ⟨hsep, rfl, e, h e⟩

/-- An inseparable polynomial has no label. -/
theorem not_hasGaloisLabel_of_not_separable (hf : ¬ f.Separable) : ¬ HasGaloisLabel f j :=
  fun h => hf h.separable

/-- A polynomial has no label in a degree other than its own. -/
theorem not_hasGaloisLabel_of_natDegree_ne (hf : f.natDegree ≠ n) : ¬ HasGaloisLabel f j :=
  fun h => hf h.natDegree_eq

/-- The Galois group of a polynomial with a label has the order of the reference subgroup. -/
theorem HasGaloisLabel.natCard_gal (h : HasGaloisLabel f j) :
    Nat.card f.Gal = Nat.card (referenceSubgroup n j) := by
  obtain ⟨-, -, e, he⟩ := h
  rw [← he.natCard_eq, Subgroup.card_map_of_injective e.permCongrHom.injective,
    natCard_galActionHom_range]

/-- The order of a permutation of the roots induced by the Galois group of a polynomial with a
label divides the order of the reference subgroup. The roots may be taken in any field where the
polynomial splits. -/
theorem HasGaloisLabel.orderOf_dvd_natCard_referenceSubgroup (h : HasGaloisLabel f j)
    {E : Type*} [Field E] [Algebra F E] [Fact ((f.map (algebraMap F E)).Splits)]
    {σ : Perm (f.rootSet E)} (hσ : σ ∈ (Gal.galActionHom f E).range) :
    orderOf σ ∣ Nat.card (referenceSubgroup n j) := by
  rw [← h.natCard_gal, ← natCard_galActionHom_range f E]
  exact Subgroup.orderOf_dvd_natCard _ hσ

/-- A polynomial with a label is irreducible, because every reference subgroup is transitive.
There are no labels in degree zero, so no degree hypothesis is needed. -/
theorem HasGaloisLabel.irreducible (h : HasGaloisLabel f j) : Irreducible f := by
  obtain ⟨hsep, rfl, e, he⟩ := h
  have := he.isPretransitive
  exact (isPretransitive_map_range_galActionHom_iff hsep (pos_of_transitiveGroupIndex j) e).mp this

/-- **A regular label acts freely on the roots.** If the reference subgroup of the label of `f`
has as many elements as `f` has roots, then the only element of the Galois group of `f` fixing a
root in a splitting extension `E` is the identity: the Galois group acts transitively on the
roots and has as many elements as there are roots. Among the quartic labels this singles out the
cyclic label `4T1`, whose reference subgroup has order four, from the dihedral label `4T3`. -/
theorem HasGaloisLabel.eq_one_of_smul_eq_self (h : HasGaloisLabel f j)
    (hreg : Nat.card (referenceSubgroup n j) = n) {E : Type*} [Field E] [Algebra F E]
    [Fact ((f.map (algebraMap F E)).Splits)] {σ : f.Gal} {x : f.rootSet E} (hx : σ • x = x) :
    σ = 1 := by
  have := Gal.galAction_isPretransitive f E h.irreducible
  refine eq_one_of_natCard_eq_of_smul_eq_self ?_ hx
  rw [h.natCard_gal, hreg, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree h.separable Fact.out, h.natDegree_eq]

/-- **A label exists as soon as the classification supplies one.** A separable irreducible
polynomial of degree `n` carries a label in degree `n` provided every transitive subgroup of
`Equiv.Perm (Fin n)` carries one, which the classification theorems of the low degrees prove. -/
theorem exists_hasGaloisLabel_of_irreducible (hsep : f.Separable) (hirr : Irreducible f)
    (hdeg : f.natDegree = n)
    (h : ∀ G : Subgroup (Perm (Fin n)), IsPretransitive G (Fin n) →
      ∃ j : TransitiveGroupIndex n, TransitiveGroupLabel j G) :
    ∃ j : TransitiveGroupIndex n, HasGaloisLabel f j := by
  obtain ⟨e⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits f)
  obtain ⟨j, hj⟩ := h _ ((isPretransitive_map_range_galActionHom_iff hsep
    (hdeg ▸ hirr.natDegree_pos) (e.trans (finCongr hdeg))).mpr hirr)
  exact ⟨j, hsep, hdeg, e.trans (finCongr hdeg), hj⟩

/-- **At most one label, as soon as the classification says so.** A polynomial carries at most one
label in degree `n` provided a subgroup of `Equiv.Perm (Fin n)` does, which the classification
theorems of the low degrees prove. Transporting uniqueness from subgroups to polynomials does not
see the degree. -/
theorem HasGaloisLabel.eq_of {k : TransitiveGroupIndex n}
    (h : ∀ {i i' : TransitiveGroupIndex n} {G : Subgroup (Perm (Fin n))},
      TransitiveGroupLabel i G → TransitiveGroupLabel i' G → i = i')
    (hj : HasGaloisLabel f j) (hk : HasGaloisLabel f k) : j = k := by
  obtain ⟨e⟩ := nonempty_rootSet_equiv_fin hj.separable (SplittingField.splits f)
  exact h (hj.transitiveGroupLabel (e.trans (finCongr hj.natDegree_eq)))
    (hk.transitiveGroupLabel _)

/-- **Exactly one label, as soon as the classification supplies one and says it is unique.** A
separable irreducible polynomial of degree `n` carries exactly one label in degree `n` provided
every transitive subgroup of `Equiv.Perm (Fin n)` carries exactly one. -/
theorem existsUnique_hasGaloisLabel (hsep : f.Separable) (hirr : Irreducible f)
    (hdeg : f.natDegree = n)
    (hex : ∀ G : Subgroup (Perm (Fin n)), IsPretransitive G (Fin n) →
      ∃ i : TransitiveGroupIndex n, TransitiveGroupLabel i G)
    (huniq : ∀ {i i' : TransitiveGroupIndex n} {G : Subgroup (Perm (Fin n))},
      TransitiveGroupLabel i G → TransitiveGroupLabel i' G → i = i') :
    ∃! i : TransitiveGroupIndex n, HasGaloisLabel f i :=
  (exists_hasGaloisLabel_of_irreducible hsep hirr hdeg hex).elim fun i hi =>
    ⟨i, hi, fun _ hk => hk.eq_of huniq hi⟩

/-- **A label is recognized by its order, as soon as the classification says so.** A separable
irreducible polynomial of degree `n` carries the label `j` exactly when its Galois group has the
order of the reference subgroup, provided a transitive subgroup of `Equiv.Perm (Fin n)` carries
the label `j` exactly when it has that order. -/
theorem hasGaloisLabel_iff_natCard_gal (hsep : f.Separable) (hirr : Irreducible f)
    (hdeg : f.natDegree = n)
    (h : ∀ G : Subgroup (Perm (Fin n)), IsPretransitive G (Fin n) →
      (TransitiveGroupLabel j G ↔ Nat.card G = Nat.card (referenceSubgroup n j))) :
    HasGaloisLabel f j ↔ Nat.card f.Gal = Nat.card (referenceSubgroup n j) := by
  refine ⟨HasGaloisLabel.natCard_gal, fun hcard => ?_⟩
  obtain ⟨e⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits f)
  let e' := e.trans (finCongr hdeg)
  refine ⟨hsep, hdeg, e', (h _ ((isPretransitive_map_range_galActionHom_iff hsep
    (hdeg ▸ hirr.natDegree_pos) e').mpr hirr)).mpr ?_⟩
  rwa [Subgroup.card_map_of_injective e'.permCongrHom.injective, natCard_galActionHom_range]

/-- The Galois image of a polynomial with a label acts primitively on the roots exactly when the
reference subgroup acts primitively. -/
theorem HasGaloisLabel.isPreprimitive_iff (h : HasGaloisLabel f j) :
    IsPreprimitive (Gal.galActionHom f f.SplittingField).range (f.rootSet f.SplittingField) ↔
      IsPreprimitive (referenceSubgroup n j) (Fin n) := by
  obtain ⟨-, -, e, he⟩ := h
  rw [← he.isPreprimitive_iff, Equiv.isPreprimitive_map_permCongrHom_iff]

/-- The Galois group of a polynomial with a label is solvable exactly when the reference subgroup
is. -/
theorem HasGaloisLabel.isSolvable_iff (h : HasGaloisLabel f j) :
    Group.IsSolvable f.Gal ↔ Group.IsSolvable (referenceSubgroup n j) := by
  obtain ⟨-, -, e, he⟩ := h
  rw [← he.isSolvable_iff]
  exact MulEquiv.isSolvable_congr <|
    (MonoidHom.ofInjective (Gal.galActionHom_injective f f.SplittingField)).trans
      (e.permCongrHom.subgroupMap _)

/-- **The solvability of a Galois group with a label.** The Galois group of a polynomial with a
label of degree at most five is solvable unless the label is `5T4` or `5T5`. This is a statement
about the group, not about `solvableByRad`. -/
theorem HasGaloisLabel.isSolvable_iff_ne_five_or_lt_three (hn : n ≤ 5) (h : HasGaloisLabel f j) :
    Group.IsSolvable f.Gal ↔ n ≠ 5 ∨ (j : ℕ) < 3 := by
  rw [h.isSolvable_iff, isSolvable_referenceSubgroup_iff hn]

/-- The Galois group of an irreducible polynomial whose root set is numbered by `Fin 5` is
solvable exactly when its permutation image, read through that numbering `e`, lies in a
conjugate of the Frobenius group `F₂₀`, the reference subgroup of `5T3`. No separability or
degree hypothesis is needed beyond this numbering of the distinct roots. -/
theorem isSolvable_gal_iff_exists_le_map_conj_referenceSubgroup_five_two (hirr : Irreducible f)
    (e : f.rootSet f.SplittingField ≃ Fin 5) :
    Group.IsSolvable f.Gal ↔
      ∃ τ : Equiv.Perm (Fin 5),
        (Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom ≤
          (referenceSubgroup 5 ⟨2, by simp⟩).map (MulAut.conj τ).toMonoidHom := by
  let G : Subgroup (Equiv.Perm (Fin 5)) :=
    (Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom
  have htrans : IsPretransitive G (Fin 5) := by
    dsimp only [G]
    rw [Equiv.isPretransitive_map_permCongrHom_iff]
    exact isPretransitive_range_galActionHom f.SplittingField hirr
  let _ : IsPretransitive G (Fin 5) := htrans
  have hgal : Group.IsSolvable f.Gal ↔ Group.IsSolvable G :=
    MulEquiv.isSolvable_congr <|
      (MonoidHom.ofInjective (Gal.galActionHom_injective f f.SplittingField)).trans
        (e.permCongrHom.subgroupMap _)
  rw [hgal]
  exact isSolvable_iff_exists_le_map_conj_referenceSubgroup_five_two G

open scoped Classical in
/-- The Galois image of a polynomial with a label consists of even permutations of the roots
exactly when the reference subgroup consists of even permutations. -/
theorem HasGaloisLabel.range_le_alternatingGroup_iff (h : HasGaloisLabel f j) :
    (Gal.galActionHom f f.SplittingField).range ≤
        alternatingGroup (f.rootSet f.SplittingField) ↔
      referenceSubgroup n j ≤ alternatingGroup (Fin n) := by
  obtain ⟨-, -, e, he⟩ := h
  rw [← he.le_alternatingGroup_iff, Equiv.map_permCongrHom_le_alternatingGroup_iff]

/-- **The discriminant reads the parity of the label.** Away from characteristic `2`, a
polynomial with a label has a square discriminant exactly when the reference subgroup lies in the
alternating group. -/
theorem HasGaloisLabel.isSquare_discr_iff (h : HasGaloisLabel f j)
    (hchar : ringChar F ≠ 2) :
    IsSquare f.discr ↔ referenceSubgroup n j ≤ alternatingGroup (Fin n) := by
  have : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field h.separable
  rw [← h.range_le_alternatingGroup_iff,
    h.separable.isSquare_discr_iff_range_le_alternatingGroup (E := f.SplittingField) hchar]

open scoped Classical in
/-- The Galois image of a polynomial labelled in degree at most five consists of even
permutations exactly for the labels `1T1`, `3T1`, `4T2`, `4T4`, `5T1`, `5T2`, and `5T4`. -/
theorem HasGaloisLabel.range_le_alternatingGroup_iff_label (hn : n ≤ 5)
    (h : HasGaloisLabel f j) :
    (Gal.galActionHom f f.SplittingField).range ≤
        alternatingGroup (f.rootSet f.SplittingField) ↔
      n = 1 ∨ (n = 3 ∧ (j : ℕ) = 0) ∨
        (n = 4 ∧ ((j : ℕ) = 1 ∨ (j : ℕ) = 3)) ∨
        (n = 5 ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 3)) := by
  rw [h.range_le_alternatingGroup_iff, referenceSubgroup_le_alternatingGroup_iff hn]

/-- Away from characteristic two, a polynomial labelled in degree at most five has square
discriminant exactly for the labels `1T1`, `3T1`, `4T2`, `4T4`, `5T1`, `5T2`, and `5T4`. -/
theorem HasGaloisLabel.isSquare_discr_iff_label (hn : n ≤ 5) (h : HasGaloisLabel f j)
    (hchar : ringChar F ≠ 2) :
    IsSquare f.discr ↔
      n = 1 ∨ (n = 3 ∧ (j : ℕ) = 0) ∨
        (n = 4 ∧ ((j : ℕ) = 1 ∨ (j : ℕ) = 3)) ∨
        (n = 5 ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 3)) := by
  rw [h.isSquare_discr_iff hchar, referenceSubgroup_le_alternatingGroup_iff hn]

/-- **Irreducibility over the discriminant field reads the even part of the label.** Away from
characteristic `2`, a polynomial with a label stays irreducible over its discriminant field
exactly when the even permutations in the reference subgroup act transitively. The discriminant
field may be taken in any extension `E` containing a square root `δ` of the discriminant. -/
theorem HasGaloisLabel.irreducible_map_discrField_iff (h : HasGaloisLabel f j)
    (hchar : ringChar F ≠ 2) {E : Type*} [Field E] [Algebra F E] {δ : E}
    (hδ : δ ^ 2 = algebraMap F E f.discr) :
    Irreducible (f.map (algebraMap F (discrField f E))) ↔
      IsPretransitive
        (referenceSubgroup n j ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) (Fin n) := by
  classical
  have : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field h.separable
  obtain ⟨e₀⟩ := nonempty_rootSet_equiv_fin h.separable (SplittingField.splits f)
  -- Move to the discriminant field inside the splitting field, where the Galois image lives.
  rw [irreducible_map_discrField_congr hδ (leadingCoeff_pow_mul_discrSqrt_sq e₀.symm),
    TauCeti.irreducible_map_discrField_iff h.separable hchar
      (h.natDegree_eq ▸ pos_of_transitiveGroupIndex j)]
  obtain ⟨-, -, e, he⟩ := h
  rw [← he.isPretransitive_inf_alternatingGroup_iff, MulEquiv.toMonoidHom_eq_coe,
    Equiv.isPretransitive_inf_alternatingGroup_map_permCongrHom_iff]

/-- In degree one, a polynomial carries the label `1T1` exactly when it has degree one; such a
polynomial is automatically separable. -/
@[simp]
theorem hasGaloisLabel_one_iff (j : TransitiveGroupIndex 1) :
    HasGaloisLabel f j ↔ f.natDegree = 1 := by
  refine ⟨HasGaloisLabel.natDegree_eq, fun hdeg => ?_⟩
  have hsep : f.Separable := by
    rw [separable_iff_derivative_ne_zero (irreducible_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hdeg))]
    intro h0
    have h := congrArg (AddMonoidAlgebra.coeff · 0) h0
    simp only [coeff_derivative, coeff_zero, zero_add, Nat.cast_zero, mul_one] at h
    have hf : f ≠ 0 := by rintro rfl; simp at hdeg
    exact hf (leadingCoeff_eq_zero.mp (by rwa [leadingCoeff, hdeg]))
  obtain ⟨e⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits f)
  exact ⟨hsep, hdeg, e.trans (finCongr hdeg), transitiveGroupLabel_one j _⟩

/-- In degree two, a polynomial carries the label `2T1` exactly when it is separable, irreducible,
and of degree two. -/
@[simp]
theorem hasGaloisLabel_two_iff (j : TransitiveGroupIndex 2) :
    HasGaloisLabel f j ↔ f.Separable ∧ Irreducible f ∧ f.natDegree = 2 := by
  refine ⟨fun h => ⟨h.separable, h.irreducible, h.natDegree_eq⟩, fun ⟨hsep, hirr, hdeg⟩ => ?_⟩
  obtain ⟨e⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits f)
  refine ⟨hsep, hdeg, e.trans (finCongr hdeg), ?_⟩
  rw [transitiveGroupLabel_two_iff, isPretransitive_map_range_galActionHom_iff hsep (by omega)]
  exact hirr

end GalActionHom

/- Outside the section above, the roots in the splitting field carry only Mathlib's intrinsic
action `Polynomial.Gal.galActionAux`. -/

variable {f : F[X]} {n : ℕ} {j : TransitiveGroupIndex n}

/-- The Galois group of a polynomial with a label acts primitively on its roots in the splitting
field exactly when the reference subgroup acts primitively. -/
theorem HasGaloisLabel.isPreprimitive_gal_iff (h : HasGaloisLabel f j) :
    IsPreprimitive f.Gal (f.rootSet f.SplittingField) ↔
      IsPreprimitive (referenceSubgroup n j) (Fin n) := by
  have : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  rw [← h.isPreprimitive_iff, Gal.galActionHom, isPreprimitive_range_toPermHom_iff]
  -- `Gal.rootsEquivRootsAux` intertwines the intrinsic action with `Gal.galAction`; both actions
  -- are now in scope, so they are named explicitly.
  exact @isPreprimitive_congr f.Gal _ _ (Gal.galActionAux f) f.Gal _ _ (Gal.galAction f _) id
    (@MulActionHom.mk _ _ id _ (Gal.galActionAux f).toSMul _ (Gal.smul f _)
      (Gal.rootsEquivRootsAux f f.SplittingField) fun g x => by
        rw [id, Gal.smul_def, Equiv.symm_apply_apply])
    Function.surjective_id (Gal.rootsEquivRootsAux f f.SplittingField).bijective

/-- **The primitivity of a Galois group with a label.** The Galois group of a polynomial with a
label of degree at most five acts primitively on the roots in the splitting field exactly when the
label is not one of `4T1`, `4T2` and `4T3`. -/
theorem HasGaloisLabel.isPreprimitive_gal_iff_ne_four_or_three_le (hn : n ≤ 5)
    (h : HasGaloisLabel f j) :
    IsPreprimitive f.Gal (f.rootSet f.SplittingField) ↔ n ≠ 4 ∨ 3 ≤ (j : ℕ) := by
  rw [h.isPreprimitive_gal_iff, isPreprimitive_referenceSubgroup_iff hn]

end TauCeti
