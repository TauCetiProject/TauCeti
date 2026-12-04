/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract

/-!
# Equivariant retracts

Let `A` and `B` be objects of a category `C`, each carrying an indexed family of endomorphisms
`fA j : A ⟶ A` and `fB j : B ⟶ B`. An *equivariant retract* of `B` onto `A` is a retract
`i : A ⟶ B`, `r : B ⟶ A` (so `i ≫ r = 𝟙 A`) such that both `i` and `r` intertwine the two
families: `fA j ≫ i = i ≫ fB j` and `fB j ≫ r = r ≫ fA j` for every `j`.

When `C` is the derived category of `S`-modules and the families are the actions of the elements
of an `S`-algebra `R`, this is the notion of an `R`-equivariant direct summand used in the
automorphy lifting arguments of Allen et al. (§4.2): the idempotent `r ≫ i` of `B` commutes with
the `R`-action, and the complementary idempotent splits off the other summand. In those
applications the families are the Hecke actions on cohomology complexes, and an equivariant
retract transports Hecke operators from the larger complex to the summand. The definition
records only the two commuting equations; no ring laws on the index type are assumed.

## Main definitions

* `TauCeti.EquivariantRetract A B fA fB`: a `CategoryTheory.Retract A B` whose inclusion and
  retraction intertwine `fA` and `fB`.
* `TauCeti.EquivariantRetract.refl`: the identity equivariant retract of `A` onto itself.
* `TauCeti.EquivariantRetract.trans`: the composite of two equivariant retracts.
* `TauCeti.EquivariantRetract.map`: the image of an equivariant retract under a functor, for the
  image families.

## Main results

* `TauCeti.EquivariantRetract.ext`: an equivariant retract is determined by its inclusion and
  retraction.
* `TauCeti.EquivariantRetract.i_comp_comp_r`: the action on `A` is the compression
  `i ≫ fB j ≫ r` of the action on `B`.
* `CategoryTheory.Retract.idem` and `TauCeti.EquivariantRetract.comm_r_comp_i`: the endomorphism
  `r ≫ i` of `B` is idempotent and, for an equivariant retract, commutes with every `fB j`.

## References

* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  §4.2 (equivariant direct summands, after Theorem 4.2.1).
-/

public section

universe w v v' u u'

namespace CategoryTheory.Retract

variable {C : Type u} [Category.{v} C] {A B : C}

/-- For a retract `h` of `B` onto `A`, the endomorphism `h.r ≫ h.i` of `B` is idempotent. -/
@[reassoc]
lemma idem (h : Retract A B) : (h.r ≫ h.i) ≫ h.r ≫ h.i = h.r ≫ h.i := by
  simp

end CategoryTheory.Retract

namespace TauCeti

open CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {ι : Type w}

/-- An **equivariant retract** of `B` onto `A`, for indexed families `fA` of endomorphisms of `A`
and `fB` of endomorphisms of `B`: a retract `i : A ⟶ B`, `r : B ⟶ A` with `i ≫ r = 𝟙 A` such
that `fA j ≫ i = i ≫ fB j` and `fB j ≫ r = r ≫ fA j` for every `j`. -/
structure EquivariantRetract (A B : C) (fA : ι → (A ⟶ A)) (fB : ι → (B ⟶ B))
    extends Retract A B where
  /-- The inclusion intertwines the two families. -/
  i_comm (j : ι) : fA j ≫ i = i ≫ fB j
  /-- The retraction intertwines the two families. -/
  r_comm (j : ι) : fB j ≫ r = r ≫ fA j

namespace EquivariantRetract

attribute [reassoc] i_comm r_comm

variable {A B Z : C} {fA : ι → (A ⟶ A)} {fB : ι → (B ⟶ B)} {fZ : ι → (Z ⟶ Z)}

/-- An equivariant retract is determined by its inclusion and retraction. -/
@[ext]
lemma ext {h h' : EquivariantRetract A B fA fB} (hi : h.i = h'.i) (hr : h.r = h'.r) :
    h = h' := by
  obtain ⟨⟨i, r, _⟩, _, _⟩ := h
  obtain ⟨⟨i', r', _⟩, _, _⟩ := h'
  dsimp only at hi hr
  subst hi hr
  rfl

/-- Forgetting the commuting equations is injective. -/
lemma toRetract_injective :
    Function.Injective (toRetract : EquivariantRetract A B fA fB → Retract A B) :=
  fun _ _ h ↦ ext congr($(h).i) congr($(h).r)

/-- The action on `A` is the compression of the action on `B` by the inclusion and the
retraction. -/
@[reassoc (attr := simp)]
lemma i_comp_comp_r (h : EquivariantRetract A B fA fB) (j : ι) : h.i ≫ fB j ≫ h.r = fA j := by
  rw [← h.i_comm_assoc, Retract.retract, Category.comp_id]

/-- The idempotent `h.r ≫ h.i` of `B` commutes with every endomorphism of the family on `B`. -/
@[reassoc]
lemma comm_r_comp_i (h : EquivariantRetract A B fA fB) (j : ι) :
    fB j ≫ h.r ≫ h.i = (h.r ≫ h.i) ≫ fB j := by
  rw [h.r_comm_assoc, Category.assoc, h.i_comm]

variable (A fA) in
/-- The identity inclusion and retraction form an equivariant retract of `A` onto itself. -/
def refl : EquivariantRetract A A fA fA where
  toRetract := Retract.refl A
  i_comm _ := by simp
  r_comm _ := by simp

variable (A fA) in
/-- Forgetting the commuting equations of `refl A fA` gives `Retract.refl A`. -/
@[simp]
lemma refl_toRetract : (refl A fA).toRetract = Retract.refl A := (rfl)

/-- The composite of an equivariant retract of `B` onto `A` and one of `Z` onto `B`. -/
def trans (h : EquivariantRetract A B fA fB) (h' : EquivariantRetract B Z fB fZ) :
    EquivariantRetract A Z fA fZ where
  toRetract := h.toRetract.trans h'.toRetract
  i_comm j := by simp [h.i_comm_assoc, h'.i_comm]
  r_comm j := by simp [h'.r_comm_assoc, h.r_comm]

/-- Forgetting the commuting equations of a composite gives the composite retract. -/
@[simp]
lemma trans_toRetract (h : EquivariantRetract A B fA fB) (h' : EquivariantRetract B Z fB fZ) :
    (h.trans h').toRetract = h.toRetract.trans h'.toRetract := (rfl)

/-- The image of an equivariant retract under a functor `F`, for the image families
`F.map (fA j)` and `F.map (fB j)`. -/
def map (h : EquivariantRetract A B fA fB) (F : C ⥤ D) :
    EquivariantRetract (F.obj A) (F.obj B) (fun j ↦ F.map (fA j)) (fun j ↦ F.map (fB j)) where
  toRetract := h.toRetract.map F
  i_comm j := by simp only [Retract.map_i, ← F.map_comp, h.i_comm]
  r_comm j := by simp only [Retract.map_r, ← F.map_comp, h.r_comm]

/-- Forgetting the commuting equations of the image under `F` gives the image retract. -/
@[simp]
lemma map_toRetract (h : EquivariantRetract A B fA fB) (F : C ⥤ D) :
    (h.map F).toRetract = h.toRetract.map F := (rfl)

end EquivariantRetract

end TauCeti
