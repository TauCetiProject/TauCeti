/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Algebra maps under an algebra in `CommAlgCat`

Let `A` and `B` be commutative `R`-algebras with `B` an `A`-algebra, and let `C` be an `R`-algebra
and an `A`-algebra compatibly. Then `A`-algebra maps `B →ₐ[A] C` are the same as morphisms
`B ⟶ C` in `CommAlgCat R` whose composite with the structure map `A ⟶ B` is the structure map
`A ⟶ C`.

## Main declarations

* `CommAlgCat.ofHom_comp_ofHom_restrictScalars`: an `A`-algebra map is a morphism under `A`.
* `CommAlgCat.algHomOfComp`: a morphism under `A` is an `A`-algebra map.
* `CommAlgCat.equivUnder`: for a commutative `R`-algebra `S`, commutative `S`-algebras are the
  commutative `R`-algebras under `S`. This is the relative form of Mathlib's
  `commAlgCatEquivUnder`, which identifies `S`-algebras with commutative rings under `S`.
-/

public section

open CategoryTheory

universe u v

namespace CommAlgCat

variable {R : Type u} [CommRing R] {A B : CommAlgCat.{v} R} [Algebra A B] [IsScalarTower R A B]
  {C : Type v} [CommRing C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]

/-- An `A`-algebra map `B →ₐ[A] C` is a morphism `B ⟶ C` of `R`-algebras under `A`. -/
lemma ofHom_comp_ofHom_restrictScalars (g : B →ₐ[A] C) :
    ofHom (IsScalarTower.toAlgHom R A B) ≫ ofHom (g.restrictScalars R) =
      ofHom (IsScalarTower.toAlgHom R A C) := by
  ext a
  exact g.commutes a

/-- A morphism `B ⟶ C` of `R`-algebras under `A` is an `A`-algebra map. -/
def algHomOfComp (h : B ⟶ of R C)
    (hh : ofHom (IsScalarTower.toAlgHom R A B) ≫ h = ofHom (IsScalarTower.toAlgHom R A C)) :
    B →ₐ[A] C :=
  { toRingHom := h.hom.toRingHom, commutes' := fun a ↦ congr_arg (fun k ↦ k.hom a) hh }

@[simp]
lemma algHomOfComp_apply (h : B ⟶ of R C)
    (hh : ofHom (IsScalarTower.toAlgHom R A B) ≫ h = ofHom (IsScalarTower.toAlgHom R A C))
    (b : B) : algHomOfComp h hh b = h b :=
  (rfl)

@[simp]
lemma ofHom_restrictScalars_algHomOfComp (h : B ⟶ of R C)
    (hh : ofHom (IsScalarTower.toAlgHom R A B) ≫ h = ofHom (IsScalarTower.toAlgHom R A C)) :
    ofHom ((algHomOfComp h hh).restrictScalars R) = h :=
  (rfl)

@[simp]
lemma algHomOfComp_ofHom_restrictScalars (g : B →ₐ[A] C) :
    algHomOfComp (ofHom (g.restrictScalars R)) (ofHom_comp_ofHom_restrictScalars g) = g :=
  (rfl)

section EquivUnder

variable (S : CommAlgCat.{v} R)

/-- A commutative `S`-algebra `T`, viewed as the commutative `R`-algebra `T` under `S` through its
structure map `S ⟶ T`.

The body is exposed so that its object and morphism parts are available to `simp` through the
generated `toUnder_obj` and `toUnder_map`. -/
@[expose, simps]
noncomputable def toUnder : CommAlgCat.{v} S ⥤ Under S where
  obj T := Under.mk (structureMap T)
  map φ := Under.homMk (restrictScalarsMap (algebraMap R S) φ)
    (structureMap_comp_restrictScalarsMap φ)

/-- `toUnder S` is fully faithful: a morphism of `R`-algebras under `S` is a morphism of
`S`-algebras. -/
noncomputable def fullyFaithfulToUnder : (toUnder S).FullyFaithful where
  preimage f := homOfRestrictScalars f.right (Under.w f)
  map_preimage f := Under.UnderMorphism.ext (restrictScalarsMap_homOfRestrictScalars _ _)
  preimage_map φ := by
    ext t
    exact homOfRestrictScalars_hom_apply _ _ t

instance : (toUnder S).Full := (fullyFaithfulToUnder S).full

instance : (toUnder S).Faithful := (fullyFaithfulToUnder S).faithful

instance : (toUnder S).EssSurj where
  mem_essImage X := by
    let : Algebra S X.right := (X.hom.hom : S →+* X.right).toAlgebra
    exact ⟨of S X.right, ⟨Under.isoMk (isoRestrictScalarsObjOfHom (algebraMap R S) X.right
      (X.hom.hom : S →+* X.right) X.hom.hom.comp_algebraMap).symm
      ((Iso.comp_inv_eq _).2 (comp_isoRestrictScalarsObjOfHom_hom X.hom).symm)⟩⟩

instance : (toUnder S).IsEquivalence where

/-- **Commutative `S`-algebras are the commutative `R`-algebras under `S`**, for a commutative
`R`-algebra `S`: the functor sends an `S`-algebra to its restriction of scalars together with its
structure map. -/
noncomputable def equivUnder : CommAlgCat.{v} S ≌ Under S :=
  (toUnder S).asEquivalence

/-- The functor of `equivUnder S` is `toUnder S`. -/
@[simp]
lemma equivUnder_functor : (equivUnder S).functor = toUnder S :=
  (rfl)

end EquivUnder

end CommAlgCat
