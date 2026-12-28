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
  commutative `R`-algebras under `S`, with functor `CommAlgCat.toUnder` and inverse
  `CommAlgCat.fromUnder`. This is the relative form of Mathlib's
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

/-- The commutative `S`-algebra underlying a commutative `R`-algebra `X` under `S`: the algebra
`X.right`, with the `S`-algebra structure given by the structure map `X.hom`.

The body is exposed so that its object and morphism parts are available to `simp` through the
generated `fromUnder_obj` and `fromUnder_map`. -/
@[expose, simps]
noncomputable def fromUnder : Under S ⥤ CommAlgCat.{v} S where
  obj X := letI : Algebra S X.right := (X.hom.hom : S →+* X.right).toAlgebra; of S X.right
  map {X Y} f :=
    letI : Algebra S X.right := (X.hom.hom : S →+* X.right).toAlgebra
    letI : Algebra S Y.right := (Y.hom.hom : S →+* Y.right).toAlgebra
    ofHom { (f.right.hom : X.right →+* Y.right) with commutes' s := congr($(Under.w f).hom s) }

/-- **Commutative `S`-algebras are the commutative `R`-algebras under `S`**, for a commutative
`R`-algebra `S`: the functor `toUnder S` sends an `S`-algebra to its restriction of scalars together
with its structure map, and the inverse `fromUnder S` equips the algebra `X.right` under `S` with
the `S`-algebra structure given by `X.hom`. -/
noncomputable def equivUnder : CommAlgCat.{v} S ≌ Under S where
  functor := toUnder S
  inverse := fromUnder S
  -- Both natural isomorphisms are the identity on underlying rings, so their naturality and the
  -- triangle identity hold by definition. The algebra structures are passed explicitly because
  -- instance search does not see through the objects of `toUnder S` and `fromUnder S`.
  unitIso := NatIso.ofComponents
    (fun T ↦ isoMk (Y := (fromUnder S).obj ((toUnder S).obj T)) <|
      @AlgEquiv.ofCommutes S T T _ _ _ T.algebra ((structureMap T).hom : S →+* T).toAlgebra
        (RingEquiv.refl T) fun s ↦ (structureMap_hom_apply T s).symm)
    fun _ ↦ rfl
  counitIso := NatIso.ofComponents
    (fun X ↦ Under.isoMk
      (isoMk (X := ((toUnder S).obj ((fromUnder S).obj X)).right) (Y := X.right) <|
        @AlgEquiv.ofCommutes R _ X.right _ _ _ ((toUnder S).obj ((fromUnder S).obj X)).right.algebra
          X.right.algebra (RingEquiv.refl X.right) fun r ↦
            (algebraMap_restrictScalarsObj (algebraMap R S) ((fromUnder S).obj X) r).trans
              (X.hom.hom.commutes r))
      (by
        ext s
        exact structureMap_hom_apply ((fromUnder S).obj X) s))
    fun _ ↦ rfl
  functor_unitIso_comp _ := rfl

/-- The functor of `equivUnder S` is `toUnder S`. -/
@[simp]
lemma equivUnder_functor : (equivUnder S).functor = toUnder S :=
  (rfl)

/-- The inverse of `equivUnder S` is `fromUnder S`. -/
@[simp]
lemma equivUnder_inverse : (equivUnder S).inverse = fromUnder S :=
  (rfl)

instance : (toUnder S).IsEquivalence :=
  (equivUnder S).isEquivalence_functor

instance : (fromUnder S).IsEquivalence :=
  (equivUnder S).isEquivalence_inverse

end EquivUnder

end CommAlgCat
