/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.DG.Category
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar.TwistingCochain

/-!
# The `A∞` bar–cobar adjunction

The adjunction relates uncurved nonunital `A∞` algebras (`TauCeti.AInfinityAlgCat`) and unital
differential graded algebras (`TauCeti.DGAlgCat`).  Its right adjoint is
`TauCeti.DGAlgCat.toAInfinity`, which regards a DG algebra as an `A∞` algebra with `m₁ = d`, `m₂`
the product and no higher operations, forgetting the unit.  Its left adjoint is the cobar
construction of the bar construction, `A ↦ Ω Tᶜ(sA)`, the functor
`TauCeti.AInfinityAlgCat.cobarBar` acting on morphisms by `TauCeti.AInfinityHom.cobarBarMap`.
The bijection `TauCeti.AInfinityAlgebra.cobarBarHomEquiv` from `A∞` morphisms `A ⟶ D` to DG
algebra maps `Ω Tᶜ(sA) ⟶ D` is natural in both variables, and its inverse is the adjunction
bijection (`TauCeti.AInfinityAlgCat.cobarBarAdjunction`).

The unit at `A` is the canonical `A∞` morphism `TauCeti.AInfinityAlgebra.toCobarBar`
(`cobarBarAdjunction_unit_app_hom`).  The counit at a DG algebra `B` is the map `Ω Tᶜ(sB) ⟶ B`
projecting desuspended generators onto single letters and applying the negated Koszul involution
(`cobarBarAdjunction_counit_app_hom_ι`).  The triangle identities and the naturality of the unit
and counit are those of the adjunction.  The adjunction holds for any (not necessarily augmented)
DG algebra and over any commutative ring.

The functor `cobarBar` sends `AInfinityAlgCat.{u} R` to `DGAlgCat.{max r u} R` for a ring
`R : Type r`, since `Ω Tᶜ(sA)` lives in the universe of `R` and `A`; the adjunction uses both
categories in the universe `max r u`.  The unbundled bijection `cobarBarHomEquiv` and its
naturality lemmas in `TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar.TwistingCochain` allow
arbitrary universes.

## Main definitions

* `TauCeti.AInfinityAlgCat.cobarBar`: the functor `A ↦ Ω Tᶜ(sA)`.
* `TauCeti.AInfinityAlgCat.cobarBarAdjunction`: the adjunction `cobarBar ⊣ DGAlgCat.toAInfinity`.

## Main results

* `TauCeti.AInfinityAlgCat.cobarBarAdjunction_homEquiv_apply_hom` and
  `TauCeti.AInfinityAlgCat.cobarBarAdjunction_homEquiv_symm_apply_hom`: the adjunction bijection
  is `(cobarBarHomEquiv _ _).symm`, and its inverse is `cobarBarHomEquiv`.
* `TauCeti.AInfinityAlgCat.cobarBarAdjunction_unit_app_hom`: the unit is `toCobarBar`.
* `TauCeti.AInfinityAlgCat.cobarBarAdjunction_counit_app_hom_ι`: the counit on generators.

## References

* B. Keller, *A-infinity algebras, modules and functor categories*, Section 4.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.6.
* K. Lefèvre-Hasegawa, *Sur les A-infini catégories*, Chapter 2.
-/

public section

open CategoryTheory TensorAlgebra

namespace TauCeti

universe u r

variable {R : Type r} [CommRing R]

namespace AInfinityAlgCat

/-- The cobar construction of the bar construction, `A ↦ Ω Tᶜ(sA)`, acting on `A∞` morphisms by
`AInfinityHom.cobarBarMap`. -/
-- Exposed: without the body, `cobarBar_map_hom` and the adjunction bijection fail to typecheck
-- (`f.hom.cobarBarMap` is not seen to be a morphism between the DG algebras `cobarBar.obj X`).
@[expose]
noncomputable def cobarBar : AInfinityAlgCat.{u} R ⥤ DGAlgCat.{max r u} R where
  obj X := DGAlgCat.of R X.str.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential
  map f := DGAlgCat.ofHom f.hom.cobarBarMap
  map_id X := by
    ext1
    simp
  map_comp f g := by
    ext1
    simp

/-- The cobar construction of the bar construction of an `A∞` algebra.  Not `@[simp]`: rewriting
the object inside implicit arguments would take the adjunction lemmas out of simp normal form. -/
theorem cobarBar_obj (X : AInfinityAlgCat.{u} R) :
    cobarBar.obj X =
      DGAlgCat.of R X.str.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential :=
  rfl

/-- The DG algebra morphism underlying the image of an `A∞` morphism. -/
@[simp]
theorem cobarBar_map_hom {X Y : AInfinityAlgCat.{u} R} (f : X ⟶ Y) :
    (cobarBar.map f).hom = f.hom.cobarBarMap :=
  DGAlgCat.hom_ofHom _

/-- **The `A∞` bar–cobar adjunction** between uncurved nonunital `A∞` algebras and unital DG
algebras: `A ↦ Ω Tᶜ(sA)` is left adjoint to regarding a DG algebra as an `A∞` algebra, forgetting
the unit.  The adjunction bijection `(Ω Tᶜ(sA) ⟶ D) ≃ (A ⟶ D)` is `(cobarBarHomEquiv _ _).symm`,
natural in the DG algebra by `cobarBarHomEquiv_symm_comp` and in the `A∞` algebra by
`cobarBarHomEquiv_comp_right`. -/
noncomputable def cobarBarAdjunction :
    cobarBar.{max r u} (R := R) ⊣ DGAlgCat.toAInfinity.{max r u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X D :=
        { toFun φ := ⟨(X.str.cobarBarHomEquiv D.isDGAlgebra).symm φ.hom⟩
          invFun f := ConcreteCategory.ofHom (X.str.cobarBarHomEquiv D.isDGAlgebra f.hom)
          left_inv _ := DGAlgCat.hom_ext (Equiv.apply_symm_apply _ _)
          right_inv _ := hom_ext (Equiv.symm_apply_apply _ _) }
      homEquiv_naturality_left_symm {_ _ D} f g :=
        DGAlgCat.hom_ext (AInfinityAlgebra.cobarBarHomEquiv_comp_right D.isDGAlgebra g.hom f.hom)
      homEquiv_naturality_right {X D D'} f g :=
        hom_ext (AInfinityAlgebra.cobarBarHomEquiv_symm_comp (hD := D.isDGAlgebra)
          (hE := D'.isDGAlgebra) X.str g.hom f.hom) }

/-- The adjunction bijection sends `φ : Ω Tᶜ(sA) ⟶ D` to `(cobarBarHomEquiv _ _).symm φ`. -/
@[simp]
theorem cobarBarAdjunction_homEquiv_apply_hom {X : AInfinityAlgCat.{max r u} R}
    {D : DGAlgCat.{max r u} R} (φ : cobarBar.obj X ⟶ D) :
    (cobarBarAdjunction.homEquiv X D φ).hom =
      (X.str.cobarBarHomEquiv D.isDGAlgebra).symm φ.hom := by
  rw [cobarBarAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  -- The remaining goal applies the bijection given to `mkOfHomEquiv`.
  rfl

/-- The inverse adjunction bijection sends an `A∞` morphism `f : A ⟶ D` to
`cobarBarHomEquiv _ _ f`. -/
@[simp]
theorem cobarBarAdjunction_homEquiv_symm_apply_hom {X : AInfinityAlgCat.{max r u} R}
    {D : DGAlgCat.{max r u} R} (f : X ⟶ DGAlgCat.toAInfinity.obj D) :
    ((cobarBarAdjunction.homEquiv X D).symm f).hom =
      X.str.cobarBarHomEquiv D.isDGAlgebra f.hom := by
  rw [cobarBarAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  -- The remaining goal applies the inverse bijection given to `mkOfHomEquiv`.
  rfl

/-- The unit of the bar–cobar adjunction is the canonical morphism `A ⟶ Ω Tᶜ(sA)`. -/
@[simp]
theorem cobarBarAdjunction_unit_app_hom (X : AInfinityAlgCat.{max r u} R) :
    (cobarBarAdjunction.unit.app X).hom = X.str.toCobarBar := by
  rw [← Adjunction.homEquiv_id, cobarBarAdjunction_homEquiv_apply_hom, DGAlgCat.hom_id]
  -- `cobarBar.obj X` is `DGAlgCat.of R` of the cobar construction by definition (`cobarBar_obj`),
  -- so this is `cobarBarHomEquiv_symm_id`.  Rewriting with `cobarBar_obj` first does not work:
  -- the object occurs in the type of `DGAlgHom.id`, and `rw` hits a deterministic timeout while
  -- checking the motive.
  exact X.str.cobarBarHomEquiv_symm_id

/-- On `s⁻¹ z`, the counit `Ω Tᶜ(sB) ⟶ B` of the bar–cobar adjunction projects onto single
letters and applies the negated Koszul involution.  Not `@[simp]`: the left-hand side's implicit
carrier types are stated through `Functor.comp_obj` and `Functor.id_obj`, which `simp` rewrites. -/
theorem cobarBarAdjunction_counit_app_hom_ι (D : DGAlgCat.{max r u} R)
    (z : ReducedTensorWords R D) :
    (cobarBarAdjunction.counit.app D).hom (ι R z) =
      -(InternalGrading.ofDecomposition D.grading).koszulTwist 1
        (ReducedTensorWords.letter R D z) := by
  have h := cobarBarAdjunction_homEquiv_symm_apply_hom (𝟙 (DGAlgCat.toAInfinity.obj D))
  rw [Adjunction.homEquiv_symm_id, hom_id] at h
  have h2 := AInfinityAlgebra.cobarBarHomEquiv_apply_ι _ D.isDGAlgebra
    (AInfinityHom.id D.isDGAlgebra.toIsNonUnitalDGAlgebra.toAInfinityAlgebra) z
  rw [AInfinityHom.taylor_id] at h2
  rw [h]
  -- `(toAInfinity.obj D).str` is `D`'s `A∞` structure by definition (`toAInfinity_obj`), so `h2`
  -- closes the goal.  Rewriting the goal with `toAInfinity_obj` or `cobarBarHomEquiv_apply_ι`
  -- fails instead: the object occurs in the types of `ι R z` and of the identity morphism, and
  -- the rewritten goal is not type-correct.
  exact h2

end AInfinityAlgCat

end TauCeti
