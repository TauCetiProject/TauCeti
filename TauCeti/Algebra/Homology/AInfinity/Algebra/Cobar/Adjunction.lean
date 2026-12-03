/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Category
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar.TwistingCochain
public import TauCeti.Algebra.Homology.DG.Algebra.Category

/-!
# The `A∞` bar–cobar adjunction

Regarding a differential graded algebra as an `A∞` algebra with `m₁ = d`, `m₂` the product and no
higher operations is a functor `TauCeti.DGAlgCat.toAInfinity : DGAlgCat R ⥤ AInfinityAlgCat R`.
The cobar construction of the bar construction, `A ↦ Ω Tᶜ(sA)`, is a functor
`TauCeti.AInfinityAlgCat.cobarBar` in the other direction, acting on morphisms by
`TauCeti.AInfinityHom.cobarBarMap`.  The bijection `TauCeti.AInfinityAlgebra.cobarBarHomEquiv`
between DG algebra maps `Ω Tᶜ(sA) ⟶ D` and `A∞` morphisms `A ⟶ D` is natural in both variables,
so `cobarBar` is left adjoint to `toAInfinity` (`TauCeti.AInfinityAlgCat.cobarBarAdjunction`).

The unit at `A` is the canonical `A∞` morphism `TauCeti.AInfinityAlgebra.toCobarBar`
(`cobarBarAdjunction_unit_app_hom`).  The counit at a DG algebra `B` is the map `Ω Tᶜ(sB) ⟶ B`
projecting desuspended generators onto single letters and applying the negated Koszul involution
(`cobarBarAdjunction_counit_app_hom_ι`).  The triangle identities and the naturality of the unit
and counit are those of the adjunction.  The adjunction holds for any (not necessarily augmented)
DG algebra and over any commutative ring.

The categories have one carrier universe, which here is `max r u` for a ring `R : Type r`, since
`Ω Tᶜ(sA)` lives in the universe of `R` and `A`.  The unbundled bijection `cobarBarHomEquiv` and
its naturality lemmas in `TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar.TwistingCochain` allow
arbitrary universes.

## Main definitions

* `TauCeti.DGAlgCat.toAInfinity`: DG algebras as `A∞` algebras.
* `TauCeti.AInfinityAlgCat.cobarBar`: the functor `A ↦ Ω Tᶜ(sA)`.
* `TauCeti.AInfinityAlgCat.cobarBarAdjunction`: the adjunction `cobarBar ⊣ toAInfinity`.

## Main results

* `TauCeti.AInfinityAlgCat.cobarBarAdjunction_homEquiv_apply_hom` and
  `TauCeti.AInfinityAlgCat.cobarBarAdjunction_homEquiv_symm_apply_hom`: the adjunction bijection
  is `cobarBarHomEquiv`.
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

namespace DGAlgCat

/-- A differential graded algebra regarded as an `A∞` algebra, with `m₁ = d`, `m₂` the product and
no higher operations; a DG algebra morphism is a strict `A∞` morphism. -/
-- Exposed: without the body, `toAInfinity_map_hom` and the adjunction bijection fail to
-- typecheck (`AInfinityHom (toAInfinity.obj D).str (toAInfinity.obj E).str` is not seen to be
-- the type of `ψ.hom.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom`).
@[expose]
noncomputable def toAInfinity : DGAlgCat.{u} R ⥤ AInfinityAlgCat.{u} R where
  obj D := AInfinityAlgCat.of R D.isDGAlgebra.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  map ψ := AInfinityAlgCat.ofHom ψ.hom.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom
  map_id D := by
    ext1
    simp
  map_comp ψ χ := by
    ext1
    simp

/-- The `A∞` morphism underlying the image of a DG algebra morphism. -/
@[simp]
theorem toAInfinity_map_hom {D E : DGAlgCat.{u} R} (ψ : D ⟶ E) :
    (toAInfinity.map ψ).hom = ψ.hom.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom :=
  AInfinityAlgCat.hom_ofHom _

end DGAlgCat

namespace AInfinityAlgCat

/-- The cobar construction of the bar construction, `A ↦ Ω Tᶜ(sA)`, acting on `A∞` morphisms by
`AInfinityHom.cobarBarMap`. -/
-- Exposed: without the body, `cobarBar_map_hom` and the adjunction bijection fail to typecheck
-- (`f.hom.cobarBarMap` is not seen to be a morphism between the DG algebras `cobarBar.obj X`).
@[expose]
noncomputable def cobarBar : AInfinityAlgCat.{max r u} R ⥤ DGAlgCat.{max r u} R where
  obj X := DGAlgCat.of R X.str.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential
  map f := DGAlgCat.ofHom f.hom.cobarBarMap
  map_id X := by
    ext1
    simp
  map_comp f g := by
    ext1
    simp

/-- The DG algebra morphism underlying the image of an `A∞` morphism. -/
@[simp]
theorem cobarBar_map_hom {X Y : AInfinityAlgCat.{max r u} R} (f : X ⟶ Y) :
    (cobarBar.map f).hom = f.hom.cobarBarMap :=
  DGAlgCat.hom_ofHom _

/-- **The `A∞` bar–cobar adjunction**: `A ↦ Ω Tᶜ(sA)` is left adjoint to regarding a DG algebra
as an `A∞` algebra.  The bijection is `cobarBarHomEquiv`, natural in the DG algebra by
`cobarBarHomEquiv_symm_comp` and in the `A∞` algebra by `cobarBarHomEquiv_comp_right`. -/
noncomputable def cobarBarAdjunction :
    cobarBar.{u} (R := R) ⊣ DGAlgCat.toAInfinity.{max r u} :=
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
  rw [h]
  exact (AInfinityAlgebra.cobarBarHomEquiv_apply_ι _ D.isDGAlgebra _ z).trans
    (congrArg (fun w ↦ -(InternalGrading.ofDecomposition D.grading).koszulTwist 1 w)
      (LinearMap.congr_fun (AInfinityHom.taylor_id (DGAlgCat.toAInfinity.obj D).str) z))

end AInfinityAlgCat

end TauCeti
