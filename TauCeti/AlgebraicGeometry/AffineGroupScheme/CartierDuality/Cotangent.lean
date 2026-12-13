/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree

/-!
# Conormal modules of finite locally free affine group schemes

`FiniteLocallyFreeCommAffineGroupSchemeCat.cotangentSpaceFunctor` uses the coordinate Hopf
algebra from the finite locally free Hopf–spectrum anti-equivalence and
`Bialgebra.CotangentSpace` to take the augmentation ideal modulo its square.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

-- The statement of `cotangentSpaceFunctor_map_hom_cotangentMap` needs the body visible
-- to identify the object carriers with the coordinate cotangent spaces without transport.
/-- The contravariant conormal functor over `Spec R`. On objects it takes the cotangent space
at the counit of `coordinateHopfAlgebra`; on morphisms it takes the linear map induced by
the pullback of coordinate Hopf algebras. -/
@[expose]
noncomputable def cotangentSpaceFunctor (R : Type u) [CommRing R] :
    (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))ᵒᵖ ⥤ ModuleCat.{u} R :=
  let coordinates :=
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.inverse
  { obj G := ModuleCat.of R (Bialgebra.CotangentSpace R (coordinates.obj G))
    map f := ModuleCat.ofHom (Bialgebra.cotangentSpaceMap
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordinates.map f)))
    map_id := fun G => by
      have h : coordinates.map (𝟙 G) = 𝟙 (coordinates.obj G) := coordinates.map_id G
      simp only [h, FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id,
        Bialgebra.cotangentSpaceMap_id, ModuleCat.ofHom_id]
    map_comp := fun f g => by
      have h : coordinates.map (f ≫ g) = coordinates.map f ≫ coordinates.map g :=
        coordinates.map_comp f g
      simp only [h, FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
        Bialgebra.cotangentSpaceMap_comp, ModuleCat.ofHom_comp] }

/-- The conormal module of `G` is the cotangent space of its `coordinateHopfAlgebra`. -/
lemma cotangentSpaceFunctor_obj {R : Type u} [CommRing R]
    (G : (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))ᵒᵖ) :
    (cotangentSpaceFunctor R).obj G =
      ModuleCat.of R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R G.unop)) := (rfl)

/-- Under the object identifications `cotangentSpaceFunctor_obj`, the conormal map is
`Bialgebra.cotangentSpaceMap` of the pullback of coordinate Hopf algebras. -/
lemma cotangentSpaceFunctor_map {R : Type u} [CommRing R]
    {G H : (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))ᵒᵖ} (f : G ⟶ H) :
    (cotangentSpaceFunctor R).map f =
      eqToHom (cotangentSpaceFunctor_obj G) ≫
        ModuleCat.ofHom (Bialgebra.cotangentSpaceMap
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom ((
            finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
              R).rightOp.inverse.map f))) ≫
        eqToHom (cotangentSpaceFunctor_obj H).symm := (rfl)

/-- The underlying linear map of the conormal map is `Bialgebra.cotangentSpaceMap` of the pullback
of coordinate Hopf algebras; the object identifications of `cotangentSpaceFunctor_map` are
definitional. -/
lemma cotangentSpaceFunctor_map_hom {R : Type u} [CommRing R]
    {G H : (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))ᵒᵖ} (f : G ⟶ H) :
    ((cotangentSpaceFunctor R).map f).hom =
      Bialgebra.cotangentSpaceMap
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom ((
          finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
            R).rightOp.inverse.map f)) := (rfl)

/-- The conormal map sends the cotangent class of a coordinate to the cotangent class of
its pullback. The `simp↓` rule fires before simplification expands the coordinate Hopf
algebra of the source. -/
@[simp↓]
lemma cotangentSpaceFunctor_map_hom_cotangentMap {R : Type u} [CommRing R]
    {G H : (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))ᵒᵖ} (f : G ⟶ H)
    (a : coordinateHopfAlgebra R G.unop) :
    ((cotangentSpaceFunctor R).map f).hom
        (Bialgebra.cotangentMap R (coordinateHopfAlgebra R G.unop) a) =
      Bialgebra.cotangentMap R (coordinateHopfAlgebra R H.unop)
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom ((
          finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
            R).rightOp.inverse.map f) a) :=
  Bialgebra.cotangentSpaceMap_cotangentMap _ a

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
