/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Lifting morphisms from schemes along locally essentially surjective morphisms of stacks

Let `g : Y' ⟶ Y` be an fppf-locally essentially surjective morphism of stacks in groupoids over
schemes. A morphism `T ⟶ Y` from a scheme lifts along `g`, up to isomorphism, on the members of an
fppf covering of `T`
(`TauCeti.AlgebraicGeometry.StackInGroupoids.exists_fppfCover_lift`). This is the definition of
local essential surjectivity on objects
(`TauCeti.AlgebraicGeometry.StackInGroupoids.exists_fppfCover_lift_obj`), translated to morphisms by
the 2-Yoneda lemma.
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

variable {Y Y' : StackInGroupoids.{u}} (g : Hom Y' Y) [g.IsLocallyEssSurj Scheme.fppfTopology]
  {T : Scheme.{u}}

/-- **Lifting objects on an fppf covering.** Let `g : Y' ⟶ Y` be an fppf-locally essentially
surjective morphism of stacks in groupoids and `y` an object of `Y` over a scheme `T`. There is an
fppf covering of `T` on whose members the pullback of `y` is isomorphic to the image of the object
of `Y'` given by a morphism from the member to `Y'`. -/
theorem exists_fppfCover_lift_obj (y : Y.toSchPseudofunctor.obj (.mk (op T))) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ t : Hom (ofScheme (𝒰.X i)) Y',
      Nonempty ((g.app (.mk (op (𝒰.X i)))).toFunctor.obj ((yonedaEquiv (𝒰.X i) Y').functor.obj t) ≅
        (Y.toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.obj y) := by
  obtain ⟨R, hR, hlift⟩ := Pseudofunctor.StrongTrans.IsLocallyEssSurj.exists_covering_lift
    (η := g) (J := Scheme.fppfTopology) y
  -- Instance search does not find the stability properties of `P`, so they are supplied by name.
  let P : MorphismProperty Scheme.{u} := @Flat ⊓ @LocallyOfFinitePresentation
  have : P.IsStableUnderBaseChange := .inf
  have : P.IsMultiplicative := .inf
  obtain ⟨(𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T), hle⟩ :=
    Scheme.exists_cover_of_mem_grothendieckTopology (P := P) hR
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨z, ⟨e⟩⟩ := hlift (𝒰.f i) (hle _ _ ⟨_⟩)
  exact ⟨(yonedaEquiv (𝒰.X i) Y').inverse.obj z,
    ⟨(g.app _).toFunctor.mapIso ((yonedaEquiv (𝒰.X i) Y').counitIso.app z) ≪≫ e⟩⟩

/-- **Lifting on an fppf covering.** Let `g : Y' ⟶ Y` be an fppf-locally essentially surjective
morphism of stacks in groupoids and `y : h_T ⟶ Y` a morphism from a scheme. There is an fppf
covering of `T` on whose members `y` lifts to `Y'`, up to isomorphism. -/
theorem exists_fppfCover_lift (y : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i,
      ∃ t : (ofScheme (𝒰.X i)).toSchPseudofunctor ⟶ Y'.toSchPseudofunctor,
      Nonempty ((ofSheafMap (Scheme.fppfTopology.yoneda.map (𝒰.f i)) :
        (ofScheme (𝒰.X i)).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ y ≅
          t ≫ g) := by
  obtain ⟨𝒰, h⟩ := exists_fppfCover_lift_obj g ((yonedaEquiv T Y).functor.obj y)
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨t, ⟨e⟩⟩ := h i
  rw [ofSheafMap_def]
  exact ⟨t, ⟨(yonedaEquiv _ Y).functor.preimageIso
    (Pseudofunctor.yonedaEvaluationObjCompIso.{u + 1} y (𝒰.f i) ≪≫ e.symm)⟩⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids
