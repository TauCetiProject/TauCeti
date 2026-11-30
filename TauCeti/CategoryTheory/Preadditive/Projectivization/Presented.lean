/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Basic
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic

import Mathlib.CategoryTheory.Preadditive.Yoneda.Projective
import TauCeti.CategoryTheory.Idempotents.Basic

/-!
# Projectivization on objects presented by `add P`

Let `C` be a preadditive category with finite biproducts and `P` an object of `C`. Projectivization
(`TauCeti.CategoryTheory.Preadditive.Projectivization.Basic`) identifies the additive closure
`add P` (`TauCeti.additiveClosure P`) with the finitely generated projective `(End P)ᵐᵒᵖ`-modules
via `Hom(P, -)` (`CategoryTheory.preadditiveCoyonedaObj P`). This file extends that correspondence
to objects admitting a presentation (a cokernel presentation) by `add P` and to finitely presented
`(End P)ᵐᵒᵖ`-modules:

* if `C` has cokernels and `Hom(P, -)` preserves cokernels, every finitely presented
  `(End P)ᵐᵒᵖ`-module is isomorphic to `Hom(P, X)` for some `X : C`
  (`TauCeti.finitePresentationModules_le_essImage`);
* if `Hom(P, -)` preserves cokernels and `X` has a presentation by `add P`, then `Hom(P, X)` is a
  finitely presented `(End P)ᵐᵒᵖ`-module
  (`TauCeti.finitePresentationModules_preadditiveCoyonedaObj_obj`);
* if `P` is projective and `X` has a presentation by `add P`, then `Hom(P, -)` is bijective on
  morphisms `X ⟶ Y` for every `Y : C` (`TauCeti.preadditiveCoyonedaObj_map_bijective_of_presented`).

## Main results

* `TauCeti.finitePresentationModules_le_essImage`: essential surjectivity of `Hom(P, -)` onto
  finitely presented `(End P)ᵐᵒᵖ`-modules when `C` has cokernels and `Hom(P, -)` preserves them.
* `TauCeti.finitePresentationModules_preadditiveCoyonedaObj_obj`: `Hom(P, X)` is finitely
  presented when `X` has a presentation by `add P` and `Hom(P, -)` preserves cokernels.
* `TauCeti.preadditiveCoyonedaObj_map_bijective_of_presented`: `Hom(P, -)` is bijective on
  `X ⟶ Y` when `P` is projective and `X` has a presentation by `add P`.

## References

* Henning Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Proposition 2.3 and Proposition 3.10.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section II.2.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- For an object `P` of a preadditive category `C` with finite biproducts and cokernels such that
`Hom(P, -)` preserves cokernels, every finitely presented `(End P)ᵐᵒᵖ`-module is isomorphic to
`Hom(P, X)` for some `X : C`. -/
theorem finitePresentationModules_le_essImage [HasCokernels C]
    (P : C) [∀ {X Y : C} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (preadditiveCoyonedaObj P)] :
    finitePresentationModules (End P)ᵐᵒᵖ ≤ (preadditiveCoyonedaObj P).essImage := by
  have := Idempotents.isIdempotentComplete_of_hasCokernels C
  intro M hM
  rw [← presented_finiteProjectiveModules (End P)ᵐᵒᵖ] at hM
  obtain @⟨A₀, A₁, α, c, hc, hA₀, hA₁⟩ := hM
  let F := projectivizationFunctor P
  let iso (A : (finiteProjectiveModules (End P)ᵐᵒᵖ).FullSubcategory) :
      (preadditiveCoyonedaObj P).obj (F.objPreimage A).obj ≅ A.obj :=
    (projectivizationFunctorCompιIso (M := P)).symm.app (F.objPreimage A) ≪≫
      (finiteProjectiveModules (End P)ᵐᵒᵖ).ι.mapIso (F.objObjPreimageIso A)
  let Q₀ := F.objPreimage ⟨A₀, hA₀⟩
  let Q₁ := F.objPreimage ⟨A₁, hA₁⟩
  let e₀ : (preadditiveCoyonedaObj P).obj Q₀.obj ≅ A₀ := iso ⟨A₀, hA₀⟩
  let e₁ : (preadditiveCoyonedaObj P).obj Q₁.obj ≅ A₁ := iso ⟨A₁, hA₁⟩
  obtain ⟨u, hu⟩ := (TauCeti.preadditiveCoyonedaObj_map_bijective Q₀.property Q₁.obj).2
    (e₀.hom ≫ α ≫ e₁.inv)
  have hu' : (preadditiveCoyonedaObj P).map u ≫ e₁.hom = e₀.hom ≫ α := by
    rw [hu]
    simp [Category.assoc]
  refine ⟨cokernel u, ⟨?_⟩⟩
  exact PreservesCokernel.iso (preadditiveCoyonedaObj P) u ≪≫
    cokernel.mapIso _ α e₀ e₁ hu' ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso hc

/-- For an object `P` of a preadditive category `C` with finite biproducts such that `Hom(P, -)`
preserves cokernels, and any object `X` having a presentation by `add P`, `Hom(P, X)` is a finitely
presented `(End P)ᵐᵒᵖ`-module. -/
theorem finitePresentationModules_preadditiveCoyonedaObj_obj (P : C)
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (preadditiveCoyonedaObj P)]
    {X : C} (hX : (additiveClosure P).presented X) :
    finitePresentationModules (End P)ᵐᵒᵖ ((preadditiveCoyonedaObj P).obj X) := by
  rw [← presented_finiteProjectiveModules (End P)ᵐᵒᵖ]
  obtain @⟨Q₀, Q₁, u, c, hc, hQ₀, hQ₁⟩ := hX
  let hc' : IsColimit (CokernelCofork.ofπ c.π c.condition) :=
    IsColimit.ofIsoColimit hc (Cofork.ext (Iso.refl _))
  exact MorphismProperty.cokernels.of_isColimit ((preadditiveCoyonedaObj P).map u) _
    (isColimitCoforkMapOfIsColimit' (preadditiveCoyonedaObj P) c.condition hc')
    ⟨finiteProjectiveModules_preadditiveCoyonedaObj_obj hQ₀,
      finiteProjectiveModules_preadditiveCoyonedaObj_obj hQ₁⟩

/-- For a projective object `P` of a preadditive category `C` with finite biproducts and an object
`X` having a presentation by `add P`, `Hom(P, -)` is bijective on morphisms `X ⟶ Y` for any
object `Y` of `C`. -/
theorem preadditiveCoyonedaObj_map_bijective_of_presented {P : C} [Projective P] {X : C}
    (hX : (additiveClosure P).presented X) (Y : C) :
    Function.Bijective ((preadditiveCoyonedaObj P).map : (X ⟶ Y) → _) := by
  have := (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyonedaObj P).mp ‹_›
  obtain @⟨Q₀, Q₁, u, c, hc, hQ₀, hQ₁⟩ := hX
  have hepi : Epi c.π := Cofork.IsColimit.epi hc
  refine ⟨fun f g h ↦ (cancel_epi c.π).mp ?_, fun φ ↦ ?_⟩
  · exact (TauCeti.preadditiveCoyonedaObj_map_bijective hQ₁ Y).1 <| by
      simp only [Functor.map_comp, h]
  · obtain ⟨h, hh⟩ := (TauCeti.preadditiveCoyonedaObj_map_bijective hQ₁ Y).2
      ((preadditiveCoyonedaObj P).map c.π ≫ φ)
    have hzero : (preadditiveCoyonedaObj P).map u ≫ (preadditiveCoyonedaObj P).map c.π = 0 := by
      rw [← Functor.map_comp, CokernelCofork.condition, Functor.map_zero]
    have huh : u ≫ h = 0 := (TauCeti.preadditiveCoyonedaObj_map_bijective hQ₀ Y).1 <| by
      simp only [Functor.map_comp, hh, reassoc_of% hzero, Limits.zero_comp, Functor.map_zero]
    obtain ⟨f, hf⟩ := CokernelCofork.IsColimit.desc' hc h huh
    refine ⟨f, (cancel_epi ((preadditiveCoyonedaObj P).map c.π)).mp ?_⟩
    rw [← Functor.map_comp, hf, hh]

end TauCeti
