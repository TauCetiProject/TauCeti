/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic

/-!
# An affinoid adic space as a complete affinoid open of itself

For a complete Hausdorff sheafy Huber pair `(A, A⁺)`, the identity of `Spa(A, A⁺)` is a complete
affinoid open immersion. `TauCeti.AdicSpace.ofPairCompleteAffinoidOpen` packages it as a
`TauCeti.PreAdicSpace.CompleteAffinoidOpen` of `TauCeti.AdicSpace.ofPair`, with ring `A` and pair
`(A, A⁺)`. Under this chart the map of affinoid opens induced by a morphism of Huber pairs is the
morphism `TauCeti.AdicSpace.comapOfPair` of adic spaces
(`TauCeti.AdicSpace.pairComap_ofPairCompleteAffinoidOpen_comp_hom`).

Criteria that quantify over complete affinoid opens, such as the affinoid criterion for
tilde-limits `TauCeti.AdicSpace.IsTildeLimit.affinoid`, are applied to affinoid adic spaces through
these charts.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.AdicSpace

open Huber PreAdicSpace

universe u

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T2Space A] [IsHuberRing A]
  {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T2Space B] [IsHuberRing B]

/-- The whole of `Spa(A, A⁺)`, as a complete affinoid open of `ofPair S hS`, for a complete
Hausdorff sheafy Huber pair `S = (A, A⁺)`. Its pair of definition is the one chosen by `ofPair`,
and its open immersion is the comparison isomorphism `ofPairIsoOfPresentation`.

This is reducible, like `ofPresentation`, so that its ring and its pair are `A` and `S` when
typing morphisms of Huber pairs into or out of it. -/
abbrev ofPairCompleteAffinoidOpen (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    CompleteAffinoidOpen (ofPair S hS).obj where
  Ring := A
  pair := S
  pairOfDefinition := hS.exists_compatible_isSheaf.choose
  le_plus := hS.exists_compatible_isSheaf.choose_spec.1
  isSheaf := hS.isSheaf _ hS.exists_compatible_isSheaf.choose_spec.1
  hom := (ofPairIsoOfPresentation S hS hS.exists_compatible_isSheaf.choose
    hS.exists_compatible_isSheaf.choose_spec.1).inv.hom
  isOpenImmersion :=
    have : IsIso (ofPairIsoOfPresentation S hS hS.exists_compatible_isSheaf.choose
        hS.exists_compatible_isSheaf.choose_spec.1).inv.hom :=
      inferInstanceAs (IsIso ((ObjectProperty.ι PreAdicSpace.isAdic).map
        (ofPairIsoOfPresentation S hS hS.exists_compatible_isSheaf.choose
          hS.exists_compatible_isSheaf.choose_spec.1).inv))
    inferInstance

/-- The open immersion of the whole chart is surjective: the chart covers `Spa(A, A⁺)`. -/
theorem surjective_ofPairCompleteAffinoidOpen_hom_base (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) :
    Function.Surjective (ofPairCompleteAffinoidOpen S hS).hom.base :=
  (isHomeomorph_hom_base_of_isIso (ofPairIsoOfPresentation S hS
    hS.exists_compatible_isSheaf.choose hS.exists_compatible_isSheaf.choose_spec.1).inv).surjective

/-- On whole charts, the map of complete affinoid opens induced by a morphism of Huber pairs
`φ : (A, A⁺) → (B, B⁺)` is `comapOfPair φ`. -/
@[reassoc]
theorem pairComap_ofPairCompleteAffinoidOpen_comp_hom {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) :
    (ofPairCompleteAffinoidOpen S hS).pairComap (ofPairCompleteAffinoidOpen T hT) φ ≫
        (ofPairCompleteAffinoidOpen S hS).hom =
      (ofPairCompleteAffinoidOpen T hT).hom ≫ (comapOfPair hS hT φ).hom := by
  have h := congrArg (fun f ↦ f.hom) (comapOfPresentation_ofPairIsoOfPresentation_inv hS hT
    hS.exists_compatible_isSheaf.choose hS.exists_compatible_isSheaf.choose_spec.1
    hT.exists_compatible_isSheaf.choose hT.exists_compatible_isSheaf.choose_spec.1 φ)
  simpa only [ObjectProperty.FullSubcategory.comp_hom, comapOfPresentation_hom] using h

end TauCeti.AdicSpace
