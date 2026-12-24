/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finite products in an over category

Let `P` be a morphism property of a category `C` that is stable under base change, holds for
isomorphisms, and is stable under composition with a morphism into a fixed object `S`. Then for a
finite family `Z` of objects of `Over S` whose structure morphisms are in `P`, the structure
morphism of the product `∏ᶜ Z` is in `P` (`CategoryTheory.MorphismProperty.over_pi_hom`). The
objects of `Over S` with structure morphism in `P` form Mathlib's object property `P.overObj`, so
by `ObjectProperty.IsClosedUnderFiniteProducts.mk'` it suffices that it contains a terminal object,
Mathlib's `Over.closedUnderLimitsOfShape_discrete_empty`, and is closed under binary products
(`CategoryTheory.MorphismProperty.isClosedUnderBinaryProducts_overObj`): a binary product in
`Over S` is a pullback over `S` (`CategoryTheory.Over.isPullback_of_binaryFan_isLimit`), so its
structure morphism is a base change followed by a structure morphism.

The composition hypothesis is stated only for morphisms into `S`, so that it covers properties
such as projectivity, which is stable under composition over a quasi-compact quasi-separated base.

## Attribution

`CategoryTheory.MorphismProperty.over_pi_hom` generalises
`New.Variety.HasProjEmbedding.of_isClosedImmersion_pi` in
`src/Lib/General/Geometry/SerreTheorem.lean` of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), the case of projective embeddings.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type*} [Category* C] {S : C}
  (P : MorphismProperty C) [P.IsStableUnderBaseChange]

/-- **Binary products in `Over S`.** If `P` is stable under base change and under composition with
morphisms into `S`, then the objects of `Over S` whose structure morphisms are in `P` are closed
under binary products: the product of `Y` and `Z` is the base change of `Z` along `Y.hom`
(`CategoryTheory.Over.prodLeftIsoPullback`), followed by `Y.hom`. -/
theorem isClosedUnderBinaryProducts_overObj
    (hcomp : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ S), P f → P g → P (f ≫ g)) :
    (P.overObj (X := S)).IsClosedUnderBinaryProducts := by
  refine .mk' ?_
  rintro _ ⟨F, hF⟩
  -- the limit cone of `F`, as a binary fan of `F.obj ⟨.left⟩` and `F.obj ⟨.right⟩`
  let c : BinaryFan (F.obj ⟨.left⟩) (F.obj ⟨.right⟩) :=
    (Cone.postcompose (diagramIsoPair F).hom).obj (limit.cone F)
  have hc : IsLimit c := (IsLimit.postcomposeHomEquiv (diagramIsoPair F) _).symm (limit.isLimit F)
  have hpt : P c.pt.hom := by
    rw [← CategoryTheory.Over.w c.fst]
    exact hcomp _ _ (P.of_isPullback (Over.isPullback_of_binaryFan_isLimit c hc).flip
      (hF ⟨.right⟩)) (hF ⟨.left⟩)
  -- the cone point of `c` is `limit F` by definition of `Cone.postcompose`
  exact hpt

/-- **Finite products in `Over S`.** If `P` is stable under base change, holds for isomorphisms
and is stable under composition with morphisms into `S`, then the structure morphism of a finite
product in `Over S` of objects whose structure morphisms are in `P` is in `P`. -/
theorem over_pi_hom [HasFiniteProducts (Over S)] {J : Type*} [Finite J] (Z : J → Over S)
    (hiso : isomorphisms C ≤ P)
    (hcomp : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ S), P f → P g → P (f ≫ g))
    (h : ∀ j, P (Z j).hom) : P (∏ᶜ Z).hom := by
  have : P.ContainsIdentities := ⟨fun X ↦ hiso _ (isomorphisms.infer_property (𝟙 X))⟩
  have := P.isClosedUnderBinaryProducts_overObj hcomp
  have := ObjectProperty.IsClosedUnderFiniteProducts.mk' (P := P.overObj (X := S))
  exact (P.overObj (X := S)).prop_product h

end CategoryTheory.MorphismProperty
