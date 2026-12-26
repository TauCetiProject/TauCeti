/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.PicardStructure
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Monoidal.Functor

/-!
# The Picard structure on the stack `h¹/h⁰`

Let `K` be a presheaf of two-term complexes `d : E⁰ ⟶ E¹` of abelian groups whose quotient groupoids
form a prestack. This file equips the stack `h¹/h⁰(K) = [E¹/E⁰]`
(`Pseudofunctor.quotientGroupoidStack K J`) with its strictly commutative Picard structure, given by
adding sections of `E¹` and labels in `E⁰`, and shows that the morphism `h¹/h⁰(K) ⟶ h¹/h⁰(K')`
induced by a morphism `φ : K ⟶ K'` of complexes is additive.

The addition `h¹/h⁰(K) × h¹/h⁰(K) ⟶ h¹/h⁰(K)`, the zero section and the 2-isomorphisms expressing
additivity of the induced morphisms are then `StrictlyCommPicard.add`, `StrictlyCommPicard.zero`,
`StrictlyCommPicardMap.addIso` and `StrictlyCommPicardMap.zeroIso`.

## Main declarations

* `TauCeti.Stack.quotientGroupoidStack.strictlyCommPicard`: the strictly commutative Picard
  structure on `h¹/h⁰(K)`.
* `TauCeti.Stack.quotientGroupoidStack.strictlyCommPicardMap`: the morphism induced by a morphism of
  complexes is additive.

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor MonoidalCategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.quotientGroupoidStack

open Stackification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (K : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}) {K' : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}} [HasPullbacks C]
  [(quotientGroupoid K).IsPrestack J] [(quotientGroupoid K').IsPrestack J]

/-- The strictly commutative Picard structure on `h¹/h⁰(K)`: the sum of two sections is given by the
sums of their local sections of `E¹` over a common refinement of their covering families. -/
instance strictlyCommPicard : StrictlyCommPicard (quotientGroupoidStack K J) where
  -- The fibres, restriction functors and comparisons of `quotientGroupoidStack K J` are by
  -- definition `Obj`, `Obj.pullFunctor`, `Obj.pullFunctorId` and `Obj.pullFunctorComp`
  -- (`stackification_obj`, `stackification_map_toFunctor`,
  -- `stackification_mapId_hom_toNatTrans_app`, `stackification_mapComp_hom_toNatTrans_app`). They
  -- cannot be rewritten into these forms, since the monoidal structures of the restriction functors
  -- are instance arguments of `ε` and `μ` depending on them, so each field is the corresponding
  -- statement for `Obj`, up to this unfolding.
  monoidalObj X := inferInstanceAs
    (MonoidalCategory (Obj.{v} J (quotientGroupoid K) X.as.unop))
  symmetricObj X := inferInstanceAs
    (SymmetricCategory (Obj.{v} J (quotientGroupoid K) X.as.unop))
  picardObj X := inferInstanceAs
    (PicardGroupoid (Obj.{v} J (quotientGroupoid K) X.as.unop))
  braiding_self_hom x := by exact braiding_self_hom x
  braidedMap f := inferInstanceAs (Obj.pullFunctor.{v} J (quotientGroupoid K) f.as.unop).Braided
  -- The monoidal structures are the fields above. Instance search does not see them here, so `(_)`
  -- takes them from the expected type.
  isMonoidal := @Pseudofunctor.IsMonoidal.mk _ _ _ (_) (_)
    (@PrelaxFunctor.isMonoidal_map₂_of_isLocallyDiscrete _ _ _
      (quotientGroupoidStack K J).toPrelaxFunctor (_) (_))
    (fun X ↦ by exact pullFunctorε_comp_pullFunctorId_hom_app J K X.as.unop)
    (fun x y ↦ by exact pullFunctorμ_comp_pullFunctorId_hom_app x y)
    (fun f g ↦ by exact pullFunctorε_comp_pullFunctorComp_hom_app J K f.as.unop g.as.unop _ rfl)
    (fun f g x y ↦ by
      exact pullFunctorμ_comp_pullFunctorComp_hom_app x y f.as.unop g.as.unop _ rfl)

variable {K}

/-- The morphism `h¹/h⁰(K) ⟶ h¹/h⁰(K')` induced by a morphism `φ : K ⟶ K'` of complexes is
additive. -/
instance strictlyCommPicardMap (φ : K ⟶ K') :
    StrictlyCommPicardMap (quotientGroupoidStackMap φ J) where
  -- As for `strictlyCommPicard`, the components and naturality isomorphisms of
  -- `quotientGroupoidStackMap φ J` are by definition `Obj.mapFunctor` and
  -- `stackificationMapNatIso` (`stackificationMap_app_toFunctor`,
  -- `stackificationMap_naturality_hom_toNatTrans_app`), which cannot be rewritten under `ε` and
  -- `μ`.
  braidedApp X := inferInstanceAs
    (Obj.mapFunctor.{v} J (quotientGroupoidMap φ) X.as.unop).Braided
  ε_comp_naturality_hom_app f := by
    exact mapFunctorε_comp_stackificationMapNatIso_hom_app J φ f.as.unop
  μ_comp_naturality_hom_app f x y := by
    exact mapFunctorμ_comp_stackificationMapNatIso_hom_app x y φ f.as.unop

end TauCeti.Stack.quotientGroupoidStack

end
