/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.PicardStructure
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.MonoidalFunctor

/-!
# The Picard structure on the stack `h¹/h⁰`

Let `K` be a presheaf of two-term complexes `d : E⁰ ⟶ E¹` of abelian groups whose quotient groupoids
form a prestack. This file equips the stack `h¹/h⁰(K) = [E¹/E⁰]`
(`Pseudofunctor.quotientGroupoidStack K J`) with its strictly commutative Picard structure, given by
adding sections of `E¹` and labels in `E⁰`, and shows that the morphism `h¹/h⁰(K) ⟶ h¹/h⁰(K')`
induced by a morphism `φ : K ⟶ K'` of complexes is additive.

The addition `h¹/h⁰(K) × h¹/h⁰(K) ⟶ h¹/h⁰(K)`, the zero section and the 2-isomorphisms expressing
additivity of the induced morphisms are then `StrictPicard.add`, `StrictPicard.zero`,
`StrictPicardMap.addIso` and `StrictPicardMap.zeroIso`.

## Main declarations

* `TauCeti.Stack.quotientGroupoidStack.strictPicard`: the strictly commutative Picard structure on
  `h¹/h⁰(K)`.
* `TauCeti.Stack.quotientGroupoidStack.strictPicardMap`: the morphism induced by a morphism of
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
instance strictPicard : StrictPicard (quotientGroupoidStack K J) where
  monoidalObj X := inferInstanceAs
    (MonoidalCategory (Obj.{v} J (quotientGroupoid K) X.as.unop))
  symmetricObj X := inferInstanceAs
    (SymmetricCategory (Obj.{v} J (quotientGroupoid K) X.as.unop))
  picardObj X := inferInstanceAs
    (PicardGroupoid (Obj.{v} J (quotientGroupoid K) X.as.unop))
  braiding_self_hom x := by exact braiding_self x
  braidedMap f := inferInstanceAs (Obj.pullFunctor.{v} J (quotientGroupoid K) f.as.unop).Braided
  ε_comp_mapId_hom_app X := by exact pullFunctorε_comp_pullFunctorId J K X.as.unop
  μ_comp_mapId_hom_app x y := by exact pullFunctorμ_comp_pullFunctorId x y
  ε_comp_mapComp_hom_app f g := by
    exact pullFunctorε_comp_pullFunctorComp J K f.as.unop g.as.unop _ rfl
  μ_comp_mapComp_hom_app f g x y := by
    exact pullFunctorμ_comp_pullFunctorComp x y f.as.unop g.as.unop _ rfl

variable {K}

/-- The morphism `h¹/h⁰(K) ⟶ h¹/h⁰(K')` induced by a morphism `φ : K ⟶ K'` of complexes is
additive. -/
instance strictPicardMap (φ : K ⟶ K') : StrictPicardMap (quotientGroupoidStackMap φ J) where
  braidedApp X := inferInstanceAs
    (Obj.mapFunctor.{v} J (quotientGroupoidMap φ) X.as.unop).Braided
  ε_comp_naturality_hom_app f := by
    exact mapFunctorε_comp_stackificationMapNatIso J φ f.as.unop
  μ_comp_naturality_hom_app f x y := by
    exact mapFunctorμ_comp_stackificationMapNatIso x y φ f.as.unop

end TauCeti.Stack.quotientGroupoidStack

end
