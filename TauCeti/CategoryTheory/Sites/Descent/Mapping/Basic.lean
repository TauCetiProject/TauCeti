/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Comma.Over.FiberProduct
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import TauCeti.CategoryTheory.Comma.Over.Post
import TauCeti.CategoryTheory.Sites.Descent.Precomposition
import TauCeti.CategoryTheory.Sites.Over.Pullback

/-!
# Mapping stacks out of an object over a base

Let `C` be a category with pullbacks, `B : C`, and let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a
pseudofunctor. For an object `X` over `B`, the pseudofunctor
`CategoryTheory.Pseudofunctor.mapping F X` on `Over B` has as fibre over `T` the fibre of `F` over
the fibre product `T ×_B X`. By the 2-Yoneda lemma, which is not used here, this is the category of
morphisms from `T ×_B X` to `F`. For instance, if `F` is the stack of vector bundles of rank `n` and
`X` is a curve over `B`, it is the stack of vector bundles of rank `n` on `X`.

If `F` is a stack for a topology `J` on `C`, then `mapping F X` is a stack for the topology that
`J` induces on `Over B` (`CategoryTheory.Pseudofunctor.isStack_mapping`). Base change
`T ↦ T ×_B X` is not an equivalence on slices, but it preserves covers and pullbacks, which is
enough for a stack to restrict along it.

A morphism `i : N ⟶ X` over `B` gives the restriction
`CategoryTheory.Pseudofunctor.mappingRestrict F i : mapping F X ⟶ mapping F N`, by pulling back
along `T ×_B N ⟶ T ×_B X`. Restrictions are functorial up to the isomorphisms
`CategoryTheory.Pseudofunctor.mappingRestrictId` and
`CategoryTheory.Pseudofunctor.mappingRestrictComp`, which are the unit and composition comparisons
of `F`, and compatible with commutative squares by
`CategoryTheory.Pseudofunctor.mappingRestrictIsoOfCommSq`.

## References

* Martin Olsson, *Hom-stacks and restriction of scalars*, Duke Math. J. 134 (2006), 139–164.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe v' v u' u

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {B : C}
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- The mapping pseudofunctor from an object `X` over `B` to a pseudofunctor `F`: its fibre over an
object `T` over `B` is the fibre of `F` over `T ×_B X`. -/
@[expose]
noncomputable def mapping (X : Over B) : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{v', u'} :=
  ((Over.fiberProduct B).obj X).op.toPseudofunctor.comp F

/-- The fibre of the mapping pseudofunctor over `T` is the fibre of `F` over `T ×_B X`. -/
@[simp]
lemma mapping_obj (X : Over B) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mapping F X).obj T = F.obj (.mk (op (((Over.fiberProduct B).obj X).obj T.as.unop))) :=
  (rfl)

/-- The mapping pseudofunctor pulls back along `g : T' ⟶ T` by pulling back `F` along
`T' ×_B X ⟶ T ×_B X`. -/
@[simp]
lemma mapping_map (X : Over B) {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    (mapping F X).map g = F.map (((Over.fiberProduct B).obj X).map g.as.unop).op.toLoc :=
  (rfl)

/-- The unit comparisons of the mapping pseudofunctor are those of `F`. -/
lemma mapping_mapId (X : Over B) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mapping F X).mapId T =
      F.mapId' (((Over.fiberProduct B).obj X).map (𝟙 T.as.unop)).op.toLoc
        (by rw [CategoryTheory.Functor.map_id]; rfl) :=
  Pseudofunctor.comp_mapId_eq_mapId' _ F T

/-- The composition comparisons of the mapping pseudofunctor are those of `F`. -/
lemma mapping_mapComp (X : Over B) {T T' T'' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T')
    (h : T' ⟶ T'') :
    (mapping F X).mapComp g h =
      F.mapComp' (((Over.fiberProduct B).obj X).map g.as.unop).op.toLoc
        (((Over.fiberProduct B).obj X).map h.as.unop).op.toLoc
        (((Over.fiberProduct B).obj X).map (h.as.unop ≫ g.as.unop)).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Functor.map_comp]) :=
  Pseudofunctor.comp_mapComp_eq_mapComp' _ F g h

/-- The fibres of the mapping pseudofunctor into a pseudofunctor in groupoids are groupoids. -/
instance isGroupoid_mapping_obj [∀ U, IsGroupoid (F.obj U)] (X : Over B)
    (T : LocallyDiscrete (Over B)ᵒᵖ) : IsGroupoid ((mapping F X).obj T) := by
  rw [mapping_obj]
  infer_instance

section Stack

variable (J : GrothendieckTopology C)

/-- The mapping pseudofunctor into a prestack is a prestack. -/
instance isPrestack_mapping [F.IsPrestack J] (X : Over B) :
    (mapping F X).IsPrestack (J.over B) :=
  isPrestack_comp_of_flat_post F (J.coverPreserving_fiberProduct_obj X)

/-- **Mapping stacks.** The mapping pseudofunctor into a stack is a stack. -/
instance isStack_mapping [F.IsStack J] (X : Over B) : (mapping F X).IsStack (J.over B) :=
  isStack_comp F (J.coverPreserving_fiberProduct_obj X)

end Stack

section Restrict

variable {N N' X : Over B}

/-- Restriction of families of morphisms from `X` to `F` along `i : N ⟶ X`. Over `T` it is the
pullback of `F` along `T ×_B N ⟶ T ×_B X`. -/
@[expose]
noncomputable def mappingRestrict (i : N ⟶ X) : mapping F X ⟶ mapping F N :=
  F.mapNatTrans (NatTrans.op ((Over.fiberProduct B).map i))

/-- Over `T`, restriction along `i : N ⟶ X` is the pullback of `F` along
`T ×_B N ⟶ T ×_B X`. -/
@[simp]
lemma mappingRestrict_app (i : N ⟶ X) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingRestrict F i).app T =
      F.map (((Over.fiberProduct B).map i).app T.as.unop).op.toLoc :=
  F.mapNatTrans_app _ T

/-- Restriction along `i : N ⟶ X` commutes with pullback along `g : T' ⟶ T`, by the comparison
isomorphism of `F` for the square of fibre products formed by `T' ×_B N` and `T ×_B X`. -/
@[simp]
lemma mappingRestrict_naturality (i : N ⟶ X) {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    (mappingRestrict F i).naturality g =
      F.isoMapOfCommSq
        (CommSq.mk ((NatTrans.op ((Over.fiberProduct B).map i)).naturality g.as)).toLoc :=
  F.mapNatTrans_naturality _ g

/-- Restriction along the identity is isomorphic to the identity, by the unit comparisons
of `F`. -/
noncomputable def mappingRestrictId (X : Over B) : mappingRestrict F (𝟙 X) ≅ 𝟙 (mapping F X) :=
  F.mapNatTransId' _ (by simp)

/-- Restriction along a composite `j ≫ i = k` is isomorphic to restriction along `i` followed by
restriction along `j`, by the composition comparisons of `F`. -/
noncomputable def mappingRestrictComp (j : N' ⟶ N) (i : N ⟶ X) (k : N' ⟶ X) (h : j ≫ i = k) :
    mappingRestrict F k ≅ mappingRestrict F i ≫ mappingRestrict F j :=
  F.mapNatTransComp' _ _ _ (by rw [← h, Functor.map_comp]; rfl)

/-- The components of `mappingRestrictId` are unit comparisons of `F`. -/
@[simp]
lemma mappingRestrictId_hom_as_app (X : Over B) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingRestrictId F X).hom.as.app T =
      (F.mapId' (((Over.fiberProduct B).map (𝟙 X)).app T.as.unop).op.toLoc
        (by rw [CategoryTheory.Functor.map_id]; rfl)).hom :=
  F.mapNatTransId'_hom_as_app _ _ T

/-- The components of the inverse of `mappingRestrictId` are inverse unit comparisons of `F`. -/
@[simp]
lemma mappingRestrictId_inv_as_app (X : Over B) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingRestrictId F X).inv.as.app T =
      (F.mapId' (((Over.fiberProduct B).map (𝟙 X)).app T.as.unop).op.toLoc
        (by rw [CategoryTheory.Functor.map_id]; rfl)).inv :=
  F.mapNatTransId'_inv_as_app _ _ T

/-- The components of `mappingRestrictComp` are composition comparisons of `F`. -/
@[simp]
lemma mappingRestrictComp_hom_as_app (j : N' ⟶ N) (i : N ⟶ X) (k : N' ⟶ X) (h : j ≫ i = k)
    (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingRestrictComp F j i k h).hom.as.app T =
      (F.mapComp' (((Over.fiberProduct B).map i).app T.as.unop).op.toLoc
        (((Over.fiberProduct B).map j).app T.as.unop).op.toLoc
        (((Over.fiberProduct B).map k).app T.as.unop).op.toLoc (by
          rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← NatTrans.comp_app, ← Functor.map_comp,
            h])).hom :=
  F.mapNatTransComp'_hom_as_app _ _ _ _ T

/-- The components of the inverse of `mappingRestrictComp` are inverse composition comparisons
of `F`. -/
@[simp]
lemma mappingRestrictComp_inv_as_app (j : N' ⟶ N) (i : N ⟶ X) (k : N' ⟶ X) (h : j ≫ i = k)
    (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingRestrictComp F j i k h).inv.as.app T =
      (F.mapComp' (((Over.fiberProduct B).map i).app T.as.unop).op.toLoc
        (((Over.fiberProduct B).map j).app T.as.unop).op.toLoc
        (((Over.fiberProduct B).map k).app T.as.unop).op.toLoc (by
          rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← NatTrans.comp_app, ← Functor.map_comp,
            h])).inv :=
  F.mapNatTransComp'_inv_as_app _ _ _ _ T

/-- For a commutative square `t ≫ r = l ≫ b` over `B`, restriction along `r` and then along `t` is
isomorphic to restriction along `b` and then along `l`, by the comparison isomorphisms of `F`. -/
noncomputable def mappingRestrictIsoOfCommSq {W Y Z : Over B} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z}
    {b : Y ⟶ Z} (sq : CommSq t l r b) :
    mappingRestrict F r ≫ mappingRestrict F t ≅ mappingRestrict F b ≫ mappingRestrict F l :=
  F.mapNatTransIsoOfCommSq
    ⟨congrArg NatTrans.op (sq.map (Over.fiberProduct B)).w⟩

/-- The components of `mappingRestrictIsoOfCommSq` are the comparisons of `F` for the commutative
squares of fibre products with `T`. -/
@[simp]
lemma mappingRestrictIsoOfCommSq_hom_as_app {W Y Z : Over B} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z}
    {b : Y ⟶ Z} (sq : CommSq t l r b) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingRestrictIsoOfCommSq F sq).hom.as.app T =
      (F.isoMapOfCommSq ((sq.map (Over.fiberProduct B)).map
        ((evaluation _ _).obj T.as.unop)).op.flip.toLoc).hom :=
  F.mapNatTransIsoOfCommSq_hom_as_app _ T

/-- The components of the inverse of `mappingRestrictIsoOfCommSq`, as in
`mappingRestrictIsoOfCommSq_hom_as_app`. -/
@[simp]
lemma mappingRestrictIsoOfCommSq_inv_as_app {W Y Z : Over B} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z}
    {b : Y ⟶ Z} (sq : CommSq t l r b) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingRestrictIsoOfCommSq F sq).inv.as.app T =
      (F.isoMapOfCommSq ((sq.map (Over.fiberProduct B)).map
        ((evaluation _ _).obj T.as.unop)).op.flip.toLoc).inv :=
  F.mapNatTransIsoOfCommSq_inv_as_app _ T

end Restrict

end CategoryTheory.Pseudofunctor
