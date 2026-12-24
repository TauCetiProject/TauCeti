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

/-!
# Mapping stacks out of an object over a base

Let `C` be a category with pullbacks, `B : C`, and let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a
pseudofunctor. For an object `X` over `B`, the pseudofunctor `TauCeti.Stack.mapping F X` on
`Over B` has as fibre over `T` the fibre of `F` over the fibre product `T ×_B X`. By the 2-Yoneda
lemma, it parametrizes the families, over `T`, of morphisms from `X` to `F`. For instance, if `F` is
the stack of vector bundles of rank `n` and `X` is a curve over `B`, it is the stack of vector
bundles of rank `n` on `X`.

If `F` is a stack for a topology `J` on `C`, then `mapping F X` is a stack for the topology that
`J` induces on `Over B` (`TauCeti.Stack.mapping.isStack`). Base change `T ↦ T ×_B X` is not an
equivalence on slices, but it preserves covers and pullbacks, which is enough for a stack to
restrict along it.

A morphism `i : N ⟶ X` over `B` gives the restriction
`TauCeti.Stack.mappingRestrict F i : mapping F X ⟶ mapping F N`, by pulling back along
`T ×_B N ⟶ T ×_B X`. Restrictions are functorial up to the isomorphisms
`TauCeti.Stack.mappingRestrictId` and `TauCeti.Stack.mappingRestrictComp`, which are the unit and
composition comparisons of `F`.

## References

* Martin Olsson, *Hom-stacks and restriction of scalars*, Duke Math. J. 134 (2006), 139–164.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe v' v u' u

namespace TauCeti.Stack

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
    (T : LocallyDiscrete (Over B)ᵒᵖ) : IsGroupoid ((mapping F X).obj T) :=
  inferInstanceAs (IsGroupoid (F.obj _))

namespace mapping

variable (J : GrothendieckTopology C)

/-- Base change `T ↦ T ×_B X`, as a functor to `C`, preserves covers. -/
private lemma coverPreserving_fiberProduct_obj (X : Over B) :
    CoverPreserving (J.over B) J ((Over.fiberProduct B).obj X) := by
  rw [Over.fiberProduct_obj]
  exact .comp _ _ (J.coverPreserving_overPullback X.hom) (J.over_forget_coverPreserving X.left)

/-- The mapping pseudofunctor into a prestack is a prestack. -/
instance isPrestack [F.IsPrestack J] (X : Over B) : (mapping F X).IsPrestack (J.over B) :=
  Pseudofunctor.isPrestack_comp_of_flat_post F (coverPreserving_fiberProduct_obj J X)

/-- **Mapping stacks.** The mapping pseudofunctor into a stack is a stack. -/
instance isStack [F.IsStack J] (X : Over B) : (mapping F X).IsStack (J.over B) :=
  Pseudofunctor.isStack_comp F (coverPreserving_fiberProduct_obj J X)

end mapping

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

/-- Restriction along the identity is isomorphic to the identity, by the unit comparisons
of `F`. -/
noncomputable def mappingRestrictId (X : Over B) : mappingRestrict F (𝟙 X) ≅ 𝟙 (mapping F X) :=
  eqToIso (congrArg F.mapNatTrans (by simp)) ≪≫ F.mapNatTransId _

/-- Restriction along a composite `j ≫ i = k` is isomorphic to restriction along `i` followed by
restriction along `j`, by the composition comparisons of `F`. -/
noncomputable def mappingRestrictComp (j : N' ⟶ N) (i : N ⟶ X) (k : N' ⟶ X) (h : j ≫ i = k) :
    mappingRestrict F k ≅ mappingRestrict F i ≫ mappingRestrict F j :=
  F.mapNatTransComp' _ _ _ (by rw [← h, Functor.map_comp]; rfl)

/-- The components of the comparison defining `mappingRestrictId`, for a transformation `α` in place
of the restriction along `𝟙 X`, so that the equality `α = 𝟙 _` can be substituted. -/
private lemma mappingRestrictId_hom_inv_as_app (X : Over B) (T : LocallyDiscrete (Over B)ᵒᵖ)
    {α : ((Over.fiberProduct B).obj X).op ⟶ ((Over.fiberProduct B).obj X).op} (hα : α = 𝟙 _) :
    (eqToIso (congrArg F.mapNatTrans hα) ≪≫ F.mapNatTransId _).hom.as.app T =
        (F.mapId' (α.app T.as).toLoc (by rw [hα]; rfl)).hom ∧
      (eqToIso (congrArg F.mapNatTrans hα) ≪≫ F.mapNatTransId _).inv.as.app T =
        (F.mapId' (α.app T.as).toLoc (by rw [hα]; rfl)).inv := by
  subst hα
  rw [eqToIso_refl, Iso.refl_trans]
  exact ⟨F.mapNatTransId_hom_as_app _ T, F.mapNatTransId_inv_as_app _ T⟩

/-- The components of `mappingRestrictId` are unit comparisons of `F`. -/
@[simp]
lemma mappingRestrictId_hom_as_app (X : Over B) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingRestrictId F X).hom.as.app T =
      (F.mapId' (((Over.fiberProduct B).map (𝟙 X)).app T.as.unop).op.toLoc
        (by rw [CategoryTheory.Functor.map_id]; rfl)).hom :=
  (mappingRestrictId_hom_inv_as_app F X T (by rw [CategoryTheory.Functor.map_id]; rfl)).1

/-- The components of the inverse of `mappingRestrictId` are inverse unit comparisons of `F`. -/
@[simp]
lemma mappingRestrictId_inv_as_app (X : Over B) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingRestrictId F X).inv.as.app T =
      (F.mapId' (((Over.fiberProduct B).map (𝟙 X)).app T.as.unop).op.toLoc
        (by rw [CategoryTheory.Functor.map_id]; rfl)).inv :=
  (mappingRestrictId_hom_inv_as_app F X T (by rw [CategoryTheory.Functor.map_id]; rfl)).2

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

end Restrict

end TauCeti.Stack
