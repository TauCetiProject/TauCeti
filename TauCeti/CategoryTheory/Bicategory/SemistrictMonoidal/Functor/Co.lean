/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor.Co
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Co
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor

/-! # Structure-preserving maps on 2-cell duals of Gray monoids

The dual of a structure-preserving map uses the canonical strict pseudofunctor
dual. Its tensorator equation uses the original inverse tensorator, retaining
the nontrivial interchanger. Dualization preserves identity maps and composition.

## References

* C. Schommer-Pries, *The classification of two-dimensional extended topological
  field theories*, arXiv:1112.1000v2, §2.3.
-/

public section

namespace TauCeti.SemistrictMonoidalFunctor

open CategoryTheory Bicategory Opposite TauCeti.Bicategory SemistrictMonoidal

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SemistrictMonoidal B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SemistrictMonoidal C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [SemistrictMonoidal D]

/-- Dualize a structure-preserving map, using the inverse tensorator equation. -/
def co (F : SemistrictMonoidalFunctor B C) : SemistrictMonoidalFunctor (Co B) (Co C) where
  toStrictPseudofunctor := F.toStrictPseudofunctor.co
  obj_tensorObj a b := by
    rw [StrictPseudofunctor.co_toPseudofunctor]
    simpa only [Pseudofunctor.co_obj, unco_tensorObj] using!
      congrArg Co.co (F.obj_tensorObj a.unco b.unco)
  obj_tensorUnit := by
    rw [StrictPseudofunctor.co_toPseudofunctor]
    simpa only [Pseudofunctor.co_obj, unco_tensorUnit] using!
      congrArg Co.co F.obj_tensorUnit
  map_tensorLeftMap := by
    intro a t t' g
    rw [StrictPseudofunctor.co_toPseudofunctor]
    -- The dual tensor map is definitionally the opposite of the original map.
    simpa only [Pseudofunctor.co_obj,
      Pseudofunctor.co_map, unop_tensorLeftMap] using!
      Opposite.op_heq (F.map_tensorLeftMap a.unco (unop g))
  map_tensorRightMap := by
    intro s s' f b
    rw [StrictPseudofunctor.co_toPseudofunctor]
    simpa only [Pseudofunctor.co_obj,
      Pseudofunctor.co_map, unop_tensorRightMap] using!
      Opposite.op_heq (F.map_tensorRightMap (unop f) b.unco)
  map₂_tensorLeftMap₂ := by
    intro a t t' g g' η
    rw [StrictPseudofunctor.co_toPseudofunctor]
    simpa only [Pseudofunctor.co_obj,
      Pseudofunctor.co_map, Pseudofunctor.co_map₂,
      unop_tensorLeftMap, unop_tensorLeftMap₂] using!
      Opposite.op_heq (F.map₂_tensorLeftMap₂ a.unco η.unop)
  map₂_tensorRightMap₂ := by
    intro s s' f f' η b
    rw [StrictPseudofunctor.co_toPseudofunctor]
    simpa only [Pseudofunctor.co_obj,
      Pseudofunctor.co_map, Pseudofunctor.co_map₂,
      unop_tensorRightMap, unop_tensorRightMap₂] using!
      Opposite.op_heq (F.map₂_tensorRightMap₂ η.unop b.unco)
  map₂_tensorator_hom := by
    intro s t s' t' f g
    rw [StrictPseudofunctor.co_toPseudofunctor]
    -- Reversing two-cells changes the dual tensorator hom to the original inverse.
    simpa only [Pseudofunctor.co_map₂, Pseudofunctor.co_map, Pseudofunctor.co_obj,
      Co.unop_comp₁, unop_tensorLeftMap, unop_tensorRightMap,
      unop_tensorator_hom] using!
      Opposite.op_heq (F.map₂_tensorator_inv (unop f) (unop g))

/-- The underlying strict 2-functor is the canonical strict dual. -/
@[simp]
theorem co_toStrictPseudofunctor (F : SemistrictMonoidalFunctor B C) :
    F.co.toStrictPseudofunctor = F.toStrictPseudofunctor.co := (rfl)

/-- Dualization preserves the identity structure-preserving map. -/
@[simp]
theorem co_id : (id B).co = id (Co B) := by
  apply ext
  simpa only [co_toStrictPseudofunctor, id_toStrictPseudofunctor] using
    (StrictPseudofunctor.co_id (B := B))

/-- Dualization preserves composition of structure-preserving maps. -/
@[simp]
theorem co_comp (F : SemistrictMonoidalFunctor B C) (G : SemistrictMonoidalFunctor C D) :
    (F.comp G).co = F.co.comp G.co := by
  apply ext
  simpa only [co_toStrictPseudofunctor, comp_toStrictPseudofunctor] using
    (StrictPseudofunctor.co_comp F.toStrictPseudofunctor G.toStrictPseudofunctor)

end TauCeti.SemistrictMonoidalFunctor
