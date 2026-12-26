/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Order.Hom.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Directed unions of subfunctors are colimits

A monotone family `S : J →o Subfunctor F` of subfunctors of a type-valued functor `F` is a diagram
of functors `OrderHom.subfunctorDiagram S : J ⥤ C ⥤ Type w` with a cocone
`OrderHom.subfunctorDiagramCocone S` to `F`, formed by the inclusions. If `J` is directed and the
family covers `F`, that is `⨆ j, S j = ⊤`, this cocone is a colimit
(`OrderHom.isColimitSubfunctorDiagramCocone`): colimits of functors are computed objectwise, and a
set is the colimit of the subsets of a directed cover.
-/

public section

open CategoryTheory Limits

universe w w' v u

namespace OrderHom

variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w} {J : Type w'} [Preorder J]
  (S : J →o Subfunctor F)

/-- The diagram of functors attached to a monotone family of subfunctors of `F`, with the
inclusions as transition maps. -/
@[expose, simps]
def subfunctorDiagram : J ⥤ C ⥤ Type w where
  obj j := (S j).toFunctor
  map f := Subfunctor.homOfLe (S.monotone (leOfHom f))

/-- The cocone over the diagram of a monotone family of subfunctors of `F` formed by their
inclusions into `F`. -/
@[expose, simps]
def subfunctorDiagramCocone : Cocone S.subfunctorDiagram where
  pt := F
  ι := { app j := (S j).ι }

/-- **A directed union of subfunctors is a colimit.** If a monotone family of subfunctors of `F`,
indexed by a directed preorder, has supremum `F`, then the inclusions exhibit `F` as the colimit of
the family. -/
noncomputable def isColimitSubfunctorDiagramCocone [IsDirectedOrder J] (hS : ⨆ j, S j = ⊤) :
    IsColimit S.subfunctorDiagramCocone :=
  evaluationJointlyReflectsColimits _ fun A ↦ by
    have hmem (a : F.obj A) : ∃ j, a ∈ (S j).obj A := by
      rw [← Set.mem_iUnion, ← Subfunctor.iSup_obj, hS]
      exact Set.mem_univ a
    refine Types.FilteredColimit.isColimitOf' _ _ (fun a ↦ ?_) fun j a b hab ↦ ?_
    · obtain ⟨j, hj⟩ := hmem a
      exact ⟨j, ⟨a, hj⟩, rfl⟩
    · have h : a = b := Subtype.ext hab
      exact ⟨j, 𝟙 j, by rw [h]⟩

end OrderHom
