/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Intersections of decreasing families of subfunctors are limits

An antitone family `V : α → Subfunctor F` of subfunctors of a type-valued functor `F` is a
contravariant diagram of functors `Antitone.subfunctorDiagram : αᵒᵖ ⥤ C ⥤ Type w`, with the
inclusions as transition maps. For a system of indices `D : J ⥤ α`, with `J` connected, and an upper
bound `m` of it such that `V m` contains the intersection of the `V (D j)`, the functor `V m` is the
limit of the `V (D j)` (`Antitone.isLimitMapConeSubfunctorDiagram`).

The covariant diagram of a monotone family is `OrderHom.subfunctorDiagram`, in
`TauCeti.CategoryTheory.Subfunctor.DirectedUnion`.
-/

public section

open CategoryTheory Limits Opposite

universe w

namespace Antitone

variable {C : Type*} [Category* C] {F : C ⥤ Type w} {α : Type*} [Preorder α]
  {V : α → Subfunctor F} (hV : Antitone V)

/-- The contravariant diagram of functors attached to an antitone family of subfunctors of `F`, with
the inclusions as transition maps. -/
@[expose, simps]
def subfunctorDiagram : αᵒᵖ ⥤ C ⥤ Type w where
  obj a := (V a.unop).toFunctor
  map f := Subfunctor.homOfLe (hV f.unop.le)

/-- The inclusions into `F` of the members of an antitone family of subfunctors of `F`. -/
@[expose, simps]
def subfunctorDiagramι : hV.subfunctorDiagram ⟶ (Functor.const _).obj F where
  app a := (V a.unop).ι

instance (a : αᵒᵖ) : Mono (hV.subfunctorDiagramι.app a) :=
  inferInstanceAs (Mono (V a.unop).ι)

/-- **An intersection of a decreasing family of subfunctors is a limit.** Let `V` be an antitone
family of subfunctors, `D` a system of indices over a connected category and `m` an upper bound of
it. If `V m` contains the intersection of the `V (D j)`, it is their limit. -/
noncomputable def isLimitMapConeSubfunctorDiagram {J : Type*} [Category* J] [IsConnected J]
    {D : J ⥤ α} (m : Cocone D) (hm : ⨅ j, V (D.obj j) ≤ V m.pt) :
    IsLimit (hV.subfunctorDiagram.mapCone m.op) :=
  let π := Functor.whiskerLeft D.op hV.subfunctorDiagramι
  let j₀ : Jᵒᵖ := op (Classical.arbitrary J)
  -- the maps to `F` of a cone over the `V (D j)` agree, the index category being connected
  have key (s : Cone (D.op ⋙ hV.subfunctorDiagram)) (i j : Jᵒᵖ) :
      s.π.app i ≫ π.app i = s.π.app j ≫ π.app j :=
    nat_trans_from_is_connected (s.π ≫ π) i j
  -- by definition, the inclusion into `F` of `Subfunctor.lift f _` is `f`, and that of a transition
  -- map `Subfunctor.homOfLe _` is the inclusion of its source
  { lift s := Subfunctor.lift (s.π.app j₀ ≫ π.app j₀) (by
      refine le_trans (le_iInf fun j ↦ ?_) hm
      rw [key s j₀ (op j)]
      rintro A _ ⟨x, rfl⟩
      -- the map to `F` is the inclusion of `V (D j)` after `s.π.app (op j)`
      exact ((s.π.app (op j)).app A x).property)
    fac s j := (cancel_mono (hV.subfunctorDiagramι.app (D.op.obj j))).1 (key s j₀ j)
    uniq s f hf := (cancel_mono (hV.subfunctorDiagramι.app (op m.pt))).1
      (congrArg (· ≫ π.app j₀) (hf j₀)) }

end Antitone
