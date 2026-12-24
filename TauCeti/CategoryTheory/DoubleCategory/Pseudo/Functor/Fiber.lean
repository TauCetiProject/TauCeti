/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import TauCeti.CategoryTheory.FiberedCategory.Fiber

/-!
# Action of prelax double functors on fibers of `srcTgt`

A prelax double functor `F : PrelaxDoubleFunctor D E` induces a strictly commuting square
`F.mapLooseArrow_comp_srcTgt` between the source–target projections `srcTgt D` and `srcTgt E`.
Its restriction to the fiber over `(a, b)` agrees strictly with `F.mapHomFunctor a b` under the
canonical identifications between fibers of `srcTgt` and the globular hom-categories `LooseHom`.

## Main results

* `TauCeti.PrelaxDoubleFunctor.looseHomToFiber_comp_mapSquare` and
  `TauCeti.PrelaxDoubleFunctor.mapSquare_comp_fiberToLooseHom`: strict intertwining identities
  between `Functor.Fiber.mapSquare` and `F.mapHomFunctor`.
* `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapSquare_iff`: the induced fiber functor over
  `(a, b)` is an equivalence iff `F.mapHomFunctor a b` is an equivalence.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti.PrelaxDoubleFunctor

open CategoryTheory PseudoDoubleCategoryStruct

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Under `LooseArrow.looseHomToFiber`, the fiber functor induced by `F.mapLooseArrow` over
`(a, b)` equals `F.mapHomFunctor a b`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) :=
  Functor.hext (fun _ => rfl) fun _ _ α =>
    LooseArrow.fiber_hom_hext rfl rfl
      (heq_of_eq (F.map_id a)) (heq_of_eq (F.map_id b))
      (by
        -- `Subtype.val` and `Functor.Fiber.mapSquare` hide the underlying cell maps under
        -- dependent fiber types; state them directly so `mapGlobular_def` can rewrite.
        change F.mapCell α ≍ F.mapGlobular α
        rw [PrelaxDoubleFunctor.mapGlobular_def]
        exact (Cell.cast_heq _ _ _).symm)

/-- Under `LooseArrow.fiberToLooseHom`, the fiber functor induced by `F.mapLooseArrow` over
`(a, b)` equals `F.mapHomFunctor a b`. -/
theorem mapSquare_comp_fiberToLooseHom (F : PrelaxDoubleFunctor D E) (a b : D) :
    Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) =
      LooseArrow.fiberToLooseHom a b ⋙ F.mapHomFunctor a b := by
  calc
    Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)
      = (LooseArrow.fiberToLooseHom a b ⋙ LooseArrow.looseHomToFiber a b) ⋙
          Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
          LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := by
          rw [LooseArrow.fiberToLooseHom_comp_looseHomToFiber]; rfl
    _ = LooseArrow.fiberToLooseHom a b ⋙
          (LooseArrow.looseHomToFiber a b ⋙
            Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)) ⋙
          LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := rfl
    _ = LooseArrow.fiberToLooseHom a b ⋙
          (F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)) ⋙
          LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := by
          rw [F.looseHomToFiber_comp_mapSquare a b]
    _ = LooseArrow.fiberToLooseHom a b ⋙ F.mapHomFunctor a b ⋙
          (LooseArrow.looseHomToFiber (F.obj a) (F.obj b) ⋙
            LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)) := rfl
    _ = LooseArrow.fiberToLooseHom a b ⋙ F.mapHomFunctor a b := by
          rw [LooseArrow.looseHomToFiber_comp_fiberToLooseHom]; rfl

/-- The fiber functor induced by `F.mapLooseArrow` over `(a, b)` is an equivalence iff
`F.mapHomFunctor a b` is an equivalence. -/
theorem isEquivalence_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have e := eqToIso (F.looseHomToFiber_comp_mapSquare a b)
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse a b]
    infer_instance
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b)]
    infer_instance
  constructor
  · intro _
    have : (F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
      Functor.isEquivalence_of_iso e
    exact Functor.isEquivalence_of_comp_right (F.mapHomFunctor a b)
      (LooseArrow.looseHomToFiber (F.obj a) (F.obj b))
  · intro _
    have : (LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence :=
      Functor.isEquivalence_of_iso e.symm
    exact Functor.isEquivalence_of_comp_left (LooseArrow.looseHomToFiber a b)
      (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

end TauCeti.PrelaxDoubleFunctor
