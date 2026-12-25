/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import TauCeti.CategoryTheory.FiberedCategory.Fiber

/-!
# Fiber functors of a prelax double functor

A prelax double functor `F : PrelaxDoubleFunctor D E` induces `F.mapLooseArrow` on categories of
loose arrows, lying strictly over `F.toFunctor.prod F.toFunctor` along the source–target functors
`srcTgt` (`PrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt`). The fiber of `srcTgt D` over `(a, b)`
is the hom-category `LooseHom a b` (`LooseArrow.fiberEquivLooseHom`), and this module identifies
the functor `Functor.Fiber.mapSquare` that `F.mapLooseArrow` induces on that fiber with
`F.mapHomFunctor a b`. Criteria for functors of fibered categories stated fiberwise, such as
`Functor.CompatibleEquivalence.exists_compatibleEquivalence_iff`, thereby become statements about
the functors of hom-categories of a double functor.

## Main declarations

* `TauCeti.PrelaxDoubleFunctor.looseHomToFiber_comp_mapSquare`: the fiber functor of
  `F.mapLooseArrow` over `(a, b)` is `F.mapHomFunctor a b` under `LooseArrow.looseHomToFiber`.
* `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapSquare_iff`: the fiber functor is an equivalence
  iff `F.mapHomFunctor a b` is.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti.PrelaxDoubleFunctor

open CategoryTheory

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Under the identifications `LooseArrow.looseHomToFiber` of hom-categories with fibers of
`srcTgt`, the functor induced by `F.mapLooseArrow` on the fiber over `(a, b)` is
`F.mapHomFunctor a b`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  -- Both functors send `m` to the canonical fiber object on `F.mapLoose m`, and a globular cell
  -- `α` to the morphism of loose arrows with cell `F.mapCell α`, whose frames are `F.map (𝟙 _)`
  -- on the left and `𝟙 _` on the right.
  refine Functor.hext (fun _ => rfl) fun m n α => heq_of_eq ?_
  apply Functor.Fiber.hom_ext
  exact LooseArrow.hom_ext (F.map_id a) (F.map_id b) (F.mapGlobular_def α).symm

/-- The functor induced by `F.mapLooseArrow` on the fiber of `srcTgt` over `(a, b)` is an
equivalence iff `F.mapHomFunctor a b` is. -/
theorem isEquivalence_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have h := F.looseHomToFiber_comp_mapSquare a b
  constructor
  · intro _
    have : (F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
      h ▸ inferInstance
    exact Functor.isEquivalence_of_comp_right _ (LooseArrow.looseHomToFiber (F.obj a) (F.obj b))
  · intro _
    -- `inferInstanceAs` states the codomain as the fiber over `(F.obj a, F.obj b)`, where the
    -- `looseHomToFiber` instance is found, rather than over `(F.toFunctor.prod F.toFunctor).obj`.
    have : (LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence :=
      h ▸ inferInstanceAs
        (F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence
    exact Functor.isEquivalence_of_comp_left (LooseArrow.looseHomToFiber a b) _

end TauCeti.PrelaxDoubleFunctor
