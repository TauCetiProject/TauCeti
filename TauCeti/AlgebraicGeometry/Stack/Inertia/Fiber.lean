/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Inertia.Basic
public import TauCeti.AlgebraicGeometry.Stack.Monomorphism
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.SelfIntersection

/-!
# The fibrewise inertia comparison

For a morphism of stacks `f : X ⟶ Y`, there is a canonical functor from each fibre of `I_X`
to the corresponding fibre of `X ×_Y I_Y`. It applies `f` to the isomorphisms in an inertia
object and retains its first object in `X`. If `f` is fully faithful on fibres, this functor
is an equivalence. This is the categorical part of the inertia pullback square for a
monomorphism; no algebraicity hypothesis is required.

## References

* [Stacks Project, Lemma 101.5.6](https://stacks.math.columbia.edu/tag/06R5)
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.inertia

universe u

variable {X Y : StackInGroupoids.{u}}
  (f : Hom X Y)

/-- The canonical functor from the fibre of `I_X` to that of `X ×_Y I_Y`. In the
self-intersection model of inertia it sends `(x, x', (e₀, e₁))` to
`(x, (f x, f x', (f e₀, f e₁)), id)`. -/
def fiberComparison (T : _root_.AlgebraicGeometry.Scheme.{u}) :
    (inertia X).toSchPseudofunctor.obj (.mk (op T)) ⥤
      (twoFiberProduct f (π Y)).toSchPseudofunctor.obj (.mk (op T)) :=
  Functor.diagonalFamilyComparison (I := ULift.{u} (Fin 2))
    (f.app (.mk (op T))).toFunctor

/-- The fibre comparison is the categorical comparison for the component functor. -/
lemma fiberComparison_def (T : _root_.AlgebraicGeometry.Scheme.{u}) :
    fiberComparison f T =
      Functor.diagonalFamilyComparison (I := ULift.{u} (Fin 2))
        (f.app (.mk (op T))).toFunctor :=
  (rfl)

/-- For a morphism fully faithful on fibres, the canonical inertia comparison is an
equivalence on each fibre. -/
theorem isEquivalence_fiberComparison (hf : Hom.IsFiberwiseFullyFaithful f)
    (T : _root_.AlgebraicGeometry.Scheme.{u}) : (fiberComparison f T).IsEquivalence := by
  have h := (Hom.isFiberwiseFullyFaithful_iff f).1 hf T
  have := h.1
  have := h.2
  unfold fiberComparison
  exact Functor.isEquivalence_diagonalFamilyComparison
    (I := ULift.{u} (Fin 2)) (f.app (.mk (op T))).toFunctor

/-- A monomorphism induces an equivalence from the source inertia fibre to the fibre of
the pulled-back target inertia. -/
theorem isEquivalence_fiberComparison_of_isMonomorphism (hf : Hom.IsMonomorphism f)
    (T : _root_.AlgebraicGeometry.Scheme.{u}) : (fiberComparison f T).IsEquivalence :=
  isEquivalence_fiberComparison f hf.isFiberwiseFullyFaithful T

end TauCeti.AlgebraicGeometry.StackInGroupoids.inertia
