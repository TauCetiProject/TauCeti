/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Lifting geometric points along surjections locally of finite type

Let `f : X ⟶ Y` be a surjective morphism of schemes locally of finite type. By the Nullstellensatz,
every point `Spec K ⟶ Y` with values in an algebraically closed field `K` lifts to `X`, without
extending `K`: the fibre `X ×_Y Spec K` is a nonempty scheme locally of finite type over `K`, so it
has a closed point, and its closed points are `K`-rational.

Without finiteness hypotheses the lift exists only after an extension of `K`, by
`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_specMap_comp_of_surjective`. For integral morphisms,
which need not be locally of finite type, the lift over `K` is
`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_isIntegralHom`.

## Main result

* `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_locallyOfFiniteType`: points with values in an
  algebraically closed field lift along surjective morphisms locally of finite type.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **Points with values in an algebraically closed field lift along surjective morphisms locally of
finite type**, without extending the field. -/
theorem exists_comp_eq_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [Surjective f] {K : Type u} [Field K] [IsAlgClosed K]
    (t : Spec (.of K) ⟶ Y) : ∃ x : Spec (.of K) ⟶ X, x ≫ f = t := by
  -- The fibre `X ×_Y Spec K` is a nonempty Jacobson scheme, so it has a closed point.
  obtain ⟨w, -⟩ := (pullback.snd f t).surjective default
  have : JacobsonSpace ↥(pullback f t) := LocallyOfFiniteType.jacobsonSpace (pullback.snd f t)
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set ↥(pullback f t)))
    ⟨w, trivial⟩ isOpen_univ.isLocallyClosed
  have hp := pointOfClosedPoint_comp (pullback.snd f t) x hx
  exact ⟨pointOfClosedPoint (pullback.snd f t) x hx ≫ pullback.fst f t, by
    rw [Category.assoc, pullback.condition, reassoc_of% hp]⟩

end AlgebraicGeometry.Scheme.Hom
