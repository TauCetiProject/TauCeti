/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Ordered.SymmetricPower
public import TauCeti.AlgebraicGeometry.Hilbert.Curve.RelativeDivisor

/-!
# The Hilbert functor of a curve is represented by its symmetric power

For a proper smooth curve over a field, the symmetric power represents
the Hilbert functor of finite degree divisors on the curve.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (n : ℕ)
  [IsProper f] [SmoothOfRelativeDimension 1 f]

local instance (d : ℕ) : (hilbertFunctor f d).IsRepresentable :=
  Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper f d

/-- The permutation quotient represents the Hilbert functor of finite degree divisors
on the curve. -/
def hilbertFunctorRepresentableBySymmetricPower :
    (hilbertFunctor f n).RepresentableBy (symmetricPower f n) :=
  (hilbertFunctor f n).representableBy.ofIsoObj (symmetricPowerIsoDivisorScheme f n
    (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f))

/-- The symmetric power represents a family by composing with its comparison to the Hilbert
scheme and applying the Hilbert functor's representing equivalence. -/
@[simp↓]
theorem hilbertFunctorRepresentableBySymmetricPower_homEquiv {T : Over (Spec (.of k))}
    (a : T ⟶ symmetricPower f n) :
    (hilbertFunctorRepresentableBySymmetricPower f n).homEquiv a =
      (hilbertFunctor f n).representableBy.homEquiv (a ≫ (symmetricPowerIsoDivisorScheme f n
        (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f)).hom) := by
  -- `RepresentableBy.ofIsoObj` composes the representing equivalence with `Iso.homToEquiv`.
  rfl

end Field

end

end TauCeti.AlgebraicGeometry
