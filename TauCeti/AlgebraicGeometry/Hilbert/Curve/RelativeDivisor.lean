/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Curve.Basic
public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor

/-!
# Representing relative divisors on smooth proper curves

The Hilbert scheme of a proper smooth curve over a field represents the relative effective
Cartier divisor functor in each degree.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f]

local instance (d : ℕ) : (hilbertFunctor f d).IsRepresentable :=
  Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper f d

/-- The Hilbert scheme of finite degree divisors represents the relative divisor subfunctor. -/
def relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy
      (hilbertFunctor f d).reprX :=
  (hilbertFunctor f d).representableBy.ofIso
    (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d)

/-- The representing equivalence sends a morphism to the relative divisor associated with the
family it classifies in the Hilbert functor. -/
@[simp↓]
theorem relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert_homEquiv (d : ℕ)
    {T : Over (Spec (.of k))} (a : T ⟶ (hilbertFunctor f d).reprX) :
    (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f d).homEquiv a =
      (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d).hom.app _
        ((hilbertFunctor f d).representableBy.homEquiv a) := (rfl)

end

end TauCeti.AlgebraicGeometry
