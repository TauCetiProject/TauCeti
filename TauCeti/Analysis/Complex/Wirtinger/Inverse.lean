/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Conjugate Wirtinger derivative of an algebra inverse

Inverting a unit in a complex normed algebra acts on the conjugate Wirtinger
derivative by multiplication by the inverse on both sides, with a minus sign.
This applies to families of matrices and noncommutative operators.
-/

public section

open ContinuousLinearMap

namespace TauCeti

/-- The conjugate Wirtinger derivative of pointwise algebra inversion, at a point where
the differentiable family takes an invertible value. -/
theorem conjWirtingerDeriv_ringInverse
    {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing A] [NormedAlgebra ℂ A] [HasSummableGeomSeries A]
    {g : X → A} {x v : X} (hg : DifferentiableAt ℝ g x) (hu : IsUnit (g x)) :
    conjWirtingerDeriv (Ring.inverse ∘ g) x v =
      -(Ring.inverse (g x) * conjWirtingerDeriv g x v * Ring.inverse (g x)) := by
  have h := hasFDerivAt_ringInverse (𝕜 := ℂ) hu.unit
  have hval : (↑(hu.unit⁻¹) : A) = Ring.inverse (g x) :=
    (Ring.inverse_unit hu.unit).symm.trans (congrArg Ring.inverse hu.unit_spec)
  rw [hu.unit_spec, hval] at h
  rw [conjWirtingerDeriv_comp h.differentiableAt hg, comp_apply, h.fderiv, neg_apply,
    mulLeftRight_apply]

end TauCeti
