/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Manifold derivative of complex conjugation

On the complex plane with its real manifold structure, the manifold derivative
of conjugation is complex conjugation as a real continuous linear map.
-/

public section

open scoped Manifold

namespace Complex

/-- The real manifold derivative of complex conjugation. -/
theorem mfderiv_conj (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ) z =
      (conjCLE : ℂ →L[ℝ] ℂ) :=
  ((conjCLE : ℂ →L[ℝ] ℂ).hasMFDerivAt (x := z)).mfderiv

/-- The derivative of conjugation acts on tangent vectors by conjugation. -/
@[simp]
theorem mfderiv_conj_apply (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ) z v : ℂ) = starRingEnd ℂ v :=
  congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) (mfderiv_conj z)

end Complex
