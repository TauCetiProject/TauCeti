/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Weak approximation for `𝔾ₐ`

Let `K` be the fraction field of a Dedekind domain `R`, for instance a number field with its ring of
integers, let `S` be a finite set of places of `K`, given by infinite places and height one primes
of `R`, and let `K_S` be the product of the completions at the places of `S`. The points of the
additive group over `K_S` are the elements of `K_S`, so weak approximation for `𝔾ₐ` is the density
of `K` in `K_S`, which is the Artin–Whaples approximation theorem
(`TauCeti.AdelicPoints.denseRange_algebraMap_completionsProd`).

## Main results

* `TauCeti.AdelicPoints.hasWeakApproximation_additiveGroup`: weak approximation for `𝔾ₐ`.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  §7.1.
-/

public section

open IsDedekindDomain NumberField WithConv

namespace TauCeti.AdelicPoints

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (Sinf : Finset (InfinitePlace K)) (Sf : Finset (HeightOneSpectrum R))

/-- **Weak approximation for `𝔾ₐ`**, with respect to every finite set of places. -/
theorem hasWeakApproximation_additiveGroup :
    HasWeakApproximation R K (SymmetricAlgebra K K) Sinf Sf := by
  rw [hasWeakApproximation_def, completionsProdDiagonal_def]
  exact AlgHom.denseRange_mapValue_of_algEquiv_mvPolynomial
    (SymmetricAlgebra.equivMvPolynomial (Module.Basis.singleton Unit K))
    (denseRange_algebraMap_completionsProd R K Sinf Sf)

end TauCeti.AdelicPoints
