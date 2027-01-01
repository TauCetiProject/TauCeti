/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.IntegralGenerator
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.TensorGenerator
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.TensorGenerator
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.CentralQuotient

/-!
# An integral tensor generator for `PGLₙ`

Let `R` be a commutative ring. We show that one finite projective representation of `PGLₙ` over `R`
generates the finite projective representations of `PGLₙ` over every `R`-algebra `A`, by left
resolutions with bounded weights (`TauCeti.FGComoduleCat.IsIntegralTensorGenerator`). Integers need
not be invertible in `R`. For instance `n = 2` and `R = ℤ_[2]` are allowed, where representations
are not completely reducible and the center of the simply connected cover `SL₂` is not étale.

The group `PGLₙ` is the quotient of `GLₙ` by the central subgroup of scalar matrices, and `GLₙ` has
an integral tensor generator.

## Main result

* `TauCeti.ProjectiveGeneralLinear.exists_isIntegralTensorGenerator`

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), proof of Proposition IX.5.1, for the
  reduction to tensor powers of one representation.
-/

public section

open CategoryTheory

namespace TauCeti.ProjectiveGeneralLinear

open FGComoduleCat

universe u

/-- **`PGLₙ` has an integral tensor generator**, over every commutative ring. -/
theorem exists_isIntegralTensorGenerator (n : ℕ) (R : Type u) [CommRing R] :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra n R), IsIntegralTensorGenerator U :=
  (GeneralLinear.exists_isIntegralTensorGenerator R n).elim fun _ hU ↦
    (isCentralQuotient_conjugationMap n R).exists_isIntegralTensorGenerator hU

end TauCeti.ProjectiveGeneralLinear
