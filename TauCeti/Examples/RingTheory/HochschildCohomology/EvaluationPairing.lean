/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.RingTheory.HochschildCohomology.EvaluationPairing
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.LinearAlgebra.PiTensorProduct.Projective

/-!
# The evaluation pairing on derivations

For the polynomial ring `k[X]`, the class of the derivative `d/dX` evaluates to `1` on the class of
`1 ⊗ X` (`TauCeti.hochschildEvaluationPairing_hochschildCommCocycle_hochschildCommTmulCycle`), so
the evaluation pairing in degree one is nonzero whenever `k` is.

The examples also record that the hypothesis on the chains in
`TauCeti.hochschildEvaluationPairing_bijective_of_projective_homology_lt` is automatic for an
algebra that is projective as a module over the base ring.
-/

public section

namespace TauCeti.Examples.EvaluationPairing

universe u

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- For `k[X]`, the class of the derivative `d/dX` evaluates to `1` on the class of `1 ⊗ X`. -/
example :
    hochschildEvaluationPairing k (Polynomial k) (Polynomial k) 1
        ((hochschildCommBimoduleCochainComplex k _ _).homologyπ 1
          (Polynomial.derivative' (R := k)).hochschildCommCocycle)
        ((hochschildCommChainComplex k _ _).homologyπ 1
          (hochschildCommTmulCycle k 1 Polynomial.X)) = 1 := by
  rw [hochschildEvaluationPairing_hochschildCommCocycle_hochschildCommTmulCycle]
  simp

/-- For an algebra projective over the base ring, the Hochschild chains `R ⊗[k] R^{⊗n}` are
projective `R`-modules, so the evaluation pairing is bijective in degree `n` as soon as the
Hochschild homology of `R` is projective below degree `n`. -/
example [Module.Projective k R] (M : Type u) [AddCommGroup M] [Module k M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k R M] [IsScalarTower k Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M] (n : ℕ)
    (h : ∀ j < n, Module.Projective R (hochschildCommHomology k R R j)) :
    Function.Bijective (hochschildEvaluationPairing k R M n) :=
  hochschildEvaluationPairing_bijective_of_projective_homology_lt n h

end TauCeti.Examples.EvaluationPairing
