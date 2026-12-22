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

For a commutative `k`-algebra `R`, a `k`-linear derivation `D : R → R` is a Hochschild
`1`-cocycle, and every chain `r₀ ⊗ r` of degree one is a cycle. The evaluation pairing of
Hochschild cohomology with Hochschild homology sends their classes to `r₀ D(r)`. For the
polynomial ring `k[X]`, the class of the derivative `d/dX` evaluates to `1` on the class of
`1 ⊗ X`, so the evaluation pairing in degree one is nonzero whenever `k` is.

The examples also record that the hypothesis on the chains in
`TauCeti.hochschildEvaluationPairing_bijective_of_projective_homology_lt` is automatic for an
algebra that is projective as a module over the base ring.
-/

public section

open CategoryTheory PiTensorProduct
open scoped TensorProduct

namespace TauCeti.Examples.EvaluationPairing

universe u

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- The Hochschild `1`-cocycle of a derivation `D`, as a cycle of the Hochschild cochain complex of
`R`-modules. -/
noncomputable def derivationCycle (D : Derivation k R R) :
    (hochschildCommBimoduleCochainComplex k R R).cycles 1 :=
  (hochschildCommBimoduleCochainComplex k R R).moduleCatCyclesMk
    ((hochschildCommBimoduleCochainComplexXIso k R R 1).inv
      (MultilinearMap.ofSubsingleton (RingHom.id k) R R 0 D.toLinearMap)) 2 (by simp) <| by
    refine (hochschildCommBimoduleCochainComplex_X_ext_iff).2 ?_
    rw [hochschildCommBimoduleCochainComplex_d_apply, Iso.inv_hom_id_apply, map_zero,
      hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff]
    intro x y
    simp [D.leibniz, mul_comm]

/-- The chain `r₀ ⊗ r` of degree one, as a cycle of the Hochschild chain complex of `R`-modules. -/
noncomputable def tensorCycle (r₀ r : R) : (hochschildCommChainComplex k R R).cycles 1 :=
  (hochschildCommChainComplex k R R).moduleCatCyclesMk (r₀ ⊗ₜ tprod k ![r]) 0 (by simp) <| by
    rw [hochschildCommChainComplex_d]
    exact (hochschildCommBoundary_apply 0 _).trans
      (LinearMap.congr_fun (hochschildBoundary_zero_eq_zero k R R) _)

/-- The evaluation pairing sends the classes of a derivation `D` and of the cycle `r₀ ⊗ r` to
`r₀ D(r)`. -/
theorem hochschildEvaluationPairing_derivationCycle_tensorCycle (D : Derivation k R R)
    (r₀ r : R) :
    hochschildEvaluationPairing k R R 1
        ((hochschildCommBimoduleCochainComplex k R R).homologyπ 1 (derivationCycle D))
        ((hochschildCommChainComplex k R R).homologyπ 1 (tensorCycle r₀ r)) = r₀ * D r := by
  have hx : (hochschildCommChainComplex k R R).iCycles 1 (tensorCycle r₀ r) =
      r₀ ⊗ₜ tprod k ![r] :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  rw [hochschildEvaluationPairing_homologyπ_homologyπ, derivationCycle,
    HomologicalComplex.iCycles_moduleCatCyclesMk, Iso.inv_hom_id_apply, hx]
  exact (hochschildCochainsEquivLinearMap_tmul_tprod _ _ _).trans (by simp)

/-- For `k[X]`, the class of the derivative `d/dX` evaluates to `1` on the class of `1 ⊗ X`. -/
example :
    hochschildEvaluationPairing k (Polynomial k) (Polynomial k) 1
        ((hochschildCommBimoduleCochainComplex k _ _).homologyπ 1
          (derivationCycle (Polynomial.derivative' (R := k))))
        ((hochschildCommChainComplex k _ _).homologyπ 1 (tensorCycle 1 Polynomial.X)) = 1 := by
  rw [hochschildEvaluationPairing_derivationCycle_tensorCycle]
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
