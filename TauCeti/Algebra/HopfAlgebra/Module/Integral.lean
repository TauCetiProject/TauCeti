/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.Integral.Basic

/-!
# Left integrals as module maps from the trivial module

Let `H` be a bialgebra over a commutative semiring `R` and let `Λ` be a left integral, so that
`h * Λ = ε(h) • Λ`. Then `c ↦ c • Λ` is an `H`-linear map from the trivial module, on which `H`
acts through its counit, to the regular module `H`
(`TauCeti.BialgebraModule.integralMap`). Its values are left integrals.

For a nonzero left integral of a finite-dimensional Hopf algebra over a field, this map is the
first map of the short exact sequence `𝟙 ⟶ H ⟶ H ⧸ ∫` whose tensor products model the
suspension of the stable module category.

## References

* M. Khovanov, *Hopfological algebra and categorification at a root of unity: the first steps*,
  J. Knot Theory Ramifications 25 (2016), §1, p. 3.
-/

public noncomputable section

namespace TauCeti.BialgebraModule

variable {R : Type*} [CommSemiring R] {H : Type*} [Semiring H] [Bialgebra R H]

/-- Multiplication of a scalar by a left integral `Λ`, as an `H`-linear map from the trivial
module to the regular module `H`. -/
def integralMap {Λ : H} (hΛ : Λ ∈ leftIntegral R H) : Trivial R H →ₗ[H] H where
  toFun c := trivialEquiv R H c • Λ
  map_add' _ _ := by rw [map_add, add_smul]
  map_smul' h c := by
    rw [trivialEquiv_smul, RingHom.id_apply, smul_eq_mul, mul_smul_comm,
      mem_leftIntegral_iff.mp hΛ h, smul_smul, mul_comm]

@[simp]
theorem integralMap_apply {Λ : H} (hΛ : Λ ∈ leftIntegral R H) (c : Trivial R H) :
    integralMap hΛ c = trivialEquiv R H c • Λ := (rfl)

/-- The values of `integralMap` are left integrals. -/
theorem integralMap_mem_leftIntegral {Λ : H} (hΛ : Λ ∈ leftIntegral R H) (c : Trivial R H) :
    integralMap hΛ c ∈ leftIntegral R H :=
  (leftIntegral R H).smul_mem _ hΛ

end TauCeti.BialgebraModule
