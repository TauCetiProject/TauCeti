/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CayleyDickson.Basic

/-!
# Scalar towers for the Cayley–Dickson double

A scalar tower `R → S → M` lifts coordinatewise to `R → S → CayleyDickson M`. This instance is
needed for the complexification comparison `ℂ ⊗[ℝ] DivisionOctonionReal ≃ₗ[ℂ] Octonion ℂ`, whose
construction passes through the product decomposition `CayleyDickson M ≃ₗ M × M` and the
existing scalar-extension machinery for products.

## Main instances

* `TauCeti.CayleyDickson.instIsScalarTower`: a scalar tower `R → S → M` lifts to
  `R → S → CayleyDickson M`.
-/

public section

namespace TauCeti.CayleyDickson

/-- A scalar tower `R → S → M` lifts coordinatewise to `R → S → CayleyDickson M`. -/
instance instIsScalarTower {R S M : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] :
    IsScalarTower R S (CayleyDickson M) where
  smul_assoc r s x := by ext <;> exact smul_assoc r s _

end TauCeti.CayleyDickson
