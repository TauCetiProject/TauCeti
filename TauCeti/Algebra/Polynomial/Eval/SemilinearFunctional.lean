/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# Polynomial evaluation through a semilinear functional

If every scalar obtained by applying a semilinear functional to an algebra element intertwines
an operator on a fixed vector with multiplication by a fixed algebra element, the identity
extends to polynomials in those operators.

Adapted from the Horner induction in
`New.Patching.hecke_eq_frob_on_parahoricEigenspace`, in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace LinearMap

/-- If `φ b • U y = φ (b * F) • y` for every `b`, then weighting `P(U) y` by `φ 1` gives
the same result as weighting `y` by `φ (P(F))`, with coefficients transported by `σ` on
the `U` side. -/
theorem smul_aeval_apply_eq_of_smul_apply_eq
    {k K A V : Type*} [CommSemiring k] [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid V] [Module k V] {σ : K →+* k} (φ : A →ₛₗ[σ] k)
    (U : Module.End k V) (y : V) (F : A)
    (h : ∀ b : A, φ b • U y = φ (b * F) • y) (P : K[X]) :
    φ 1 • aeval U (P.map σ) y = φ (aeval F P) • y := by
  induction P using recOnHorner with
  | M0 => simp
  | MC p a _ _ ih =>
    simp [ih, add_smul, smul_smul, mul_comm, Algebra.algebraMap_eq_smul_one]
  | MX p _ ih =>
    nth_rw 1 [← X_mul]
    simpa [h] using congrArg U ih

end LinearMap
