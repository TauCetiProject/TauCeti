/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Polynomial evaluation through a semilinear functional

If every scalar obtained by applying a semilinear functional to an algebra element intertwines
an operator on a fixed vector with multiplication by a fixed algebra element, the identity
extends to polynomials in those operators. This is the polynomial adjunction
`LinearMap.apply_aeval_apply_eq_apply_aeval_map_of_mem` for the pairing `(b, v) ↦ φ b • v`.

Adapted from the polynomial step in
`New.Patching.hecke_eq_frob_on_parahoricEigenspace`, in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace LinearMap

/-- If `φ b • U y = φ (b * F) • y` for every `b`, then `φ b • P(U) y = φ (b * P(F)) • y` for
every `b` and every polynomial `P`, with coefficients transported by `σ` on the `U` side. -/
theorem smul_aeval_apply_eq_of_smul_apply_eq
    {k K A V : Type*} [CommSemiring k] [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid V] [Module k V] {σ : K →+* k} (φ : A →ₛₗ[σ] k)
    (U : Module.End k V) (y : V) (F : A)
    (h : ∀ b : A, φ b • U y = φ (b * F) • y) (P : K[X]) (b : A) :
    φ b • aeval U (P.map σ) y = φ (b * aeval F P) • y := by
  have hS : ∀ v ∈ {v : V | ∀ b, φ b • U v = φ (b * F) • v},
      U v ∈ {v : V | ∀ b, φ b • U v = φ (b * F) • v} ∧
        ∀ b, φ (mulRight K F b) • v = φ b • U v := fun v hv ↦
    ⟨fun b ↦ by rw [← map_smul, hv b, map_smul], fun b ↦ (hv b).symm⟩
  rw [← mulRight_apply (R := K), ← aeval_mulRight]
  exact (((lsmul k V).comp φ).apply_aeval_apply_eq_apply_aeval_map_of_mem
    hS P b h).symm

end LinearMap
