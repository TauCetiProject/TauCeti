/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Polynomial.Eval.SemilinearFunctional

/-!
# Polynomial identities from a trace-weighted operator identity

For a coefficient isomorphism `e : k ≃+* K`, a `k`-linear map `U` and matrices `F, T, M` over
`K`, an identity comparing `U y` weighted by `e.symm (tr (B * T * M))` with `y` weighted by
`e.symm (tr (B * F * T * M))` for every `B` extends to polynomial evaluations at `U` and `F`.
This is `Matrix.trace_mul_smul_aeval_eq_of_trace_mul_smul_apply_eq`, used to pass from a
Hecke–Frobenius operator comparison to polynomials in the two operators.

Adapted from `New.Patching.hecke_eq_frob_on_parahoricEigenspace` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace Matrix

/-- Given a coefficient isomorphism `e : k ≃+* K`, if each test matrix `B` satisfies
`e.symm (tr (B * T * M)) • U y = e.symm (tr (B * F * T * M)) • y`, then
`e.symm (tr (T * M)) • aeval U P y = e.symm (tr (aeval F (P.map e) * T * M)) • y`
for every polynomial `P` over `k`. -/
theorem trace_mul_smul_aeval_eq_of_trace_mul_smul_apply_eq
    {k K V ι : Type*} [CommSemiring k] [CommSemiring K] [AddCommMonoid V] [Module k V]
    [Fintype ι] [DecidableEq ι] (e : k ≃+* K) (U : Module.End k V) (y : V)
    (F T M : Matrix ι ι K)
    (h : ∀ B : Matrix ι ι K, e.symm (B * T * M).trace • U y =
      e.symm (B * F * T * M).trace • y) (P : k[X]) :
    e.symm (T * M).trace • aeval U P y =
      e.symm (aeval F (P.map e.toRingHom) * T * M).trace • y := by
  let φ : Matrix ι ι K →ₛₗ[e.symm.toRingHom] k :=
    { toFun := fun B ↦ e.symm (B * T * M).trace
      map_add' := fun B C ↦ by simp [add_mul]
      map_smul' := fun a B ↦ by
        simp [trace_smul, smul_eq_mul] }
  have hP : (P.map e.toRingHom).map e.symm.toRingHom = P := by
    rw [Polynomial.map_map]
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id k := by
      ext x
      exact e.symm_apply_apply x
    rw [hcomp, Polynomial.map_id]
  have hφ (B : Matrix ι ι K) : φ B = e.symm (B * T * M).trace := rfl
  simpa only [hP, hφ, one_mul] using
    LinearMap.smul_aeval_apply_eq_of_smul_apply_eq φ U y F h (P.map e.toRingHom)

end Matrix
