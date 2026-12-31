/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.PlaneCurve
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.Etale.LaurentPolynomial

/-!
# Nontrivial connected finite étale covers

The triviality of connected finite étale covers of affine space requires characteristic
zero and algebraically closed constants. Artin–Schreier covers and complexification
illustrate the two obstructions. Even over the complex numbers, deleting the origin
from the affine line allows the squaring cover.
-/

open Polynomial
open scoped TensorProduct LaurentPolynomial

namespace TauCeti

-- The Artin–Schreier map y ↦ yᵖ - y, in particular over the algebraic closure of 𝔽ₚ.
example (K : Type*) [Field K] (p : ℕ) (hp : 1 < p) (hc : (p : K) = 0) :
    let A := AdjoinRoot (X ^ p - X - C (X : K[X]))
    Module.Finite K[X] A ∧ Algebra.Etale K[X] A ∧ ConnectedSpace (PrimeSpectrum A) ∧
      Module.finrank K[X] A = p := by
  have hm := monic_X_pow_sub_X_sub_C (X : K[X]) hp
  have hc' : (p : K[X]) = 0 := by simpa using congrArg (C : K →+* K[X]) hc
  have := isStandardEtale_adjoinRoot_X_pow_sub_X_sub_C hp hc' X
  have := AdjoinRoot.isDomain_of_prime
    (irreducible_X_pow_sub_X_sub_C_polynomial (X : K[X]) hp (by simp)).prime
  exact ⟨hm.finite_adjoinRoot, inferInstance, inferInstance, by
    rw [(AdjoinRoot.powerBasis' hm).finrank, AdjoinRoot.powerBasis'_dim, natDegree_sub_C,
      natDegree_X_pow_sub_X hp]⟩

-- Complexification of real affine space is connected and has degree two.
example (σ : Type*) :
    let R := MvPolynomial σ ℝ
    let A := R ⊗[ℝ] ℂ
    Module.Finite R A ∧ Algebra.Etale R A ∧ ConnectedSpace (PrimeSpectrum A) ∧
      Module.finrank R A = 2 := by
  let R := MvPolynomial σ ℝ
  have : Algebra.Etale ℝ ℂ := Algebra.Etale.of_isSeparable _ _
  let e := (Algebra.TensorProduct.comm ℝ R ℂ).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv (σ := σ) ℝ ℂ).toRingEquiv
  have : IsDomain (R ⊗[ℝ] ℂ) := e.injective.isDomain e.toRingHom
  exact ⟨inferInstance, inferInstance, inferInstance,
    Module.finrank_baseChange.trans Complex.finrank_real_complex⟩

-- The squaring map on the complex multiplicative group.
example :
    let R := ℂ[T;T⁻¹]
    let A := standardTameCover R (LaurentPolynomial.T 1) 2
    Module.Finite R A ∧ Algebra.Etale R A ∧ ConnectedSpace (PrimeSpectrum A) ∧
      Module.finrank R A = 2 := by
  have := isDomain_standardTameCover_laurentPolynomial_T ℂ (n := 2) (by decide)
  have hu : IsUnit ((2 : ℕ) : ℂ[T;T⁻¹]) := by
    simpa only [map_ofNat, Nat.cast_ofNat] using
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map
        (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹])
  refine ⟨inferInstance, standardTameCover_etale (LaurentPolynomial.isUnit_T 1) hu,
    inferInstance, ?_⟩
  exact (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (LaurentPolynomial.T 1 : ℂ[T;T⁻¹])
    (two_ne_zero : (2 : ℕ) ≠ 0))).finrank.trans (by rw [AdjoinRoot.powerBasis'_dim,
      natDegree_X_pow_sub_C])

end TauCeti
