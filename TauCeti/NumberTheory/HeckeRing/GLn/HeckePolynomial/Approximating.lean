/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.Topology.Algebra.ApproximatingMonoid

/-!
# Coefficient pairs of Hecke polynomials in approximating monoids

Let `N` contain the eigenvalue pairs of every operator on functions `Z → K` (`K` an ultrametric
normed field) that does not increase sup norms and has `f` and the `y k` as eigenvectors, as in
`TauCeti.exists_isApproximating_of_mem_closure_span`. If one such operator acts on `f` and the
`y k` by `b * j (t i)` and `b * j (t' k i)`, then `N` contains `b` times the images under `j` of
the coefficients of the Hecke polynomials `TauCeti.glnHeckePolynomial` of `t` and the `t' k`: the
operator is rescaled by `(-1) ^ i q ^ (i choose 2)`, of norm at most `1`.

## Main results

* `TauCeti.coeff_glnHeckePolynomial_pair_mem`: the coefficient pairs lie in `N`.

## Provenance

Adapted from the step `pair_mem` of
`New.GaloisRep.exists_attached_and_isCompatibleAt_of_mem_uniformClosure` in
`src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {Z I : Type*} {n : ℕ}

/-- **Coefficient pairs of Hecke polynomials.** Let `N` contain the eigenvalue pairs of every
operator that does not increase sup norms and has `f` and the `y k` as eigenvectors. If an
operator `T₀` that does not increase sup norms acts on `f` and on the `y k` by `b * j (t i)` and
`b * j (t' k i)`, then `N` contains the pair of `b` times the images under `j` of the coefficients
of degree `n - i` of the Hecke polynomials of `t` and of the `t' k`. -/
theorem coeff_glnHeckePolynomial_pair_mem (j : ℂ →+* K) {f : Z → K} {y : I → Z → K}
    {N : Set (K × (I → K))}
    (hN : ∀ (T : (Z → K) →ₗ[K] Z → K) (t : K) (φ : I → K),
      (∀ (h : Z → K) (C : ℝ), (∀ x, ‖h x‖ ≤ C) → ∀ x, ‖T h x‖ ≤ C) →
      T f = t • f → (∀ k, T (y k) = φ k • y k) → (t, φ) ∈ N)
    {T₀ : (Z → K) →ₗ[K] Z → K}
    (hT₀ : ∀ (h : Z → K) (C : ℝ), (∀ x, ‖h x‖ ≤ C) → ∀ x, ‖T₀ h x‖ ≤ C) {b : K} (q : ℕ)
    {t : Fin (n + 1) → ℂ} {t' : I → Fin (n + 1) → ℂ} (i : Fin (n + 1))
    (hf : T₀ f = (b * j (t i)) • f) (hy : ∀ k, T₀ (y k) = (b * j (t' k i)) • y k) :
    (b * j ((glnHeckePolynomial n (q : ℂ) t).coeff (n - i)),
      fun k ↦ b * j ((glnHeckePolynomial n (q : ℂ) (t' k)).coeff (n - i))) ∈ N := by
  set c : K := (-1) ^ (i : ℕ) * (q : K) ^ (i : ℕ).choose 2 with hc
  have hc_le : ‖c‖ ≤ 1 := by
    rw [hc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K q)
  have hj (s : ℂ) : j ((-1) ^ (i : ℕ) * (q : ℂ) ^ (i : ℕ).choose 2 * s) = c * j s := by
    simp [hc]
  simp only [coeff_glnHeckePolynomial, hj]
  refine hN (c • T₀) _ _ (fun h C hC x ↦ ?_) ?_ fun k ↦ ?_
  · rw [LinearMap.smul_apply, Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc_le).trans (hT₀ h C hC x)
  · rw [LinearMap.smul_apply, hf, smul_smul]
    ring_nf
  · rw [LinearMap.smul_apply, hy k, smul_smul]
    ring_nf

end TauCeti
