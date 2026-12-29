/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.RingTheory.Invariant.Basic

/-!
# Galois descent of additive polynomials

Let `K / k` be a Galois extension, possibly infinite, and `s` a finite subset of `K`. The polynomial
`∏_{x ∈ s} (X - x)` has its coefficients in `k` exactly when `s` is stable under `Gal(K/k)`: an
automorphism that preserves `s` permutes the factors, and conversely `s` is the set of roots. For a
finite additive subgroup `V` of `K` this is the descent criterion for the additive polynomial
`a_V = ∏_{c ∈ V} (X - c)`.

## Main statements

* `Polynomial.prod_X_sub_C_mem_lifts_iff`: the descent criterion for a finite subset.
* `AddSubgroup.additivePolynomial_mem_lifts_iff`: the descent criterion for `a_V`.

## References

* D. Goss, *Basic Structures of Function Field Arithmetic*, Springer, 1996, §1.2.
-/

public section

open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]

/-- **Galois descent of `∏_{x ∈ s} (X - x)`.** For a finite subset `s` of a Galois extension `K` of
`k`, the polynomial `∏_{x ∈ s} (X - x)` has coefficients in `k` exactly when `s` is stable under the
Galois group. -/
theorem Polynomial.prod_X_sub_C_mem_lifts_iff {s : Finset K} :
    ∏ x ∈ s, (X - C x) ∈ lifts (algebraMap k K) ↔ ∀ σ : Gal(K/k), ∀ x ∈ s, σ x ∈ s := by
  constructor
  · intro h σ x hx
    obtain ⟨f, hf⟩ := (mem_lifts _).1 h
    have hs (y : K) : y ∈ s ↔ aeval y f = 0 := by
      rw [← aeval_map_algebraMap K, hf]
      simp [Finset.prod_eq_zero_iff, sub_eq_zero]
    rw [hs, ← AlgHom.coe_ofClass σ, aeval_algHom_apply, (hs x).1 hx, map_zero]
  · refine fun h ↦ TauCeti.Algebra.IsInvariant.mem_lifts (G := Gal(K/k)) fun σ ↦ ?_
    -- The automorphism `σ` permutes the finite set `s`, hence the factors of the product.
    have hs : s.map σ.toEquiv.toEmbedding = s :=
      Finset.eq_of_subset_of_card_le (Finset.map_subset_iff_subset_preimage.2 fun x hx ↦ by
        simpa using h σ x hx) (by simp)
    conv_rhs => rw [← hs, Finset.prod_map]
    simp [smul_eq_map, Polynomial.map_prod]

/-- **Galois descent of `a_V`.** For a finite additive subgroup `V` of a Galois extension `K` of
`k`, the polynomial `a_V = ∏_{c ∈ V} (X - c)` has coefficients in `k` exactly when `V` is stable
under the Galois group. -/
theorem AddSubgroup.additivePolynomial_mem_lifts_iff (V : AddSubgroup K) [Fintype V] :
    V.additivePolynomial ∈ lifts (algebraMap k K) ↔ ∀ σ : Gal(K/k), ∀ x ∈ V, σ x ∈ V := by
  rw [additivePolynomial_eq_prod,
    ← Finset.prod_subtype (V : Set K).toFinset (by simp) fun c : K ↦ X - C c,
    prod_X_sub_C_mem_lifts_iff]
  simp
