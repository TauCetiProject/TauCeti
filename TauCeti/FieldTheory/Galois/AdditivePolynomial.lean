/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
import TauCeti.Algebra.Polynomial.Lifts

/-!
# Galois descent of additive polynomials

Let `K / k` be a Galois extension, possibly infinite, and `V` a finite additive subgroup of `K`. The
additive polynomial `a_V = ∏_{c ∈ V} (X - c)` has its coefficients in `k` exactly when `V` is stable
under `Gal(K/k)`: an automorphism that preserves `V` permutes the factors of `a_V`, and conversely
`V` is the set of roots of `a_V`.

## Main statements

* `AddSubgroup.additivePolynomial_mem_lifts_iff`: the descent criterion.

## References

* D. Goss, *Basic Structures of Function Field Arithmetic*, Springer, 1996, §1.2.
-/

public section

open Polynomial

namespace AddSubgroup

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K] (V : AddSubgroup K)
  [Fintype V]

/-- **Galois descent of `a_V`.** For a finite additive subgroup `V` of a Galois extension `K` of
`k`, the polynomial `a_V = ∏_{c ∈ V} (X - c)` has coefficients in `k` exactly when `V` is stable
under the Galois group. -/
theorem additivePolynomial_mem_lifts_iff :
    V.additivePolynomial ∈ lifts (algebraMap k K) ↔
      ∀ σ : Gal(K/k), ∀ x ∈ V, σ x ∈ V := by
  constructor
  · intro h σ x hx
    obtain ⟨f, hf⟩ := (mem_lifts _).1 h
    have hV (y : K) : y ∈ V ↔ aeval y f = 0 := by
      rw [← aeval_map_algebraMap K, hf, V.aeval_additivePolynomial_eq_zero_iff]
      simp
    rw [hV, ← AlgHom.coe_ofClass σ, aeval_algHom_apply, (hV x).1 hx, map_zero]
  · intro h
    refine mem_lifts_of_forall_map_eq (S := Set.range fun σ : Gal(K/k) ↦ (σ : K →+* K))
      (fun c hc ↦ (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 fun σ ↦ hc _ ⟨σ, rfl⟩) ?_
    rintro _ ⟨σ, rfl⟩
    -- The automorphism `σ` permutes the finite set `V`, hence the factors of `a_V`.
    let e : V ≃ V := .ofBijective (fun c ↦ ⟨σ c, h σ c c.property⟩) <|
      Finite.injective_iff_bijective.1 fun a b hab ↦
        Subtype.ext (σ.injective (congrArg Subtype.val hab))
    rw [additivePolynomial_eq_prod, Polynomial.map_prod]
    exact Fintype.prod_equiv e _ _ fun c ↦ by simp [e]

end AddSubgroup
