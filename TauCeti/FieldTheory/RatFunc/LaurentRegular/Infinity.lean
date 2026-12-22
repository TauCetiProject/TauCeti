/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.LaurentRegular
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Laurent polynomials of bounded order at zero and at infinity

Let `A₀ ⊆ K(T)` be the ring of functions regular at `T = 0` and `A_∞` the ring of functions regular
at `T = ∞`. A Laurent polynomial lies in `T⁻ᵐ A₀` exactly when its coefficients of degree less than
`-m` vanish, and in `T⁻ᵐ A_∞` exactly when those of degree greater than `-m` vanish. For `m = 0`
this is in `TauCeti.FieldTheory.RatFunc.LaurentRegular`.

So, for coefficients in a ring `R` mapping to `K`, `R[T, T⁻¹] ∩ A_∞ = R[T⁻¹]`.

The ring `A_∞` is determined by its Laurent polynomials: it is the valuation ring of every valuation
of `K(T)` for which the integral Laurent polynomials are those without positive powers of `T`.

## Main results

* `TauCeti.X_zpow_mul_laurentToRatFunc_mem_regularSubring_zero_iff` and
  `TauCeti.X_zpow_mul_laurentToRatFunc_mem_integers_infty_iff`: membership in `T⁻ᵐ A₀` and in
  `T⁻ᵐ A_∞`.
* `TauCeti.range_laurentToRatFunc_comp_mapRingHom_inf_integers_infty`: the Laurent polynomials with
  coefficients from `R` regular at `∞` are the polynomials in `T⁻¹` with coefficients from `R`.
* `TauCeti.valuationSubring_eq_integers_infty_of_one_lt_valuation_X`: `A_∞` is the valuation ring of
  every valuation trivial on `K` and greater than one on `T`, by Mathlib's Ostrowski theorem for
  `K(T)`.
* `TauCeti.valuationSubring_eq_integers_infty`: the characterization of `A_∞` by its Laurent
  polynomials.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §2.1.
-/

public section

open Equiv Polynomial
open scoped LaurentPolynomial

namespace TauCeti

open RationalSpecialization

variable {K : Type*} [Field K]

private theorem X_zpow_mul_laurentToRatFunc (p : K[T;T⁻¹]) (m : ℤ) :
    RatFunc.X ^ m * laurentToRatFunc K p = laurentToRatFunc K (LaurentPolynomial.T m * p) := by
  rw [map_mul, laurentToRatFunc_T]

private theorem coeff_T_mul (p : K[T;T⁻¹]) (m n : ℤ) :
    (LaurentPolynomial.T m * p).coeff n = p.coeff (n - m) := by
  rw [mul_comm, LaurentPolynomial.coeff_mul_T]

/-- **Laurent polynomials of bounded order at zero.** A Laurent polynomial lies in `T⁻ᵐ A₀` exactly
when all its coefficients of degree less than `-m` vanish. -/
theorem X_zpow_mul_laurentToRatFunc_mem_regularSubring_zero_iff {p : K[T;T⁻¹]} {m : ℤ} :
    RatFunc.X ^ m * laurentToRatFunc K p ∈ regularSubring 0 ↔ ∀ n < -m, p.coeff n = 0 := by
  rw [X_zpow_mul_laurentToRatFunc, laurentToRatFunc_mem_regularSubring_zero_iff]
  simp only [coeff_T_mul]
  exact ⟨fun h n hn => by simpa using h (n + m) (by lia), fun h n hn => h _ (by lia)⟩

/-- **Laurent polynomials of bounded order at infinity.** A Laurent polynomial lies in `T⁻ᵐ A_∞`
exactly when all its coefficients of degree greater than `-m` vanish. -/
theorem X_zpow_mul_laurentToRatFunc_mem_integers_infty_iff {p : K[T;T⁻¹]} {m : ℤ} :
    RatFunc.X ^ m * laurentToRatFunc K p ∈ (Place.infty K).integers ↔
      ∀ n, -m < n → p.coeff n = 0 := by
  rw [X_zpow_mul_laurentToRatFunc, laurentToRatFunc_mem_integers_infty_iff]
  simp only [coeff_T_mul]
  exact ⟨fun h n hn => by simpa using h (n + m) (by lia), fun h n hn => h _ (by lia)⟩

variable {R : Type*} [CommRing R]

/-- **Laurent polynomials regular at infinity, with coefficients from `R`.** For a ring map
`φ : R →+* K`, the Laurent polynomials with coefficients from `R` that are regular at `T = ∞` are
the polynomials in `T⁻¹` with coefficients from `R`. For `φ = RingHom.id K` this is
`K[T, T⁻¹] ∩ A_∞ = K[T⁻¹]`, and for `ℤ → ℚ` it is `ℤ[T, T⁻¹] ∩ A_∞ = ℤ[T⁻¹]`. -/
theorem range_laurentToRatFunc_comp_mapRingHom_inf_integers_infty (φ : R →+* K) :
    ((laurentToRatFunc K).toRingHom.comp (AddMonoidAlgebra.mapRingHom ℤ φ)).range ⊓
        (Place.infty K).integers.toSubring =
      ((aeval (RatFunc.X : RatFunc K)⁻¹).toRingHom.comp (mapRingHom φ)).range := by
  have h := congrArg
    (Subring.map (RatFunc.branchPointAut K (swap 0 2) : RatFunc K →+* RatFunc K))
    (range_laurentToRatFunc_comp_mapRingHom_inf_regularSubring φ)
  rw [Subring.map_inf _ _ _ (RatFunc.branchPointAut K (swap 0 2)).injective,
    RatFunc.map_branchPointAut_swap_zero_two_range_laurentToRatFunc_comp_mapRingHom,
    RingHom.map_range] at h
  have h0 : (regularSubring (0 : K)).map
      (RatFunc.branchPointAut K (swap 0 2) : RatFunc K →+* RatFunc K) =
        (Place.infty K).integers.toSubring := by
    ext f
    refine ⟨?_, fun hf => ⟨RatFunc.branchPointAut K (swap 0 2) f,
      RatFunc.branchPointAut_swap_zero_two_mem_regularSubring_zero_iff.2 hf,
      RatFunc.branchPointAut_swap_zero_two_apply_apply⟩⟩
    rintro ⟨g, hg, rfl⟩
    exact RatFunc.branchPointAut_swap_zero_two_mem_integers_infty_iff.2 hg
  rw [h0] at h
  rw [h]
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simpa using (RatFunc.branchPointAut K (swap 0 2)).commutes (φ a)
  · simp

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation (RatFunc K) Γ}

/-- **Uniqueness of the valuation ring at infinity.** If a valuation of `K(T)` is trivial on `K` and
greater than one on `T`, then its valuation ring is `A_∞`. -/
theorem valuationSubring_eq_integers_infty_of_one_lt_valuation_X [w.IsTrivialOn K]
    (h : 1 < w RatFunc.X) : w.valuationSubring = (Place.infty K).integers := by
  classical
  rw [Place.integers_def, Place.valuation_infty]
  exact (Valuation.isEquiv_iff_valuationSubring _ _).1
    (RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X h)

/-- **`A_∞` is determined by its Laurent polynomials.** If the Laurent polynomials integral for a
valuation `w` of `K(T)` are those without positive powers of `T`, then the valuation ring of `w` is
`A_∞`. -/
theorem valuationSubring_eq_integers_infty
    (hw : ∀ p : K[T;T⁻¹], w (laurentToRatFunc K p) ≤ 1 ↔ ∀ n, 0 < n → p.coeff n = 0) :
    w.valuationSubring = (Place.infty K).integers := by
  have hC (a : K) : w (algebraMap K (RatFunc K) a) ≤ 1 := by
    have h := (hw (algebraMap K K[T;T⁻¹] a)).2 fun n hn => by
      rw [← LaurentPolynomial.C_eq_algebraMap, ← mul_one (LaurentPolynomial.C a),
        ← LaurentPolynomial.T_zero, LaurentPolynomial.coeff_C_mul_T, ite_eq_right hn.ne]
    rwa [AlgHom.commutes] at h
  have : w.IsTrivialOn K := ⟨fun a ha => by
    refine le_antisymm (hC a) ?_
    have h := hC a⁻¹
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [pos_iff_ne_zero] using ha)] at h⟩
  refine valuationSubring_eq_integers_infty_of_one_lt_valuation_X (not_le.1 fun h => ?_)
  have h1 := (hw (LaurentPolynomial.T 1)).1 (by simpa using h) 1 one_pos
  simp at h1

end Valuation

end TauCeti
