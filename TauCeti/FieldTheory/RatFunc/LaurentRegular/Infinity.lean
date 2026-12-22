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
  (hw : ∀ p : K[T;T⁻¹], w (laurentToRatFunc K p) ≤ 1 ↔ ∀ n, 0 < n → p.coeff n = 0)

include hw

private theorem valuation_X_inv_lt_one : w (RatFunc.X : RatFunc K)⁻¹ < 1 := by
  have h1 : ¬ w RatFunc.X ≤ 1 := by
    have := (hw (LaurentPolynomial.T 1)).not.2 fun h => by simpa using h 1 one_pos
    simpa using this
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ (not_le.1 h1)

private theorem valuation_le_one_of_mem_integers_infty {f : RatFunc K}
    (hf : f ∈ (Place.infty K).integers) : w f ≤ 1 := by
  have hX := valuation_X_inv_lt_one hw
  let σ := RatFunc.branchPointAut K (swap 0 2)
  have hσ (a : K) : σ (algebraMap K[X] (RatFunc K) (C a)) = algebraMap K (RatFunc K) a := by
    simpa using σ.commutes a
  have hpoly (q : K[X]) : w (σ (algebraMap K[X] (RatFunc K) q)) ≤ 1 := by
    rw [← laurentToRatFunc_toLaurent, RatFunc.branchPointAut_swap_zero_two_laurentToRatFunc, hw]
    intro n hn
    rw [LaurentPolynomial.invert_apply]
    exact exists_toLaurent_eq_iff.1 ⟨q, rfl⟩ _ (by lia)
  -- `f(T⁻¹)` is regular at `0`, so its denominator `b` has a nonzero constant term `b₀`.
  let g := σ f
  have hb : g.denom.eval 0 ≠ 0 := mem_regularSubring_iff.1
    (RatFunc.branchPointAut_swap_zero_two_mem_regularSubring_zero_iff.2 hf)
  have hbw : w (σ (algebraMap K[X] (RatFunc K) g.denom)) = 1 := by
    have hC (a : K) : w (algebraMap K (RatFunc K) a) ≤ 1 := hσ a ▸ hpoly (C a)
    have hC1 : w (algebraMap K (RatFunc K) (g.denom.eval 0)) = 1 := by
      refine le_antisymm (hC _) ?_
      have h := hC (g.denom.eval 0)⁻¹
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [pos_iff_ne_zero] using hb)] at h
    obtain ⟨r, hr⟩ := X_dvd_iff.2 (show (g.denom - C (g.denom.eval 0)).coeff 0 = 0 by
      simp [coeff_zero_eq_eval_zero])
    rw [sub_eq_iff_eq_add'.1 hr, map_add, map_add, map_mul, map_mul]
    have hr1 : w (σ (algebraMap K[X] (RatFunc K) X) * σ (algebraMap K[X] (RatFunc K) r)) < 1 := by
      rw [RatFunc.algebraMap_X, RatFunc.branchPointAut_swap_zero_two_X, map_mul]
      exact mul_lt_one_of_lt_of_le hX (hpoly r)
    have h0 : w (σ (algebraMap K[X] (RatFunc K) (C (g.denom.eval 0)))) = 1 := by rw [hσ, hC1]
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [h0]), h0]
  have hfg : f = σ (algebraMap K[X] (RatFunc K) g.num) *
      (σ (algebraMap K[X] (RatFunc K) g.denom))⁻¹ := by
    rw [← map_inv₀, ← map_mul, ← div_eq_mul_inv, RatFunc.num_div_denom]
    exact RatFunc.branchPointAut_swap_zero_two_apply_apply.symm
  rw [hfg, map_mul, map_inv₀, hbw, inv_one, mul_one]
  exact hpoly _

/-- **`A_∞` is determined by its Laurent polynomials.** If the Laurent polynomials integral for a
valuation `w` of `K(T)` are those without positive powers of `T`, then the valuation ring of `w` is
`A_∞`. -/
theorem valuationSubring_eq_integers_infty : w.valuationSubring = (Place.infty K).integers := by
  -- `w < 1` on `T⁻¹ A_∞`, and every function outside `A_∞` is inverse to one there.
  ext f
  refine ⟨fun hf => ?_, fun hf => valuation_le_one_of_mem_integers_infty hw hf⟩
  by_contra h
  have hf0 : f ≠ 0 := by rintro rfl; exact h (zero_mem _)
  have hf' : RatFunc.X * f⁻¹ ∈ (Place.infty K).integers := by
    rw [Place.mem_integers_iff_ord_nonneg] at h ⊢
    rw [Place.ord_mul _ RatFunc.X_ne_zero (inv_ne_zero hf0), Place.ord_inv, Place.ord_infty,
      RatFunc.intDegree_X]
    lia
  have h1 : w f⁻¹ < 1 := by
    rw [← inv_mul_cancel_left₀ (RatFunc.X_ne_zero (K := K)) f⁻¹, map_mul]
    exact mul_lt_one_of_lt_of_le (valuation_X_inv_lt_one hw)
      (valuation_le_one_of_mem_integers_infty hw hf')
  rw [map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using hf0)] at h1
  exact h1.not_ge hf

end Valuation

end TauCeti
