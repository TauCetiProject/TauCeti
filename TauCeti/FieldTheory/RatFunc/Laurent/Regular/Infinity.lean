/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Laurent.Regular
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.Basis.BarInvariant

/-!
# Laurent polynomials of bounded order at zero and at infinity

Let `A₀ ⊆ K(T)` be the ring of functions regular at `T = 0` and `A_∞` the ring of functions regular
at `T = ∞`. A Laurent polynomial lies in `T⁻ᵐ A₀` exactly when its coefficients of degree less than
`-m` vanish, and in `T⁻ᵐ A_∞` exactly when those of degree greater than `-m` vanish. For `m = 0`
this is in `TauCeti.FieldTheory.RatFunc.Laurent.Regular`.

So, for coefficients in a ring `R` mapping to `K`, `R[T, T⁻¹] ∩ A_∞ = R[T⁻¹]`.

The ring `A_∞` is determined by its Laurent polynomials: it is the valuation ring of every valuation
of `K(T)` for which the integral Laurent polynomials are those without positive powers of `T`. The
proof uses `TauCeti.Place.valuationSubring_eq_integers_infty_of_one_lt_valuation_X`.

## Main results

* `TauCeti.X_zpow_mul_laurentToRatFunc_mem_regularSubring_zero_iff` and
  `TauCeti.X_zpow_mul_laurentToRatFunc_mem_integers_infty_iff`: membership in `T⁻ᵐ A₀` and in
  `T⁻ᵐ A_∞`.
* `RingHom.range_laurentToRatFunc_comp_mapRingHom_inf_integers_infty`: the Laurent polynomials with
  coefficients from `R` regular at `∞` are the polynomials in `T⁻¹` with coefficients from `R`.
* `TauCeti.laurentToRatFunc_mem_integers_infty_and_branchPointAut_eq_self_iff`: the Laurent
  polynomials regular at `∞` and invariant under `T ↦ T⁻¹` are the constants.
* `TauCeti.laurentToRatFunc_eq_zero_of_mem_maximalIdeal`: a Laurent polynomial that vanishes at `∞`
  and is invariant under `T ↦ T⁻¹` is zero.
* `Module.Basis.eq_of_map_eq_self_of_sub_mem_smul_integers_infty`: if a map semilinear for
  `T ↦ T⁻¹` fixes a basis `b`, then `b i` is the only fixed vector of the span over a ring of
  Laurent polynomials that is congruent to `b i` modulo `T⁻¹` times the `A_∞`-span of `b`.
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

/-- **Laurent polynomials of bounded order at zero.** A Laurent polynomial lies in `T⁻ᵐ A₀` exactly
when all its coefficients of degree less than `-m` vanish. -/
theorem X_zpow_mul_laurentToRatFunc_mem_regularSubring_zero_iff {p : K[T;T⁻¹]} {m : ℤ} :
    RatFunc.X ^ m * laurentToRatFunc K p ∈ regularSubring 0 ↔ ∀ n < -m, p.coeff n = 0 := by
  rw [← laurentToRatFunc_T K m, ← map_mul, laurentToRatFunc_mem_regularSubring_zero_iff]
  simp only [LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T]
  exact ⟨fun h n hn => by simpa using h (n + m) (by lia), fun h n hn => h _ (by lia)⟩

/-- **Laurent polynomials of bounded order at infinity.** A Laurent polynomial lies in `T⁻ᵐ A_∞`
exactly when all its coefficients of degree greater than `-m` vanish. -/
theorem X_zpow_mul_laurentToRatFunc_mem_integers_infty_iff {p : K[T;T⁻¹]} {m : ℤ} :
    RatFunc.X ^ m * laurentToRatFunc K p ∈ (Place.infty K).integers ↔
      ∀ n, -m < n → p.coeff n = 0 := by
  rw [← laurentToRatFunc_T K m, ← map_mul, laurentToRatFunc_mem_integers_infty_iff]
  simp only [LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T]
  exact ⟨fun h n hn => by simpa using h (n + m) (by lia), fun h n hn => h _ (by lia)⟩

/-- **Invariant Laurent polynomials regular at infinity.** A Laurent polynomial, viewed in `K(T)`,
is regular at `T = ∞` and invariant under `T ↦ T⁻¹` exactly when it is constant. -/
theorem laurentToRatFunc_mem_integers_infty_and_branchPointAut_eq_self_iff {p : K[T;T⁻¹]} :
    laurentToRatFunc K p ∈ (Place.infty K).integers ∧
        RatFunc.branchPointAut K (swap 0 2) (laurentToRatFunc K p) = laurentToRatFunc K p ↔
      ∃ a, LaurentPolynomial.C a = p := by
  rw [← laurentToRatFunc_mem_regularSubring_zero_and_mem_integers_infty_iff]
  refine ⟨fun ⟨h, hinv⟩ => ⟨?_, h⟩, fun h => ⟨h.2, ?_⟩⟩
  · exact RatFunc.branchPointAut_swap_zero_two_mem_integers_infty_iff.mp (by rwa [hinv])
  · obtain ⟨a, rfl⟩ := laurentToRatFunc_mem_regularSubring_zero_and_mem_integers_infty_iff.mp h
    rw [RatFunc.branchPointAut_swap_zero_two_laurentToRatFunc, LaurentPolynomial.invert_C]

/-- A Laurent polynomial that vanishes at `T = ∞` and is invariant under `T ↦ T⁻¹` is zero. -/
theorem laurentToRatFunc_eq_zero_of_mem_maximalIdeal {p : K[T;T⁻¹]} {f : (Place.infty K).integers}
    (hf : f ∈ IsLocalRing.maximalIdeal (Place.infty K).integers)
    (hp : laurentToRatFunc K p = f)
    (hinv : RatFunc.branchPointAut K (swap 0 2) (laurentToRatFunc K p) = laurentToRatFunc K p) :
    laurentToRatFunc K p = 0 := by
  obtain ⟨a, rfl⟩ := laurentToRatFunc_mem_integers_infty_and_branchPointAut_eq_self_iff.mp
    ⟨hp ▸ f.property, hinv⟩
  rw [Place.mem_maximalIdeal_iff_valuation_lt_one, ← hp, LaurentPolynomial.C_eq_algebraMap,
    AlgHom.commutes] at hf
  by_contra h0
  exact hf.ne ((Place.infty K).isTrivialOn.eq_one a fun ha => h0 (by simp [ha]))

/-- **Uniqueness of invariant lifts from infinity.** Let `ψ` be semilinear for `T ↦ T⁻¹` and fix the
vectors of a basis `b` of a `K(T)`-vector space, let `R` be a ring whose image in `K(T)` consists of
Laurent polynomials, such as `ℤ[T, T⁻¹]` for `K = ℚ`, and let `𝔪 = T⁻¹ A_∞` be the maximal ideal of
`A_∞`. If a vector `x` of the `R`-span of `b` is fixed by `ψ` and congruent to `b i` modulo `𝔪`
times the `A_∞`-span of `b`, then `x = b i`. -/
theorem _root_.Module.Basis.eq_of_map_eq_self_of_sub_mem_smul_integers_infty {ι V R : Type*}
    [AddCommGroup V] [Module (RatFunc K) V] [CommRing R] [Algebra R (RatFunc K)] [Module R V]
    [IsScalarTower R (RatFunc K) V] [Module (Place.infty K).integers V]
    [IsScalarTower (Place.infty K).integers (RatFunc K) V]
    {ψ : V →ₛₗ[(RatFunc.branchPointAut K (swap 0 2) : RatFunc K →+* RatFunc K)] V}
    (b : Module.Basis ι (RatFunc K) V) (hb : ∀ i, ψ (b i) = b i)
    (hR : ∀ r : R, ∃ p : K[T;T⁻¹], laurentToRatFunc K p = algebraMap R (RatFunc K) r)
    {x : V} {i : ι} (hx : x ∈ Submodule.span R (Set.range b)) (hψ : ψ x = x)
    (hxi : x - b i ∈ IsLocalRing.maximalIdeal (Place.infty K).integers •
      Submodule.span (Place.infty K).integers (Set.range b)) : x = b i := by
  refine b.eq_of_map_eq_self_of_sub_mem_smul hb (fun r f hf hrf hσ => ?_) hx hψ hxi
  obtain ⟨p, hp⟩ := hR r
  rw [← hp] at hrf hσ ⊢
  exact laurentToRatFunc_eq_zero_of_mem_maximalIdeal hf hrf hσ

variable {R : Type*} [CommRing R]

/-- **Laurent polynomials regular at infinity, with coefficients from `R`.** For a ring map
`φ : R →+* K`, the Laurent polynomials with coefficients from `R` that are regular at `T = ∞` are
the polynomials in `T⁻¹` with coefficients from `R`. For `φ = RingHom.id K` this is
`K[T, T⁻¹] ∩ A_∞ = K[T⁻¹]`, and for `ℤ → ℚ` it is `ℤ[T, T⁻¹] ∩ A_∞ = ℤ[T⁻¹]`. -/
theorem _root_.RingHom.range_laurentToRatFunc_comp_mapRingHom_inf_integers_infty (φ : R →+* K) :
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
    rw [← AlgEquiv.toRingEquiv_toRingHom, Subring.mem_map_equiv, AlgEquiv.toRingEquiv_symm,
      AlgEquiv.coe_toRingEquiv, RatFunc.branchPointAut_swap_zero_two_symm]
    exact RatFunc.branchPointAut_swap_zero_two_mem_regularSubring_zero_iff
  rw [h0] at h
  rw [h]
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simpa using (RatFunc.branchPointAut K (swap 0 2)).commutes (φ a)
  · simp

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation (RatFunc K) Γ}

/-- **`A_∞` is determined by its Laurent polynomials.** If the Laurent polynomials integral for a
valuation `w` of `K(T)` are those without positive powers of `T`, then the valuation ring of `w` is
`A_∞`. -/
theorem valuationSubring_eq_integers_infty
    (hw : ∀ p : K[T;T⁻¹], w (laurentToRatFunc K p) ≤ 1 ↔ ∀ n, 0 < n → p.coeff n = 0) :
    w.valuationSubring = (Place.infty K).integers := by
  have hC (a : K) : w (algebraMap K (RatFunc K) a) ≤ 1 := by
    have h := (hw (algebraMap K K[T;T⁻¹] a)).2 fun n hn => by
      rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply, ite_eq_right hn.ne']
    rwa [AlgHom.commutes] at h
  have : w.IsTrivialOn K := .of_le_one w hC
  refine Place.valuationSubring_eq_integers_infty_of_one_lt_valuation_X (not_le.1 fun h => ?_)
  have h1 := (hw (LaurentPolynomial.T 1)).1 (by simpa using h) 1 one_pos
  simp at h1

end Valuation

end TauCeti
