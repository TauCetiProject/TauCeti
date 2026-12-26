/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.RatFunc
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.FieldTheory.RatFunc.Specialization
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.FieldTheory.FunctionField.Belyi.BranchPoints

/-!
# Laurent polynomials regular at zero and at infinity

Inside the rational function field `K(T)` sit the Laurent polynomials `K[T, T⁻¹]`, the image of
`TauCeti.laurentToRatFunc`, the ring `A₀` of functions regular at `T = 0`
(`TauCeti.RationalSpecialization.regularSubring 0`) and the ring `A_∞` of functions regular at
`T = ∞` (the valuation ring of `TauCeti.Place.infty`). The substitution `T ↦ T⁻¹`, which is
`TauCeti.RatFunc.branchPointAut K (swap 0 2)`, exchanges `A₀` and `A_∞` and maps `K[T, T⁻¹]` onto
itself.

A Laurent polynomial is regular at `0` exactly when it has no negative powers of `T`, and regular
at `∞` exactly when it has no positive ones. So the Laurent polynomials regular at `0` are the
polynomials, and those regular at both `0` and `∞` are the constants. The same holds for Laurent
polynomials with coefficients in any ring `R` mapping to `K`, such as `ℤ[T, T⁻¹]` inside `ℚ(T)`.
The Laurent hypothesis cannot be dropped: `T / (1 + T²)` is regular at `0` and at `∞` without
being constant, so `A₀ ∩ A_∞` is strictly larger than `K`.

With `K = ℚ` and `T = q`, these are the rings `A₀`, `A_∞`, `ℚ[q, q⁻¹]` and `ℤ[q, q⁻¹]` of
Kashiwara's theory of crystal bases, with the bar involution `q ↦ q⁻¹`; crystal lattices are
`A₀`-modules, and the intersection `ℚ[q, q⁻¹] ∩ A₀ ∩ A_∞ = ℚ` underlies balanced triples.

## Main results

* `TauCeti.laurentToRatFunc_mem_regularSubring_zero_iff`: a Laurent polynomial is regular at `0`
  exactly when its negative coefficients vanish.
* `TauCeti.laurentToRatFunc_mem_integers_infty_iff`: it is regular at `∞` exactly when its
  positive coefficients vanish.
* `TauCeti.laurentToRatFunc_mem_regularSubring_zero_and_mem_integers_infty_iff`: it is regular at
  both exactly when it is constant.
* `TauCeti.exists_algebraMap_eq_iff_mem_range_laurentToRatFunc`: the same for an element of `K(T)`:
  it is constant exactly when it lies in `K[T, T⁻¹]`, `A₀` and `A_∞`.
* `TauCeti.RatFunc.branchPointAut_swap_zero_two_mem_regularSubring_zero_iff` and
  `TauCeti.RatFunc.branchPointAut_swap_zero_two_mem_integers_infty_iff`: `T ↦ T⁻¹` exchanges `A₀`
  and `A_∞`.
* `TauCeti.range_laurentToRatFunc_comp_mapRingHom_inf_regularSubring`: for `φ : R →+* K`, the
  Laurent polynomials with coefficients from `R` that are regular at `0` are the polynomials with
  coefficients from `R`.
* `TauCeti.range_laurentToRatFunc_comp_mapRingHom_inf_regularSubring_inf_integers_infty`: those
  regular at `0` and at `∞` are the constants from `R`.
* `TauCeti.RatFunc.map_branchPointAut_swap_zero_two_range_laurentToRatFunc_comp_mapRingHom`:
  `T ↦ T⁻¹` maps these Laurent polynomials onto themselves.
* `TauCeti.range_algebraMap_lt_regularSubring_zero_inf_integers_infty`: the constants form a
  proper subring of `A₀ ∩ A_∞`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §2.1.
-/

public section

open Equiv Polynomial
open scoped LaurentPolynomial

namespace TauCeti

open RationalSpecialization

variable {K : Type*} [Field K]

/-- **Laurent polynomials regular at zero.** A Laurent polynomial, viewed in `K(T)`, is regular at
`T = 0` exactly when all its coefficients of negative degree vanish. -/
theorem laurentToRatFunc_mem_regularSubring_zero_iff {p : K[T;T⁻¹]} :
    laurentToRatFunc K p ∈ regularSubring 0 ↔ ∀ n < 0, p.coeff n = 0 := by
  rw [← exists_toLaurent_eq_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · -- Clear the negative powers: `p · Tⁿ` is a polynomial `g`, and `Tⁿ ∣ g` since `p` is regular.
    obtain ⟨n, g, hg⟩ := LaurentPolynomial.exists_T_pow p
    have h : laurentToRatFunc K p * algebraMap K[X] (RatFunc K) ((X - C 0) ^ n) =
        algebraMap K[X] (RatFunc K) g := by
      rw [← laurentToRatFunc_toLaurent, ← laurentToRatFunc_toLaurent, ← map_mul, hg]
      simp
    obtain ⟨q, rfl⟩ := X_sub_C_pow_dvd_of_mem_regularSubring hp h
    refine ⟨q, (LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_injective ?_⟩
    beta_reduce
    rw [← hg, map_mul, mul_comm]
    simp
  · rintro ⟨q, rfl⟩
    rw [laurentToRatFunc_toLaurent]
    exact algebraMap_mem_regularSubring 0 q

namespace RatFunc

/-- The substitution `T ↦ T⁻¹` acts on Laurent polynomials by inversion. -/
@[simp]
theorem branchPointAut_swap_zero_two_laurentToRatFunc (p : K[T;T⁻¹]) :
    branchPointAut K (swap 0 2) (laurentToRatFunc K p) =
      laurentToRatFunc K (LaurentPolynomial.invert p) := by
  have : (branchPointAut K (swap 0 2)).toAlgHom.comp (laurentToRatFunc K) =
      (laurentToRatFunc K).comp LaurentPolynomial.invert.toAlgHom :=
    LaurentPolynomial.algHom_ext (by simp)
  exact congr($this p)

/-- **The substitution `T ↦ T⁻¹` exchanges `A₀` and `A_∞`**: after the substitution, a function is
regular at `0` exactly when it was regular at `∞`. -/
theorem branchPointAut_swap_zero_two_mem_regularSubring_zero_iff {f : RatFunc K} :
    branchPointAut K (swap 0 2) f ∈ regularSubring 0 ↔ f ∈ (Place.infty K).integers := by
  -- The substitution carries the place at `0` to the place at `∞`, and it is its own inverse.
  have hmap := Place.map_branchPointAut_markedPlace (k := K) (swap 0 2) 0
  rw [swap_apply_left, Place.markedPlace_two] at hmap
  rw [← hmap, Place.mem_integers_map_iff, branchPointAut_swap_zero_two_symm,
    Place.markedPlace_zero, mem_regularSubring_zero_iff_mem_integers]

/-- The substitution `T ↦ T⁻¹` exchanges `A_∞` and `A₀`: after the substitution, a function is
regular at `∞` exactly when it was regular at `0`. -/
theorem branchPointAut_swap_zero_two_mem_integers_infty_iff {f : RatFunc K} :
    branchPointAut K (swap 0 2) f ∈ (Place.infty K).integers ↔ f ∈ regularSubring 0 := by
  rw [← branchPointAut_swap_zero_two_mem_regularSubring_zero_iff,
    branchPointAut_swap_zero_two_apply_apply]

end RatFunc

/-- **Laurent polynomials regular at infinity.** A Laurent polynomial, viewed in `K(T)`, is
regular at `T = ∞` exactly when all its coefficients of positive degree vanish. -/
theorem laurentToRatFunc_mem_integers_infty_iff {p : K[T;T⁻¹]} :
    laurentToRatFunc K p ∈ (Place.infty K).integers ↔ ∀ n, 0 < n → p.coeff n = 0 := by
  rw [← RatFunc.branchPointAut_swap_zero_two_mem_regularSubring_zero_iff,
    RatFunc.branchPointAut_swap_zero_two_laurentToRatFunc,
    laurentToRatFunc_mem_regularSubring_zero_iff]
  simp only [LaurentPolynomial.invert_apply]
  exact ⟨fun h n hn ↦ by simpa using h (-n) (by omega), fun h n hn ↦ h (-n) (by omega)⟩

/-- A Laurent polynomial, viewed in `K(T)`, is regular at both `T = 0` and `T = ∞` exactly when it
is constant. -/
theorem laurentToRatFunc_mem_regularSubring_zero_and_mem_integers_infty_iff {p : K[T;T⁻¹]} :
    laurentToRatFunc K p ∈ regularSubring 0 ∧ laurentToRatFunc K p ∈ (Place.infty K).integers ↔
      ∃ a, LaurentPolynomial.C a = p := by
  refine ⟨fun ⟨h0, hinf⟩ ↦ ?_, ?_⟩
  · obtain ⟨q, rfl⟩ :=
      exists_toLaurent_eq_iff.mpr (laurentToRatFunc_mem_regularSubring_zero_iff.mp h0)
    have hq : q.degree ≤ 0 := degree_le_iff_coeff_zero q 0 |>.mpr fun m hm ↦ by
      have := laurentToRatFunc_mem_integers_infty_iff.mp hinf m (by exact_mod_cast hm)
      rwa [LaurentPolynomial.coeff_toLaurent_natCast] at this
    exact ⟨q.coeff 0, by rw [eq_C_of_degree_le_zero hq, Polynomial.toLaurent_C, coeff_C_zero]⟩
  · rintro ⟨a, rfl⟩
    rw [AlgHom.apply_laurentPolynomial_C]
    exact ⟨algebraMap_mem_regularSubring 0 (C a), (Place.infty K).algebraMap_mem_integers a⟩

/-- A rational function is constant exactly when it is a Laurent polynomial regular at both `T = 0`
and `T = ∞`. -/
theorem exists_algebraMap_eq_iff_mem_range_laurentToRatFunc {f : RatFunc K} :
    (∃ c : K, algebraMap K (RatFunc K) c = f) ↔
      f ∈ (laurentToRatFunc K).range ∧ f ∈ regularSubring 0 ∧ f ∈ (Place.infty K).integers := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨(laurentToRatFunc K).range.algebraMap_mem c, by simp,
      (Place.infty K).algebraMap_mem_integers c⟩
  · rintro ⟨⟨p, rfl⟩, h⟩
    obtain ⟨c, rfl⟩ := laurentToRatFunc_mem_regularSubring_zero_and_mem_integers_infty_iff.1 h
    exact ⟨c, by simp⟩

variable {R : Type*} [CommRing R]

/-- **Laurent polynomials regular at zero, with coefficients from `R`.** For a ring map
`φ : R →+* K`, the Laurent polynomials with coefficients from `R` that are regular at `T = 0` are
the polynomials with coefficients from `R`. For `φ = RingHom.id K` this is
`K[T, T⁻¹] ∩ A₀ = K[T]`, and for `ℤ → ℚ` it is `ℤ[T, T⁻¹] ∩ A₀ = ℤ[T]`. -/
theorem range_laurentToRatFunc_comp_mapRingHom_inf_regularSubring (φ : R →+* K) :
    ((laurentToRatFunc K).toRingHom.comp (AddMonoidAlgebra.mapRingHom ℤ φ)).range ⊓
        regularSubring (0 : K) =
      ((algebraMap K[X] (RatFunc K)).comp (mapRingHom φ)).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨p, rfl⟩, h0⟩
    obtain ⟨q, hq⟩ :=
      exists_toLaurent_eq_iff.mpr (laurentToRatFunc_mem_regularSubring_zero_iff.mp h0)
    -- The image of `p` is the polynomial `q`, whose coefficients are the images of those of the
    -- nonnegative part of `p`.
    refine ⟨LaurentPolynomial.trunc p, ?_⟩
    have : (LaurentPolynomial.trunc p).map φ = q := by
      ext n
      rw [coeff_map, LaurentPolynomial.coeff_trunc, ← LaurentPolynomial.coeff_toLaurent_natCast,
        hq, AddMonoidAlgebra.coeff_mapRingHom]
    simp [this, ← hq]
  · rintro _ ⟨q, rfl⟩
    refine ⟨⟨q.toLaurent, ?_⟩, algebraMap_mem_regularSubring 0 _⟩
    simp [← RingHom.comp_apply, ← LaurentPolynomial.toLaurent_comp_mapRingHom]

/-- **Laurent polynomials regular at zero and infinity, with coefficients from `R`.** For a ring
map `φ : R →+* K`, the Laurent polynomials with coefficients from `R` that are regular at `T = 0`
and at `T = ∞` are the constants from `R`. For `φ = RingHom.id K` this is
`K[T, T⁻¹] ∩ A₀ ∩ A_∞ = K`, and for `ℤ → ℚ` it is `ℤ[T, T⁻¹] ∩ A₀ ∩ A_∞ = ℤ`. -/
theorem range_laurentToRatFunc_comp_mapRingHom_inf_regularSubring_inf_integers_infty
    (φ : R →+* K) :
    ((laurentToRatFunc K).toRingHom.comp (AddMonoidAlgebra.mapRingHom ℤ φ)).range ⊓
        regularSubring (0 : K) ⊓ (Place.infty K).integers.toSubring =
      ((algebraMap K (RatFunc K)).comp φ).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨⟨p, rfl⟩, h0⟩, hinf⟩
    obtain ⟨a, ha⟩ := laurentToRatFunc_mem_regularSubring_zero_and_mem_integers_infty_iff.mp
      ⟨h0, hinf⟩
    refine ⟨p.coeff 0, ?_⟩
    have : a = φ (p.coeff 0) := by
      rw [← AddMonoidAlgebra.coeff_mapRingHom, ← ha]
      simp
    simp [← ha, this]
  · rintro _ ⟨a, rfl⟩
    refine ⟨⟨⟨LaurentPolynomial.C a, by simp⟩, by simp⟩, ?_⟩
    exact (Place.infty K).algebraMap_mem_integers (φ a)

/-- **The substitution `T ↦ T⁻¹` preserves Laurent polynomials.** For a ring map `φ : R →+* K`,
`T ↦ T⁻¹` maps the Laurent polynomials with coefficients from `R` onto themselves. -/
theorem RatFunc.map_branchPointAut_swap_zero_two_range_laurentToRatFunc_comp_mapRingHom
    (φ : R →+* K) :
    ((laurentToRatFunc K).toRingHom.comp (AddMonoidAlgebra.mapRingHom ℤ φ)).range.map
        (RatFunc.branchPointAut K (swap 0 2) : RatFunc K →+* RatFunc K) =
      ((laurentToRatFunc K).toRingHom.comp (AddMonoidAlgebra.mapRingHom ℤ φ)).range := by
  have key (p : R[T;T⁻¹]) : RatFunc.branchPointAut K (swap 0 2)
      (laurentToRatFunc K (AddMonoidAlgebra.mapRingHom ℤ φ p)) =
        laurentToRatFunc K (AddMonoidAlgebra.mapRingHom ℤ φ (LaurentPolynomial.invert p)) := by
    rw [RatFunc.branchPointAut_swap_zero_two_laurentToRatFunc,
      LaurentPolynomial.mapRingHom_invert]
  refine le_antisymm ?_ fun _ ⟨p, hp⟩ ↦ ⟨_, ⟨LaurentPolynomial.invert p, rfl⟩, ?_⟩
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨LaurentPolynomial.invert p, (key p).symm⟩
  · simp only [← hp, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, key, LaurentPolynomial.involutive_invert p]

/-- **`A₀ ∩ A_∞` is larger than the constants.** The constants form a proper subring of the
functions regular at both `T = 0` and `T = ∞`: `T / (1 + T²)` is regular at both without being
constant. So the Laurent hypothesis in
`TauCeti.range_laurentToRatFunc_comp_mapRingHom_inf_regularSubring_inf_integers_infty` cannot be
dropped. -/
theorem range_algebraMap_lt_regularSubring_zero_inf_integers_infty :
    (algebraMap K (RatFunc K)).range <
      regularSubring (0 : K) ⊓ (Place.infty K).integers.toSubring := by
  refine lt_of_le_of_ne ?_ fun h ↦ ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨by simp, (Place.infty K).algebraMap_mem_integers a⟩
  · have hne : (1 + X ^ 2 : K[X]) ≠ 0 := fun h ↦ by simpa using congrArg (eval 0) h
    obtain ⟨f, hf⟩ : ∃ f : RatFunc K,
        f = algebraMap K[X] (RatFunc K) X * (algebraMap K[X] (RatFunc K) (1 + X ^ 2))⁻¹ :=
      ⟨_, rfl⟩
    -- `f = T / (1 + T²)` is invariant under `T ↦ T⁻¹` and regular at `0`, hence also at `∞`.
    have hσ : RatFunc.branchPointAut K (swap 0 2) f = f := by
      have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
      have h1 : (RatFunc.X ^ 2 + 1 : RatFunc K) ≠ 0 := by
        simpa [add_comm] using RatFunc.algebraMap_ne_zero hne
      have h1' : (1 + RatFunc.X ^ 2 : RatFunc K) ≠ 0 := by rwa [add_comm]
      rw [hf]
      simp only [RatFunc.algebraMap_X, map_add, map_one, map_pow, map_mul,
        RatFunc.branchPointAut_swap_zero_two_X, map_inv₀, inv_pow]
      field_simp
      ring
    have h0 : f ∈ regularSubring 0 := by
      rw [hf]
      exact mul_mem (algebraMap_mem_regularSubring 0 X)
        ((inv_algebraMap_mem_regularSubring_iff hne).mpr (by simp))
    have hinf : f ∈ (Place.infty K).integers := by
      rw [← hσ]
      exact RatFunc.branchPointAut_swap_zero_two_mem_integers_infty_iff.mpr h0
    -- A constant `c` with `c (1 + T²) = T` would vanish at `0`, forcing `T = 0`.
    obtain ⟨c, hc⟩ : f ∈ (algebraMap K (RatFunc K)).range := h ▸ ⟨h0, hinf⟩
    have : (X : K[X]) = C c * (1 + X ^ 2) := by
      apply RatFunc.algebraMap_injective K
      have hC : algebraMap K[X] (RatFunc K) (C c) = algebraMap K (RatFunc K) c := by simp
      rw [map_mul, hC, hc, hf, inv_mul_cancel_right₀ (RatFunc.algebraMap_ne_zero hne)]
    obtain rfl : c = 0 := by simpa using (congrArg (eval 0) this).symm
    simp at this

end TauCeti
