/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Basic
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.MonomialCurve.TwoGenerator
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Tate expansions of polynomials in `c₄` and `c₆`

Let `A` be a commutative ring. A polynomial `p(c₄, c₆)` over `A` has a **Tate expansion**
`TauCeti.cInvariantExpansion A p ∈ A⟦q⟧`, its value at the invariants
`c₄(q) = 1 + 240q + ⋯` and `c₆(q) = -1 + 504q + ⋯` of the Tate curve. Its constant term is
`p(1, -1)`. This file studies the expansions of the polynomials which are weighted homogeneous for
the weights `4` and `6` of `c₄` and `c₆`.

* Such a polynomial has expansion without constant term if and only if it is `c₄³ - c₆²` times
  another one, of weight smaller by `12`
  (`TauCeti.constantCoeff_cInvariantExpansion_eq_zero_iff`).
* **The expansion principle** (`TauCeti.mem_coeffsIn_of_coeff_cInvariantExpansion_mem`): let `A` be
  an algebra over a ring `R`, and `S` an `R`-submodule of `A` which contains every `a ∈ A` with
  `6a ∈ S`, for example any submodule if `6` is invertible in `R`. If the coefficients of the
  expansion of such a polynomial lie in `S`, so do those of the polynomial.
* For `S = 0` this says that such a polynomial is determined by its expansion, if `6` is not a zero
  divisor (`TauCeti.eq_zero_of_cInvariantExpansion_eq_zero`). For the image `S` of `R` it says that
  a polynomial whose expansion has coefficients in `S` is itself defined over `R`, if `S` contains
  every `a ∈ A` with `6a ∈ S`, for example if `6` is invertible in `R`
  (`TauCeti.exists_map_eq_of_coeff_cInvariantExpansion_mem_range`).

The condition on `6` cannot be dropped: `c₄³ - c₆²` has expansion `1728Δ(q)`, which vanishes in
characteristics `2` and `3`.

The proof is by induction on the weight. Subtracting a multiple of a monomial of the same weight
removes the constant term, and the difference is divisible by `c₄³ - c₆² = 1728Δ`, whose expansion
is `1728q` times a unit. The factor `1728` divides `6⁶`, so the condition on `S` removes it.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.6: the `q`-expansion principle
  with coefficients in a module.
-/

public section

open PowerSeries WeierstrassCurve
open scoped LaurentSeries

namespace TauCeti

section Expansion

variable (A : Type*) [CommRing A]

/-- **The Tate expansion of a polynomial in `c₄` and `c₆`**: its value in `A⟦q⟧` at the invariants
of the Tate curve. The variables `0` and `1` stand for `c₄` and `c₆`. -/
noncomputable def cInvariantExpansion : MvPolynomial (Fin 2) A →ₐ[A] A⟦X⟧ :=
  MvPolynomial.aeval
    ![map (Int.castRingHom A) tateCurve.c₄, map (Int.castRingHom A) tateCurve.c₆]

/-- The Tate expansion of `p` is the value of `p` at the invariants of the Tate curve in `A⟦q⟧`. -/
theorem cInvariantExpansion_apply (p : MvPolynomial (Fin 2) A) :
    cInvariantExpansion A p = MvPolynomial.aeval
      ![map (Int.castRingHom A) tateCurve.c₄, map (Int.castRingHom A) tateCurve.c₆] p :=
  (rfl)

@[simp]
theorem cInvariantExpansion_X_zero :
    cInvariantExpansion A (.X 0) = map (Int.castRingHom A) tateCurve.c₄ := by
  simp [cInvariantExpansion_apply]

@[simp]
theorem cInvariantExpansion_X_one :
    cInvariantExpansion A (.X 1) = map (Int.castRingHom A) tateCurve.c₆ := by
  simp [cInvariantExpansion_apply]

variable {A}

/-- The image of the Tate expansion of `p` under a ring homomorphism is the value of `p` at the
images of the invariants of the Tate curve. -/
private theorem ringHom_cInvariantExpansion {B : Type*} [CommRing B] (φ : A⟦X⟧ →+* B)
    (p : MvPolynomial (Fin 2) A) :
    φ (cInvariantExpansion A p) = p.eval₂ (φ.comp (algebraMap A A⟦X⟧))
      ![φ (map (Int.castRingHom A) tateCurve.c₄), φ (map (Int.castRingHom A) tateCurve.c₆)] := by
  rw [cInvariantExpansion_apply, MvPolynomial.map_aeval, MvPolynomial.coe_eval₂Hom]
  congr 1
  ext1 i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- In `A⸨q⸩` the Tate expansion of `p` is the value of `p` at the invariants of the Tate curve. -/
theorem coe_cInvariantExpansion (p : MvPolynomial (Fin 2) A) :
    (cInvariantExpansion A p : A⸨X⸩) =
      MvPolynomial.aeval ![(tateCurveLaurent A).c₄, (tateCurveLaurent A).c₆] p := by
  rw [ringHom_cInvariantExpansion, HahnSeries.ofPowerSeries_comp_algebraMap, tateCurveLaurent_c₄,
    tateCurveLaurent_c₆, MvPolynomial.aeval_def]

/-- The constant term of the Tate expansion of `p(c₄, c₆)` is `p(1, -1)`. -/
@[simp]
theorem constantCoeff_cInvariantExpansion (p : MvPolynomial (Fin 2) A) :
    constantCoeff (cInvariantExpansion A p) = MvPolynomial.aeval ![(1 : A), -1] p := by
  have h : constantCoeff.comp (algebraMap A A⟦X⟧) = algebraMap A A := by
    ext a
    simp
  have h₆ : constantCoeff tateCurve.c₆ = -1 := by simp
  rw [ringHom_cInvariantExpansion, h, MvPolynomial.aeval_def, constantCoeff_map, constantCoeff_map,
    constantCoeff_tateCurve_c₄, h₆, map_neg, map_one]

/-- The Tate expansion is compatible with ring homomorphisms. -/
@[simp]
theorem cInvariantExpansion_map {B : Type*} [CommRing B] (φ : A →+* B)
    (p : MvPolynomial (Fin 2) A) :
    cInvariantExpansion B (.map φ p) = map φ (cInvariantExpansion A p) := by
  have h : (map φ).comp (algebraMap A A⟦X⟧) = (algebraMap B B⟦X⟧).comp φ := by
    ext1 a
    simp
  rw [ringHom_cInvariantExpansion, h, map_map_intCastRingHom, map_map_intCastRingHom,
    cInvariantExpansion_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]

/-- The Tate expansion of `c₄³ - c₆²` is `1728Δ(q)`. -/
theorem cInvariantExpansion_X_pow_three_sub_X_sq :
    cInvariantExpansion A (.X 0 ^ 3 - .X 1 ^ 2) =
      1728 * map (Int.castRingHom A) tateCurve.Δ := by
  simp only [map_sub, map_pow, cInvariantExpansion_X_zero, cInvariantExpansion_X_one]
  rw [← map_pow, ← map_pow, ← map_sub, ← tateCurve.c_relation, map_mul, map_ofNat]

end Expansion

variable {A : Type*} [CommRing A] {p : MvPolynomial (Fin 2) A} {m : ℤ}

variable (A) in
/-- The polynomial `c₄³ - c₆²` has weight `12`. -/
theorem isWeightedHomogeneous_X_pow_three_sub_X_sq :
    (.X 0 ^ 3 - .X 1 ^ 2 : MvPolynomial (Fin 2) A).IsWeightedHomogeneous
      (![4, 6] : Fin 2 → ℤ) 12 :=
  ((MvPolynomial.isWeightedHomogeneous_X A (![4, 6] : Fin 2 → ℤ) 0).pow 3).sub
    ((MvPolynomial.isWeightedHomogeneous_X A (![4, 6] : Fin 2 → ℤ) 1).pow 2)

/-- **The Tate expansion of a weighted homogeneous polynomial in `c₄` and `c₆` has no constant term
if and only if the polynomial is `c₄³ - c₆²` times one of weight smaller by `12`.** -/
theorem constantCoeff_cInvariantExpansion_eq_zero_iff
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) m) :
    constantCoeff (cInvariantExpansion A p) = 0 ↔
      ∃ q : MvPolynomial (Fin 2) A, q.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) (m - 12) ∧
        p = (.X 0 ^ 3 - .X 1 ^ 2) * q := by
  classical
  rw [constantCoeff_cInvariantExpansion]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain rfl | hp0 := eq_or_ne p 0
    · exact ⟨0, MvPolynomial.isWeightedHomogeneous_zero _ _ _, by simp⟩
    obtain ⟨d₀, hd₀⟩ := MvPolynomial.ne_zero_iff.mp hp0
    -- `p` is also homogeneous for the weights `2` and `3`, and `(1, -1) = ((-1) ^ 2, (-1) ^ 3)`
    have hp' : p.IsWeightedHomogeneous ![2, 3] (Finsupp.weight ![2, 3] d₀) := fun d hd ↦ by
      have := (hp hd).trans (hp hd₀).symm
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this ⊢
      omega
    have hdvd : .X 1 ^ 2 - .X 0 ^ 3 ∣ p :=
      (hp'.X_pow_sub_X_pow_dvd_iff (by decide) isUnit_neg_one.isRegular).mpr (by
        convert h using 3
        norm_num)
    rw [← neg_sub, neg_dvd] at hdvd
    let := MvPolynomial.weightedGradedAlgebra A (![4, 6] : Fin 2 → ℤ)
    exact GradedAlgebra.exists_mem_eq_mul_of_dvd
      (MvPolynomial.weightedHomogeneousSubmodule A (![4, 6] : Fin 2 → ℤ))
      (isWeightedHomogeneous_X_pow_three_sub_X_sq A) (by simpa using hp) hdvd
  · rintro ⟨q, -, rfl⟩
    simp

section Submodule

variable {R : Type*} [CommRing R] [Algebra R A]

/-- Let `S` be a submodule which contains every `a` with `6a ∈ S`. If the coefficients of the Tate
expansion of `(c₄³ - c₆²) q` lie in `S`, so do those of the expansion of `q`: the expansion of
`c₄³ - c₆²` is `1728X` times a unit of `ℤ⟦X⟧`. -/
private theorem coeff_cInvariantExpansion_mem_of_mul_mem {S : Submodule R A}
    (hS : ∀ a : A, (6 : R) • a ∈ S → a ∈ S)
    {q : MvPolynomial (Fin 2) A}
    (h : ∀ i, coeff i (cInvariantExpansion A ((.X 0 ^ 3 - .X 1 ^ 2) * q)) ∈ S) (i : ℕ) :
    coeff i (cInvariantExpansion A q) ∈ S := by
  obtain ⟨u, -, hu, hΔ⟩ := exists_tateCurve_Δ_eq_X_mul
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have h1 := coeff_map_mul_mem (S := S.restrictScalars ℤ) v
    (fun j ↦ (S.restrictScalars_mem ℤ _).mpr (h j)) (i + 1)
  rw [Submodule.restrictScalars_mem, algebraMap_int_eq] at h1
  have h2 : map (Int.castRingHom A) v * cInvariantExpansion A ((.X 0 ^ 3 - .X 1 ^ 2) * q) =
      X * (C 1728 * cInvariantExpansion A q) := by
    have h3 := congrArg (map (Int.castRingHom A)) hv
    rw [map_mul, map_one] at h3
    rw [map_mul, cInvariantExpansion_X_pow_three_sub_X_sq, hΔ, map_mul, map_X, map_ofNat]
    linear_combination 1728 * X * cInvariantExpansion A q * h3
  rw [h2, coeff_succ_X_mul, coeff_C_mul] at h1
  -- `1728` divides `6 ^ 6`, so it suffices to divide by `6` six times
  have h3 : (6 : R) • (6 : R) • (6 : R) • (6 : R) • (6 : R) • (6 : R) •
      coeff i (cInvariantExpansion A q) ∈ S := by
    convert S.smul_mem (27 : R) h1 using 1
    simp only [Algebra.smul_def, map_ofNat]
    ring
  exact hS _ (hS _ (hS _ (hS _ (hS _ (hS _ h3)))))

/-- **The expansion principle for polynomials in `c₄` and `c₆`.** Let `A` be an algebra over a ring
`R`, let `S` be an `R`-submodule of `A` which contains every `a` with `6a ∈ S`, for example any
submodule if `6` is invertible in `R`, and let `p` be weighted homogeneous for the weights `4` and
`6`. If the coefficients of the Tate expansion of `p` lie in
`S`, so do the coefficients of `p`. -/
theorem mem_coeffsIn_of_coeff_cInvariantExpansion_mem {S : Submodule R A}
    (hS : ∀ a : A, (6 : R) • a ∈ S → a ∈ S)
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) m)
    (h : ∀ i, coeff i (cInvariantExpansion A p) ∈ S) : p ∈ MvPolynomial.coeffsIn (Fin 2) S := by
  -- induct on the weight, in steps of `12`
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m < 12 * j := ⟨m.toNat + 1, by omega⟩
  induction j generalizing p m with
  | zero =>
    rw [hp.eq_zero_of_neg (by intro i; fin_cases i <;> simp) (by simpa using hj)]
    exact zero_mem _
  | succ j ih =>
    obtain rfl | hp0 := eq_or_ne p 0
    · exact zero_mem _
    obtain ⟨d₀, hd₀⟩ := MvPolynomial.ne_zero_iff.mp hp0
    -- a monomial of weight `m` with the same constant term as `p`
    obtain ⟨c, hcS, hc⟩ : ∃ c ∈ S, constantCoeff (cInvariantExpansion A (.monomial d₀ c)) =
        constantCoeff (cInvariantExpansion A p) := by
      have h0 := h 0
      rw [coeff_zero_eq_constantCoeff_apply] at h0
      refine ⟨(-1) ^ d₀ 1 * constantCoeff (cInvariantExpansion A p), ?_, ?_⟩
      · rcases neg_one_pow_eq_or A (d₀ 1) with h1 | h1 <;> rw [h1] <;> simpa using h0
      · rw [constantCoeff_cInvariantExpansion, MvPolynomial.aeval_monomial]
        simp [Finsupp.prod_fintype, mul_right_comm, ← mul_pow]
    have hcE (i : ℕ) : coeff i (cInvariantExpansion A (.monomial d₀ c)) ∈ S := by
      have h1 : cInvariantExpansion A (.monomial d₀ c) =
          map (Int.castRingHom A) (tateCurve.c₄ ^ d₀ 0 * tateCurve.c₆ ^ d₀ 1) * C c := by
        simp [MvPolynomial.monomial_fin_two]
        ring
      rw [h1, ← algebraMap_int_eq, ← S.restrictScalars_mem ℤ]
      refine coeff_map_mul_mem _ (fun i ↦ ?_) i
      rw [Submodule.restrictScalars_mem, coeff_C]
      split_ifs <;> simp [hcS]
    -- the difference is `c₄³ - c₆² = 1728Δ` times a polynomial `q` of weight `m - 12`
    obtain ⟨q, hq, hpq⟩ := (constantCoeff_cInvariantExpansion_eq_zero_iff
      (hp.sub (MvPolynomial.isWeightedHomogeneous_monomial _ _ c (hp hd₀)))).mp (by
        rw [map_sub, map_sub, hc, sub_self])
    have hqE := coeff_cInvariantExpansion_mem_of_mul_mem hS fun i ↦ by
      rw [← hpq, map_sub, map_sub]
      exact sub_mem (h i) (hcE i)
    have hqS := ih hq hqE (by push_cast at hj; omega)
    rw [← sub_add_cancel p (.monomial d₀ c), hpq, sub_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial]
    exact add_mem (sub_mem (MvPolynomial.monomial_mul_mem_coeffsIn.mpr hqS)
      (MvPolynomial.monomial_mul_mem_coeffsIn.mpr hqS))
      (MvPolynomial.monomial_mem_coeffsIn.mpr hcS)

/-- **A weighted homogeneous polynomial in `c₄` and `c₆` is determined by its Tate expansion**, over
a ring in which `6` is not a zero divisor. -/
theorem eq_zero_of_cInvariantExpansion_eq_zero (h6 : IsRegular (6 : A))
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) m) (h : cInvariantExpansion A p = 0) :
    p = 0 :=
  MvPolynomial.ext _ _ fun d ↦ by
    simpa using mem_coeffsIn_of_coeff_cInvariantExpansion_mem (S := (⊥ : Submodule A A))
      (fun a ha ↦ by simpa [h6.left.mul_left_eq_zero_iff] using ha) hp (by simp [h]) d

/-- **Descent of coefficients.** Let `A` be an `R`-algebra such that `a` is in the image of `R` if
`6a` is, for example any `R`-algebra if `6` is invertible in `R`. A weighted homogeneous polynomial
in `c₄` and `c₆` over `A` whose Tate expansion has coefficients in the image of `R` comes from a
polynomial over `R` of the same weight. -/
theorem exists_map_eq_of_coeff_cInvariantExpansion_mem_range
    (hR : ∀ a : A, (6 : R) • a ∈ LinearMap.range (Algebra.linearMap R A) →
      a ∈ LinearMap.range (Algebra.linearMap R A))
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) m)
    (h : ∀ i, coeff i (cInvariantExpansion A p) ∈ Set.range (algebraMap R A)) :
    ∃ q : MvPolynomial (Fin 2) R, q.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) m ∧
      q.map (algebraMap R A) = p := by
  classical
  obtain ⟨q, hq⟩ : p ∈ Set.range (MvPolynomial.map (algebraMap R A)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    exact MvPolynomial.mem_coeffsIn_iff_coeffs_subset.mp
      (mem_coeffsIn_of_coeff_cInvariantExpansion_mem hR hp h)
  refine ⟨MvPolynomial.weightedHomogeneousComponent _ m q,
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  ext d
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rw [← hq, MvPolynomial.coeff_map]
  · rw [map_zero, hp.coeff_eq_zero d hd]

end Submodule

end TauCeti
