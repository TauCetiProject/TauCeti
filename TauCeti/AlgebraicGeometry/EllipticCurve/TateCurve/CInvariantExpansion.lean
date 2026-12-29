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
  an algebra over a ring `R` in which `6` is invertible, and `S` an `R`-submodule of `A`. If the
  coefficients of the expansion of such a polynomial lie in `S`, so do those of the polynomial.
* For `S = 0` this says that such a polynomial is determined by its expansion
  (`TauCeti.eq_zero_of_cInvariantExpansion_eq_zero`). If `S` is the image of `R`, it says that a
  polynomial whose expansion has coefficients in `R` is itself defined over `R`
  (`TauCeti.exists_map_eq_of_coeff_cInvariantExpansion_mem_range`).

The invertibility of `6` cannot be dropped: `c₄³ - c₆²` has expansion `1728Δ(q)`, which vanishes in
characteristics `2` and `3`.

The proof is by induction on the weight. Subtracting a multiple of a monomial of the same weight
removes the constant term, and the difference is divisible by `c₄³ - c₆² = 1728Δ`, whose expansion
is `q` times a unit.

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

@[simp]
theorem cInvariantExpansion_X_zero :
    cInvariantExpansion A (.X 0) = map (Int.castRingHom A) tateCurve.c₄ := by
  simp [cInvariantExpansion]

@[simp]
theorem cInvariantExpansion_X_one :
    cInvariantExpansion A (.X 1) = map (Int.castRingHom A) tateCurve.c₆ := by
  simp [cInvariantExpansion]

variable {A}

/-- In `A⸨q⸩` the Tate expansion of `p` is the value of `p` at the invariants of the Tate curve. -/
theorem coe_cInvariantExpansion (p : MvPolynomial (Fin 2) A) :
    (cInvariantExpansion A p : A⸨X⸩) =
      MvPolynomial.aeval ![(tateCurveLaurent A).c₄, (tateCurveLaurent A).c₆] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq, LaurentSeries.algebraMap_eq_C_comp]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X]
    fin_cases i <;> simp

/-- The constant term of the Tate expansion of `p(c₄, c₆)` is `p(1, -1)`. -/
@[simp]
theorem constantCoeff_cInvariantExpansion (p : MvPolynomial (Fin 2) A) :
    constantCoeff (cInvariantExpansion A p) = MvPolynomial.aeval ![(1 : A), -1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X]
    have h (g : ℤ⟦X⟧) : constantCoeff (map (Int.castRingHom A) g) = (constantCoeff g : ℤ) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        eq_intCast]
    fin_cases i
    · simp [h, -tateCurve_c₄, constantCoeff_tateCurve_c₄]
    · have h₆ : constantCoeff tateCurve.c₆ = -1 := by simp
      simp [h, h₆, -tateCurve_c₆]

/-- The Tate expansion is compatible with ring homomorphisms. -/
@[simp]
theorem cInvariantExpansion_map {B : Type*} [CommRing B] (φ : A →+* B)
    (p : MvPolynomial (Fin 2) A) :
    cInvariantExpansion B (.map φ p) = map φ (cInvariantExpansion A p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.map_X]
    fin_cases i <;> simp [map_map_intCastRingHom, -tateCurve_c₄, -tateCurve_c₆]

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
      simp only [Finsupp.weight_apply, Finsupp.sum_fintype, zero_smul, implies_true,
        Fin.sum_univ_two] at this ⊢
      simp at this ⊢
      omega
    have hdvd : .X 1 ^ 2 - .X 0 ^ 3 ∣ p :=
      (hp'.X_pow_sub_X_pow_dvd_iff (by decide) isUnit_neg_one).mpr (by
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

/-- The power series over `A` with coefficients in a submodule `S` are stable under multiplication
by integral power series. -/
private theorem coeff_map_mul_mem (S : Submodule R A) (g : ℤ⟦X⟧) {f : A⟦X⟧}
    (hf : ∀ i, coeff i f ∈ S) (i : ℕ) : coeff i (map (Int.castRingHom A) g * f) ∈ S := by
  rw [coeff_mul]
  refine sum_mem fun x _ ↦ ?_
  simpa using S.toAddSubgroup.zsmul_mem (hf x.2) (coeff x.1 g)

/-- If the coefficients of the Tate expansion of `(c₄³ - c₆²) q` lie in a submodule over a ring in
which `6` is invertible, so do those of the expansion of `q`: the expansion of `c₄³ - c₆²` is
`1728 q` times a unit of `ℤ⟦q⟧`. -/
private theorem coeff_cInvariantExpansion_mem_of_mul_mem (h6 : IsUnit (6 : R)) (S : Submodule R A)
    {q : MvPolynomial (Fin 2) A}
    (h : ∀ i, coeff i (cInvariantExpansion A ((.X 0 ^ 3 - .X 1 ^ 2) * q)) ∈ S) (i : ℕ) :
    coeff i (cInvariantExpansion A q) ∈ S := by
  obtain ⟨u, -, hu, hΔ⟩ := exists_tateCurve_Δ_eq_X_mul
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have h1 := coeff_map_mul_mem S v h (i + 1)
  have h2 : map (Int.castRingHom A) v * cInvariantExpansion A ((.X 0 ^ 3 - .X 1 ^ 2) * q) =
      X * (C 1728 * cInvariantExpansion A q) := by
    have h3 := congrArg (map (Int.castRingHom A)) hv
    rw [map_mul, map_one] at h3
    rw [map_mul, cInvariantExpansion_X_pow_three_sub_X_sq, hΔ, map_mul, map_X, map_ofNat]
    linear_combination 1728 * X * cInvariantExpansion A q * h3
  have h1728 : IsUnit (1728 : R) := isUnit_of_dvd_unit ⟨27, by norm_num⟩ (h6.pow 6)
  rw [h2, coeff_succ_X_mul, coeff_C_mul] at h1
  exact (S.smul_mem_iff_of_isUnit h1728).mp (by simpa [Algebra.smul_def, map_ofNat] using h1)

/-- **The expansion principle for polynomials in `c₄` and `c₆`.** Let `A` be an algebra over a ring
`R` in which `6` is invertible, let `S` be an `R`-submodule of `A` and let `p` be weighted
homogeneous for the weights `4` and `6`. If the coefficients of the Tate expansion of `p` lie in
`S`, so do the coefficients of `p`. -/
theorem mem_coeffsIn_of_coeff_cInvariantExpansion_mem (h6 : IsUnit (6 : R)) (S : Submodule R A)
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
      rw [h1]
      refine coeff_map_mul_mem S _ (fun i ↦ ?_) i
      rw [coeff_C]
      split_ifs <;> simp [hcS]
    -- the difference is `c₄³ - c₆² = 1728Δ` times a polynomial `q` of weight `m - 12`
    obtain ⟨q, hq, hpq⟩ := (constantCoeff_cInvariantExpansion_eq_zero_iff
      (hp.sub (MvPolynomial.isWeightedHomogeneous_monomial _ _ c (hp hd₀)))).mp (by
        rw [map_sub, map_sub, hc, sub_self])
    have hqE := coeff_cInvariantExpansion_mem_of_mul_mem h6 S fun i ↦ by
      rw [← hpq, map_sub, map_sub]
      exact sub_mem (h i) (hcE i)
    have hqS := ih hq hqE (by push_cast at hj; omega)
    rw [← sub_add_cancel p (.monomial d₀ c), hpq, sub_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial]
    exact add_mem (sub_mem (MvPolynomial.monomial_mul_mem_coeffsIn.mpr hqS)
      (MvPolynomial.monomial_mul_mem_coeffsIn.mpr hqS))
      (MvPolynomial.monomial_mem_coeffsIn.mpr hcS)

/-- **A weighted homogeneous polynomial in `c₄` and `c₆` is determined by its Tate expansion**, over
a ring in which `6` is invertible. -/
theorem eq_zero_of_cInvariantExpansion_eq_zero (h6 : IsUnit (6 : A))
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) m) (h : cInvariantExpansion A p = 0) :
    p = 0 :=
  MvPolynomial.ext _ _ fun d ↦ by
    simpa using mem_coeffsIn_of_coeff_cInvariantExpansion_mem h6 (⊥ : Submodule A A) hp
      (by simp [h]) d

/-- **Descent of coefficients.** Let `6` be invertible in `R`. A weighted homogeneous polynomial in
`c₄` and `c₆` over an `R`-algebra whose Tate expansion has coefficients in the image of `R` comes
from a polynomial over `R` of the same weight. -/
theorem exists_map_eq_of_coeff_cInvariantExpansion_mem_range (h6 : IsUnit (6 : R))
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) m)
    (h : ∀ i, coeff i (cInvariantExpansion A p) ∈ Set.range (algebraMap R A)) :
    ∃ q : MvPolynomial (Fin 2) R, q.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) m ∧
      q.map (algebraMap R A) = p := by
  classical
  obtain ⟨q, hq⟩ : p ∈ Set.range (MvPolynomial.map (algebraMap R A)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    exact MvPolynomial.mem_coeffsIn_iff_coeffs_subset.mp
      (mem_coeffsIn_of_coeff_cInvariantExpansion_mem h6 (LinearMap.range (Algebra.linearMap R A))
        hp h)
  refine ⟨MvPolynomial.weightedHomogeneousComponent _ m q,
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  ext d
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rw [← hq, MvPolynomial.coeff_map]
  · rw [map_zero, hp.coeff_eq_zero d hd]

end Submodule

end TauCeti
