/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Bivariate

/-!
# Telescoping certificates at the values of a bivariate hypergeometric term

Let `F : ℕ → ℤ → K` have the shift quotients `u` and `v`. A telescoping identity
`∑ⱼ aⱼ(n) ∏_{i < j} u(n + i, k) = R(n, k + 1) v(n, k) - R(n, k)` of rational functions, with
certificate `R = U / V`, is formally the quotient by `F(n, k)` of the relation
`∑ⱼ aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)` with `G = R F`. This file shows that the relation
between the values holds at every `(n, k) : ℕ × ℤ` off the zero set of a nonzero polynomial `D`.

Some points have to be excluded, since the denominators of `u`, `v` and `R` can vanish at points of
`ℕ × ℤ`. For `F(n, k) = C(n, k)`, `a = (2, -1)` and `R = k / (n - k + 1)`, with `x / 0 = 0`, the
relation between the values fails at `k = n` and at `k = n + 1`, for every `n`.

As for the shift quotients, characteristic zero is the case of interest, although it is not assumed:
there every polynomial `D ≠ 0` has points of `ℕ × ℤ` with `D(n, k) ≠ 0`, while in positive
characteristic `D` may vanish at all of them.

## Main results

* `TauCeti.HasShiftQuotients.exists_mul_telescoping`: over an integral domain, the relation
  multiplied by `V(n, k) V(n, k + 1)`; the polynomial `D` depends only on `F`, `u`, `v` and the
  order `J`, not on the certificate.
* `TauCeti.HasShiftQuotients.exists_telescoping`: over a field, the relation itself, with
  `G(n, k) = U(n, k) / V(n, k) * F(n, k)`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Section 7.1, p. 126, for the
  use of a rational certificate in the case `J = 1`, `a = (-1, 1)`.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Texts and Monographs in Symbolic Computation,
  Springer, 2011, Section 5.2, p. 93, for the shift quotients.
-/

public section

open MvPolynomial Finset

namespace TauCeti

section CommRing

variable {K : Type*} [CommRing K]

/-- The value of `P(n, k + 1)` at `(n, k)` is the value of `P` at `(n, k + 1)`. -/
private theorem evalNK_polyShift_zero_one (n : ℕ) (k : ℤ) (P : MvPolynomial (Fin 2) K) :
    evalNK n k (RatFunc₂.polyShift 0 1 P) = evalNK n (k + 1) P := by
  simpa using RatFunc₂.evalNK_polyShift n k 0 1 P

/-- If `Q(n, k) F(n + 1, k) = P(n, k) F(n, k)` for every `n`, then
`(∏_{i < j} Q(n + i, k)) F(n + j, k) = (∏_{i < j} P(n + i, k)) F(n, k)`. -/
private theorem evalNK_prod_polyShift_mul {F : ℕ → ℤ → K} {P Q : MvPolynomial (Fin 2) K} {k : ℤ}
    (h : ∀ n : ℕ, evalNK n k Q * F (n + 1) k = evalNK n k P * F n k) (n j : ℕ) :
    evalNK n k (∏ i ∈ range j, RatFunc₂.polyShift i 0 Q) * F (n + j) k =
      evalNK n k (∏ i ∈ range j, RatFunc₂.polyShift i 0 P) * F n k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj := h (n + j)
    simp only [prod_range_succ, map_mul, RatFunc₂.evalNK_polyShift, add_zero, ← add_assoc]
    linear_combination evalNK n k (∏ i ∈ range j, RatFunc₂.polyShift i 0 Q) * hj +
      evalNK (n + j) k P * ih

variable [IsDomain K]

/-- The telescoping identity of rational functions with the denominators cleared. -/
private theorem sum_mul_eq_of_telescoping {P₁ Q₁ P₂ Q₂ U V : MvPolynomial (Fin 2) K}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) {J : ℕ} {a : Fin (J + 1) → Polynomial K}
    (h : ∑ j : Fin (J + 1), RatFunc₂.polyN (a j) *
        ∏ i ∈ range j, RatFunc₂.shift i 0 (algebraMap _ (RatFunc₂ K) P₁ / algebraMap _ _ Q₁) =
      RatFunc₂.shift 0 1 (algebraMap _ _ U / algebraMap _ _ V) *
        (algebraMap _ (RatFunc₂ K) P₂ / algebraMap _ _ Q₂) -
          algebraMap _ _ U / algebraMap _ _ V) :
    (∑ j : Fin (J + 1), (a j).toMvPolynomial 0 * ((∏ i ∈ range j, RatFunc₂.polyShift i 0 P₁) *
        ∏ i ∈ Ico (j : ℕ) J, RatFunc₂.polyShift i 0 Q₁)) *
          (RatFunc₂.polyShift 0 1 V * V * Q₂) =
      (∏ i ∈ range J, RatFunc₂.polyShift i 0 Q₁) *
        (RatFunc₂.polyShift 0 1 U * P₂ * V - U * RatFunc₂.polyShift 0 1 V * Q₂) := by
  obtain rfl | hV := eq_or_ne V 0
  · simp
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K) (RatFunc₂ K)
  have hne {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) : algebraMap _ (RatFunc₂ K) P ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 hP
  have hterm (j : Fin (J + 1)) :
      algebraMap _ (RatFunc₂ K) ((a j).toMvPolynomial 0 *
        ((∏ i ∈ range j, RatFunc₂.polyShift i 0 P₁) *
          ∏ i ∈ Ico (j : ℕ) J, RatFunc₂.polyShift i 0 Q₁)) =
      algebraMap _ _ (∏ i ∈ range J, RatFunc₂.polyShift i 0 Q₁) * (RatFunc₂.polyN (a j) *
        ∏ i ∈ range j, RatFunc₂.shift i 0
          (algebraMap _ (RatFunc₂ K) P₁ / algebraMap _ _ Q₁)) := by
    have hprod := hne (prod_ne_zero_iff.2 fun i (_ : i ∈ range j) ↦
      RatFunc₂.polyShift_eq_zero_iff (s := i) (t := 0).not.2 hQ₁)
    rw [← prod_range_mul_prod_Ico _ j.is_le]
    simp only [map_div₀, RatFunc₂.shift_algebraMap, prod_div_distrib, ← map_prod, map_mul,
      RatFunc₂.polyN_apply]
    field_simp
  have hSV := hne (RatFunc₂.polyShift_eq_zero_iff (s := 0) (t := 1).not.2 hV)
  have hV' := hne hV
  have hQ₂' := hne hQ₂
  apply hinj
  rw [map_mul, map_sum, sum_congr rfl fun j _ ↦ hterm j, ← mul_sum, h]
  simp only [map_div₀, RatFunc₂.shift_algebraMap, map_mul, map_sub]
  field_simp

/-- **Telescoping certificates at the values**, with the denominators of the certificate cleared.
Let `F` have the shift quotients `u` and `v`. For every `J` there is a polynomial `D ≠ 0` such that
every identity `∑_{j ≤ J} aⱼ(n) ∏_{i < j} u(n + i, k) = R(n, k + 1) v(n, k) - R(n, k)` of rational
functions with `R = U / V` gives, at each `(n, k)` with `D(n, k) ≠ 0`,
`V(n, k) V(n, k + 1) ∑ⱼ aⱼ(n) F(n + j, k) =
  V(n, k) U(n, k + 1) F(n, k + 1) - V(n, k + 1) U(n, k) F(n, k)`.
The identity says nothing at the points where `V(n, k) = V(n, k + 1) = 0`. -/
theorem HasShiftQuotients.exists_mul_telescoping {F : ℕ → ℤ → K} {u v : RatFunc₂ K}
    (hF : HasShiftQuotients F u v) (J : ℕ) :
    ∃ D : MvPolynomial (Fin 2) K, D ≠ 0 ∧
      ∀ (a : Fin (J + 1) → Polynomial K) (U V : MvPolynomial (Fin 2) K),
        ∑ j : Fin (J + 1), RatFunc₂.polyN (a j) * ∏ i ∈ range j, RatFunc₂.shift i 0 u =
          RatFunc₂.shift 0 1 (algebraMap _ _ U / algebraMap _ _ V) * v -
            algebraMap _ _ U / algebraMap _ _ V →
        ∀ (n : ℕ) (k : ℤ), evalNK n k D ≠ 0 →
          evalNK n k V * evalNK n (k + 1) V *
              ∑ j : Fin (J + 1), (a j).eval (n : K) * F (n + j) k =
            evalNK n k V * evalNK n (k + 1) U * F n (k + 1) -
              evalNK n (k + 1) V * evalNK n k U * F n k := by
  obtain ⟨P₁, Q₁, P₂, Q₂, hQ₁, hQ₂, -, -, rfl, rfl, hrel⟩ := hasShiftQuotients_iff.1 hF
  refine ⟨(∏ i ∈ range J, RatFunc₂.polyShift i 0 Q₁) * Q₂,
    mul_ne_zero (prod_ne_zero_iff.2 fun i _ ↦ RatFunc₂.polyShift_eq_zero_iff.not.2 hQ₁) hQ₂,
    fun a U V h n k hD ↦ ?_⟩
  -- Each `F(n + j, k)` is expressed by `F(n, k)`, over the common denominator `∏ Q₁(n + i, k)`.
  have hterm (j : Fin (J + 1)) :
      evalNK n k ((a j).toMvPolynomial 0 * ((∏ i ∈ range j, RatFunc₂.polyShift i 0 P₁) *
        ∏ i ∈ Ico (j : ℕ) J, RatFunc₂.polyShift i 0 Q₁)) * F n k =
      evalNK n k (∏ i ∈ range J, RatFunc₂.polyShift i 0 Q₁) *
        ((a j).eval (n : K) * F (n + j) k) := by
    have hj := evalNK_prod_polyShift_mul (fun n ↦ (hrel n k).1) n j
    rw [← prod_range_mul_prod_Ico _ j.is_le]
    simp only [map_mul, eval_toMvPolynomial, Matrix.cons_val_zero]
    linear_combination -((a j).eval (n : K) *
      evalNK n k (∏ i ∈ Ico (j : ℕ) J, RatFunc₂.polyShift i 0 Q₁)) * hj
  have hE := congrArg (evalNK n k · * F n k) (sum_mul_eq_of_telescoping hQ₁ hQ₂ h)
  simp only [map_mul, map_sub, evalNK_polyShift_zero_one] at hE hD
  rw [mul_right_comm, map_sum, sum_mul, sum_congr rfl fun j _ ↦ hterm j, ← mul_sum] at hE
  refine mul_left_cancel₀ hD ?_
  linear_combination hE - evalNK n k (∏ i ∈ range J, RatFunc₂.polyShift i 0 Q₁) *
    evalNK n k V * evalNK n (k + 1) U * (hrel n k).2

end CommRing

/-- **Telescoping certificates at the values.** Let `F` have the shift quotients `u` and `v`, and
let `∑_{j ≤ J} aⱼ(n) ∏_{i < j} u(n + i, k) = R(n, k + 1) v(n, k) - R(n, k)` as rational functions,
with `R = U / V`. Then there is a polynomial `D ≠ 0` such that
`∑ⱼ aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)`, with `G(n, k) = U(n, k) / V(n, k) * F(n, k)`, at
every `(n, k) : ℕ × ℤ` with `D(n, k) ≠ 0`. For `V = 0` the certificate and `G` are `0`. -/
theorem HasShiftQuotients.exists_telescoping {K : Type*} [Field K] {F : ℕ → ℤ → K}
    {u v : RatFunc₂ K} (hF : HasShiftQuotients F u v) {J : ℕ} (a : Fin (J + 1) → Polynomial K)
    {U V : MvPolynomial (Fin 2) K}
    (h : ∑ j : Fin (J + 1), RatFunc₂.polyN (a j) * ∏ i ∈ range j, RatFunc₂.shift i 0 u =
      RatFunc₂.shift 0 1 (algebraMap _ _ U / algebraMap _ _ V) * v -
        algebraMap _ _ U / algebraMap _ _ V) :
    ∃ D : MvPolynomial (Fin 2) K, D ≠ 0 ∧ ∀ (n : ℕ) (k : ℤ), evalNK n k D ≠ 0 →
      ∑ j : Fin (J + 1), (a j).eval (n : K) * F (n + j) k =
        evalNK n (k + 1) U / evalNK n (k + 1) V * F n (k + 1) -
          evalNK n k U / evalNK n k V * F n k := by
  obtain ⟨D, hD0, hD⟩ := hF.exists_mul_telescoping J
  obtain rfl | hV := eq_or_ne V 0
  · -- The certificate is `0 = 0 / 1`.
    refine ⟨D, hD0, fun n k hnk ↦ ?_⟩
    simpa using hD a 0 1 (by simpa using h) n k hnk
  refine ⟨D * (V * RatFunc₂.polyShift 0 1 V),
    mul_ne_zero hD0 (mul_ne_zero hV (RatFunc₂.polyShift_eq_zero_iff.not.2 hV)), fun n k hnk ↦ ?_⟩
  simp only [map_mul, evalNK_polyShift_zero_one, mul_ne_zero_iff] at hnk
  obtain ⟨hnkD, hV₀, hV₁⟩ := hnk
  have := hD a U V h n k hnkD
  field_simp
  linear_combination this

end TauCeti
