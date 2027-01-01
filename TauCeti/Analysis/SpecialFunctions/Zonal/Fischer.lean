/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Fischer
public import TauCeti.Analysis.SpecialFunctions.Zonal.Harmonic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Zonal harmonics and the Fischer pairing

On harmonic homogeneous polynomials, a zonal harmonic represents evaluation at its
axis up to a constant. For `n ≥ 2` the matrix of zonal polynomial values on the unit sphere
is a positive multiple of a Gram matrix, so it is positive semidefinite
(`posSemidef_zonalPolynomial_inner`). In particular, summing its entries gives the positivity
inequality used in the linear programming bound for spherical codes.
When the sum is zero, the sum of the zonal harmonics is the zero polynomial,
so the zonal sum vanishes at every unit vector
(Cohn, *Packing, coding, and ground states*, Lecture 4, §5).

For a zonal expansion with nonnegative coefficients in positive degrees,
`mul_sum_sum_zonalPolynomial_nonneg` gives the nonnegativity of each such degree's
contribution to the double sum over unit vectors.
-/

public section

open MvPolynomial Finset
open scoped InnerProductSpace

namespace TauCeti

variable {n k : ℕ}

/-- The Fischer pairing with a zonal harmonic on the degree-`k` harmonic subspace
is evaluation at its axis, scaled by `k!` times the degree-`k` coefficient of the zonal
polynomial. -/
theorem fischerRe_zonalHarmonic {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ harmonicSubmodule (Fin n) ℝ k) (x : EuclideanSpace ℝ (Fin n)) :
    fischerRe (zonalHarmonic n k x) p =
      (zonalPolynomial n k).coeff k * k.factorial * eval (fun i ↦ x i) p := by
  obtain ⟨hdeg, hΔ⟩ := mem_harmonicSubmodule_iff.mp hp
  rw [zonalHarmonic_def, map_sum, LinearMap.sum_apply, sum_eq_single_of_mem k (by simp)]
  · simp [← smul_eq_C_mul, hdeg.fischerRe_linearForm_pow, mul_assoc]
  intro j hj hjk
  split_ifs with he
  · obtain ⟨a, ha⟩ := he
    have hj' := mem_range.mp hj
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (k - j) / 2 ≠ 0)
    rw [hb, pow_succ, ← mul_assoc, mul_comm _ (normSq _ _), fischerRe_normSq_mul_left, hΔ,
      map_zero]
  · simp

/-- The degree-`k` coefficient of the normalized zonal polynomial is strictly positive
in dimension at least two. -/
theorem coeff_zonalPolynomial_pos (hn : 2 ≤ n) (k : ℕ) :
    0 < (zonalPolynomial n k).coeff k := by
  let z : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hz : ‖z‖ = 1 := by simp [z]
  have he := fischerRe_zonalHarmonic (zonalHarmonic_mem_harmonicSubmodule hn k hz) z
  rw [eval_zonalHarmonic_self hn k hz, mul_one] at he
  apply pos_of_mul_pos_left _ (Nat.cast_nonneg k.factorial)
  rw [← he]
  refine lt_of_le_of_ne (fischerRe_self_nonneg _) (Ne.symm ?_)
  intro h
  have := eval_zonalHarmonic_self hn k hz
  simp [fischerRe_self_eq_zero.mp h] at this

variable {C : Finset (EuclideanSpace ℝ (Fin n))}

/-- The Fischer squared norm of a weighted sum of zonal harmonics is the corresponding
quadratic form scaled by the degree-`k` coefficient times `k!`. -/
theorem fischerRe_sum_smul_zonalHarmonic_self {ι : Type*} (hn : 2 ≤ n) (k : ℕ)
    {s : Finset ι} {v : ι → EuclideanSpace ℝ (Fin n)} (hv : ∀ i ∈ s, ‖v i‖ = 1) (c : ι → ℝ) :
    fischerRe (∑ i ∈ s, c i • zonalHarmonic n k (v i)) (∑ i ∈ s, c i • zonalHarmonic n k (v i)) =
      (zonalPolynomial n k).coeff k * k.factorial *
        ∑ i ∈ s, ∑ j ∈ s, c i * (zonalPolynomial n k).eval ⟪v i, v j⟫_ℝ * c j := by
  simp only [map_sum, LinearMap.sum_apply, mul_sum]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [fischerRe_zonalHarmonic (zonalHarmonic_mem_harmonicSubmodule hn k (hv i hi)),
    eval_zonalHarmonic hn k _ (hv j hj)]
  ring

/-- The Fischer squared norm of the sum of zonal harmonics is the double zonal sum
scaled by the degree-`k` coefficient times `k!`. -/
theorem fischerRe_sum_zonalHarmonic_self (hn : 2 ≤ n) (k : ℕ) (hC : ∀ x ∈ C, ‖x‖ = 1) :
    fischerRe (∑ x ∈ C, zonalHarmonic n k x) (∑ x ∈ C, zonalHarmonic n k x) =
      (zonalPolynomial n k).coeff k * k.factorial *
        ∑ x ∈ C, ∑ y ∈ C, (zonalPolynomial n k).eval ⟪x, y⟫_ℝ := by
  simpa using fischerRe_sum_smul_zonalHarmonic_self hn k (v := id) (s := C) hC (fun _ ↦ 1)

/-- **Positive definiteness of the zonal polynomials.** For a family `v` of unit vectors, the matrix
`(i, j) ↦ ω_{n,k}(⟪v i, v j⟫)` of values of the normalized zonal polynomial is positive
semidefinite, over any index type. In dimension one the polynomial is constant `1`. -/
theorem posSemidef_zonalPolynomial_inner {ι : Type*} (k : ℕ) {v : ι → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i, ‖v i‖ = 1) :
    Matrix.PosSemidef fun i j ↦ (zonalPolynomial n k).eval ⟪v i, v j⟫_ℝ := by
  rcases lt_or_ge n 2 with hn | hn
  · refine (congrArg Matrix.PosSemidef ?_).mp (posSemidef_const_one (α := ι) (R := ℝ))
    ext i j
    interval_cases n
    · have := hv i
      simp [Subsingleton.elim (v i) 0] at this
    · simp
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ by rw [real_inner_comm, star_trivial], fun c ↦ ?_⟩
  simp only [star_trivial, Finsupp.sum]
  apply nonneg_of_mul_nonneg_right _ (mul_pos (coeff_zonalPolynomial_pos hn k)
    (Nat.cast_pos.mpr k.factorial_pos))
  rw [← fischerRe_sum_smul_zonalHarmonic_self hn k (v := v) (fun i _ ↦ hv i) ⇑c]
  exact fischerRe_self_nonneg _

/-- The sum of a normalized zonal polynomial over ordered pairs of unit vectors
is nonnegative, in every degree. In dimension one the polynomial is constant `1`. -/
theorem sum_sum_zonalPolynomial_nonneg (k : ℕ)
    {C : Finset (EuclideanSpace ℝ (Fin n))} (hC : ∀ x ∈ C, ‖x‖ = 1) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, (zonalPolynomial n k).eval ⟪x, y⟫_ℝ := by
  have hpos := posSemidef_zonalPolynomial_inner k
    (v := fun x : C ↦ (x : EuclideanSpace ℝ (Fin n))) fun x ↦ hC x x.property
  simp_rw [← sum_coe_sort C]
  exact hpos.sum_entries_nonneg

/-- In dimension at least two, the double zonal sum vanishes exactly when the
corresponding sum of zonal harmonics is the zero polynomial. -/
theorem sum_sum_zonalPolynomial_eq_zero_iff (hn : 2 ≤ n) (k : ℕ) (hC : ∀ x ∈ C, ‖x‖ = 1) :
    (∑ x ∈ C, ∑ y ∈ C, (zonalPolynomial n k).eval ⟪x, y⟫_ℝ) = 0 ↔
      ∑ x ∈ C, zonalHarmonic n k x = 0 := by
  rw [← fischerRe_self_eq_zero, fischerRe_sum_zonalHarmonic_self hn k hC,
    mul_eq_zero_iff_left (mul_pos (coeff_zonalPolynomial_pos hn k)
      (Nat.cast_pos.mpr k.factorial_pos)).ne']

/-- A zero double zonal sum over unit vectors forces the zonal sum at every unit
axis to vanish. -/
theorem sum_zonalPolynomial_eq_zero_of_sum_sum_eq_zero (hC : ∀ x ∈ C, ‖x‖ = 1)
    (h : ∑ x ∈ C, ∑ y ∈ C, (zonalPolynomial n k).eval ⟪x, y⟫_ℝ = 0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ = 1) :
    ∑ y ∈ C, (zonalPolynomial n k).eval ⟪z, y⟫_ℝ = 0 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [Subsingleton.elim z 0] at hz
    · simp at h
      simp [h]
  have hsum := (sum_sum_zonalPolynomial_eq_zero_iff hn k hC).mp h
  simp_rw [← real_inner_comm z, ← eval_zonalHarmonic hn k _ hz]
  rw [← map_sum, hsum, map_zero]

/-- The sum over ordered pairs splits into the contribution of degree zero and
the weighted double zonal sums of positive degree. -/
theorem sum_sum_eval_eq_of_zonalPolynomial {d : ℕ} {c : ℕ → ℝ} {h : Polynomial ℝ}
    {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hh : h = ∑ k ∈ range (d + 1), Polynomial.C (c k) * zonalPolynomial n k) :
    ∑ x ∈ S, ∑ y ∈ S, h.eval ⟪x, y⟫_ℝ =
      (∑ k ∈ range d, c (k + 1) *
        ∑ x ∈ S, ∑ y ∈ S, (zonalPolynomial n (k + 1)).eval ⟪x, y⟫_ℝ) +
      c 0 * (S.card : ℝ) ^ 2 := by
  have he (t : ℝ) : h.eval t =
      ∑ k ∈ range (d + 1), c k * (zonalPolynomial n k).eval t := by
    simp [hh, Polynomial.eval_finsetSum]
  simp_rw [he]
  rw [sum_comm_cycle]
  simp only [← mul_sum]
  rw [sum_range_succ']
  simp [sq]

/-- For unit vectors and coefficients nonnegative in degrees `1` through `d`, each
weighted double zonal sum in these degrees is nonnegative. -/
theorem mul_sum_sum_zonalPolynomial_nonneg {d : ℕ} {c : ℕ → ℝ}
    {S : Finset (EuclideanSpace ℝ (Fin n))} (hS : ∀ x ∈ S, ‖x‖ = 1)
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k) (k : ℕ) (hk : k ∈ range d) :
    0 ≤ c (k + 1) * ∑ x ∈ S, ∑ y ∈ S, (zonalPolynomial n (k + 1)).eval ⟪x, y⟫_ℝ :=
  mul_nonneg (hc _ (Nat.succ_pos k) (Nat.add_one_le_iff.mpr (mem_range.mp hk)))
    (sum_sum_zonalPolynomial_nonneg _ hS)

/-- If the positive-degree zonal coefficients are nonnegative, the degree-zero term
bounds the sum of polynomial values over ordered pairs of unit vectors from below. -/
theorem le_sum_sum_eval_of_zonalPolynomial {d : ℕ} {c : ℕ → ℝ} {h : Polynomial ℝ}
    {S : Finset (EuclideanSpace ℝ (Fin n))} (hS : ∀ x ∈ S, ‖x‖ = 1)
    (hh : h = ∑ k ∈ range (d + 1), Polynomial.C (c k) * zonalPolynomial n k)
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k) :
    c 0 * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ y ∈ S, h.eval ⟪x, y⟫_ℝ := by
  rw [sum_sum_eval_eq_of_zonalPolynomial hh]
  exact le_add_of_nonneg_left (sum_nonneg (mul_sum_sum_zonalPolynomial_nonneg hS hc))

end TauCeti
