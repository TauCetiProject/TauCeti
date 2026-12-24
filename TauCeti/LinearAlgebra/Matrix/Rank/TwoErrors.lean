/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Gershgorin
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility

/-!
# Ranks under a small and a divisible error

Let `p` be an integer. A square matrix of size `s` that is the sum `Z + G` of a matrix `Z` with
entries in `p ^ (-b) ℤ` and a matrix `G` with entries in `p ^ q ℤ` has its determinant in
`p ^ (q (s - R) - b R) ℤ`, for every `R` at least the rank of `Z`.
Indeed `p ^ b (Z + G)` is an integer matrix of the same kind with `b = 0`, and expanding its
determinant by columns, a column selection with more than `R` columns from `p ^ b Z` vanishes
(`Matrix.det_add_mem_pow_of_rank_map_le`).

Over `ℝ` this gives a lower bound for the rank of a matrix `Z` that writes the identity of size
`N` as `1 = Z + G + E`, with `G` as above and a small real error `E`. If
`ε₁ = ∑ i j, |E i j| < 1`, then `1 - E` is strictly diagonally dominant, so its determinant is a
nonzero element of `p ^ k ℤ` for `k = q (N - rank Z) - b rank Z`, at least `p ^ k` in absolute
value. By the `ℓ¹` form of Hadamard's inequality it is at most
`∏ i, (1 + ∑ j, |E i j|) ≤ exp ε₁`. Comparing the two bounds,
`rank Z ≥ (q N - ε₁ log_p e) / (q + b)`, where `e` is Euler's number.

Theorem 2.1 of OpenAI's *Arithmetic tensor geometry* states a bound of this kind for `p = 2`,
for flattenings of tensors.

## Main results

* `Matrix.exists_det_add_eq_pow_mul_of_rank_le`: the integral form, `b = 0`: if `Z` has integer
  entries and rank at most `R` and `G` has entries in `d ℤ`, then `det (Z + G) ∈ d ^ (s - R) ℤ`.
* `Matrix.exists_det_add_eq_zpow_mul_of_rank_le`: if `Z` has entries in `p ^ (-b) ℤ` and rank at
  most `R` and `G` has entries in `p ^ q ℤ`, then `det (Z + G) ∈ p ^ (q (s - R) - b R) ℤ`.
* `Matrix.le_rank_of_add_add_eq_one`: if `Z + G + E = 1` over `ℝ`, with `Z` and `G` as above for an
  integer `p > 1`, and `ε₁ = ∑ i j, |E i j| < 1`, then `(q N - ε₁ log_p e) / (q + b) ≤ rank Z`.

## References

* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Theorem 2.1 (p. 6); not peer
  reviewed.
-/

public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Divisible minors, integral form.** Let `Z` and `G` be square matrices of size `s` over a
domain `K` with entries in the image of `ℤ`, every entry of `G` an integer multiple of the integer
`d`. If `Z` has rank at most `R`, then `det (Z + G)` lies in `d ^ (s - R) ℤ`. -/
theorem exists_det_add_eq_pow_mul_of_rank_le {K : Type*} [CommRing K] [IsDomain K] {d : ℤ}
    {R : ℕ} {Z G : Matrix n n K} (hZ : Z.rank ≤ R) (hZi : ∀ i j, ∃ k : ℤ, Z i j = k)
    (hG : ∀ i j, ∃ k : ℤ, G i j = d * k) :
    ∃ m : ℤ, (Z + G).det = (d : K) ^ (Fintype.card n - R) * m := by
  choose kZ hkZ using hZi
  choose kG hkG using hG
  -- Work in the image `S` of `ℤ` in `K`, through `φ : ℤ →+* S`.
  let S := (Int.castRingHom K).range
  let φ : ℤ →+* S := (Int.castRingHom K).rangeRestrict
  have hφ (k : ℤ) : (φ k : K) = k := by simp [φ]
  have hZS : (of fun i j ↦ φ (kZ i j)).map S.subtype = Z := by
    ext i j
    simp [hkZ]
  have hGS : (of fun i j ↦ φ (d * kG i j)).map S.subtype = G := by
    ext i j
    simp [hkG]
  obtain ⟨x, hx⟩ := pow_dvd_det_add_of_rank_map_le (f := S.subtype) Subtype.val_injective
    (hZS ▸ hZ) (d := φ d) (G := of fun i j ↦ φ (d * kG i j)) fun i j ↦ by simp
  obtain ⟨m, rfl⟩ := RingHom.rangeRestrict_surjective _ x
  refine ⟨m, ?_⟩
  have hdet := congrArg S.subtype hx
  rwa [RingHom.map_det, map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hZS, hGS,
    map_mul, map_pow, Subring.subtype_apply, Subring.subtype_apply, hφ, hφ] at hdet

/-- **Divisible minors.** Let `p` be an integer, nonzero in the field `K`, and `Z` and `G` square
matrices over `K` of size `s`. If the entries of `Z` lie in `p ^ (-b) ℤ`, the rank of `Z` is at
most `R` and the entries of `G` lie in `p ^ q ℤ`, then `det (Z + G)` lies in
`p ^ (q (s - R) - b R) ℤ`. -/
theorem exists_det_add_eq_zpow_mul_of_rank_le {K : Type*} [Field K] {p : ℤ} (hp : (p : K) ≠ 0)
    {b q R : ℕ} {Z G : Matrix n n K} (hZ : Z.rank ≤ R)
    (hZp : ∀ i j, ∃ k : ℤ, Z i j = k / (p : K) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (p : K) ^ q * k) :
    ∃ m : ℤ, (Z + G).det = (p : K) ^ ((q : ℤ) * (Fintype.card n - R) - b * R) * m := by
  have hpb : (p : K) ^ b ≠ 0 := pow_ne_zero _ hp
  -- Scaling by `p ^ b` makes `Z` integral and `G` divisible by `p ^ (b + q)`.
  have hrank : ((p : K) ^ b • Z).rank ≤ R := by
    have : (p : K) ^ b • Z = Z * ((p : K) ^ b • (1 : Matrix n n K)) := by
      rw [Matrix.mul_smul, mul_one]
    exact this ▸ (rank_mul_le_left _ _).trans hZ
  obtain ⟨m, hm⟩ := exists_det_add_eq_pow_mul_of_rank_le (d := p ^ (b + q))
    (G := (p : K) ^ b • G) hrank
    (fun i j ↦ by
      obtain ⟨k, hk⟩ := hZp i j
      exact ⟨k, by simp [hk, mul_div_cancel₀ _ hpb]⟩)
    (fun i j ↦ by
      obtain ⟨k, hk⟩ := hG i j
      exact ⟨k, by simp [hk]; ring⟩)
  rw [← smul_add, det_smul] at hm
  -- Now `p ^ (b s) det (Z + G) = p ^ ((b + q) (s - R)) m`; compare the exponents.
  refine ⟨p ^ ((b + q) * (R - Fintype.card n)) * m, ?_⟩
  rw [← mul_right_inj' (pow_ne_zero (Fintype.card n) hpb), hm]
  push_cast
  rcases le_total R (Fintype.card n) with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have he : (q : ℤ) * (Fintype.card n - R) - b * R = ((q * d : ℕ) : ℤ) - ((b * R : ℕ) : ℤ) := by
      rw [hd]
      push_cast
      ring
    rw [he, zpow_sub₀ hp, zpow_natCast, zpow_natCast, hd, Nat.add_sub_cancel_left,
      Nat.sub_eq_zero_of_le (Nat.le_add_right R d)]
    field_simp
    ring
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have he : (q : ℤ) * (Fintype.card n - R) - b * R =
        -(((b + q) * d + b * Fintype.card n : ℕ) : ℤ) := by
      rw [hd]
      push_cast
      ring
    rw [he, zpow_neg, zpow_natCast, hd, Nat.add_sub_cancel_left,
      Nat.sub_eq_zero_of_le (Nat.le_add_right _ d)]
    field_simp
    ring

/-- **The rank under a small and a divisible error.** Let `p > 1`, `b` and `q` be natural numbers
and write the identity matrix of size `N` as `Z + G + E` over `ℝ`, with the entries of `Z` in
`p ^ (-b) ℤ`, the entries of `G` in `p ^ q ℤ`, and `ε₁ = ∑ i j, |E i j| < 1`. Then
`rank Z ≥ (q N - ε₁ log_p e) / (q + b)`. -/
theorem le_rank_of_add_add_eq_one {p b q : ℕ} (hp : 1 < p) {Z G E : Matrix n n ℝ}
    (hsum : Z + G + E = 1) (hZ : ∀ i j, ∃ k : ℤ, Z i j = k / (p : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (p : ℝ) ^ q * k) (hE : ∑ i, ∑ j, |E i j| < 1) :
    ((q : ℝ) * Fintype.card n - (∑ i, ∑ j, |E i j|) * Real.logb p (Real.exp 1)) / (q + b) ≤
      Z.rank := by
  set ε₁ := ∑ i, ∑ j, |E i j|
  have hZG : Z + G = 1 + -E := by rw [← sub_eq_add_neg, ← hsum, add_sub_cancel_right]
  obtain ⟨m, hm⟩ := exists_det_add_eq_zpow_mul_of_rank_le (K := ℝ) (p := p) (R := Z.rank)
    (by simp; omega) le_rfl (fun i j ↦ by simpa using hZ i j) (fun i j ↦ by simpa using hG i j)
  simp only [Int.cast_natCast, hZG] at hm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  set k : ℤ := (q : ℤ) * (Fintype.card n - Z.rank) - b * Z.rank
  -- The determinant of `1 - E` is nonzero, since the rows of `E` are small, so it is a nonzero
  -- integer multiple of `p ^ k` ...
  have hlower : (p : ℝ) ^ k ≤ |(1 + -E).det| := by
    have hm0 : m ≠ 0 := by
      rintro rfl
      refine det_one_add_ne_zero_of_forall_sum_norm_lt_one (E := -E) (fun i ↦ ?_)
        (by simpa using hm)
      simpa using (single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ abs_nonneg (E i j))
        (mem_univ i)).trans_lt hE
    rw [hm, abs_mul, abs_of_pos (zpow_pos hp0 k)]
    exact le_mul_of_one_le_right (zpow_pos hp0 k).le (by exact_mod_cast Int.one_le_abs hm0)
  -- ... and at most `exp ε₁` by Hadamard's bound.
  have hupper : |(1 + -E).det| ≤ Real.exp ε₁ := by
    simpa using (abs_det_one_add_le_prod_one_add_sum_abs (-E)).trans
      (Real.prod_one_add_le_exp_sum _ fun i ↦ sum_nonneg fun j _ ↦ abs_nonneg _)
  have hlog : (k : ℝ) * Real.log p ≤ ε₁ := by
    rw [← Real.log_zpow, ← Real.log_exp ε₁]
    exact Real.log_le_log (zpow_pos hp0 k) (hlower.trans hupper)
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hlogb : Real.logb p (Real.exp 1) = (Real.log p)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  have hk : (k : ℝ) = q * (Fintype.card n - Z.rank) - b * Z.rank := by
    simp [k]
  rcases Nat.eq_zero_or_pos (q + b) with hqb | hqb
  · have : (q : ℝ) + b = 0 := by exact_mod_cast hqb
    rw [this, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hqb), hlogb]
    rw [← le_div_iff₀ hlogp, hk, div_eq_mul_inv] at hlog
    linarith

end Matrix
