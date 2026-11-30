/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.TransvectionFactorization.Basic
import TauCeti.Analysis.Matrix.DotProduct

/-!
# Upper-half-plane specialization of transvection factorization

Specializes
`TauCeti.exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le`
along the upper-half-plane transvection parameter `t = a * ((z : ℂ) - Complex.I)` for a purely
imaginary `a : ℂ` with `η = a.im * ∑ i, ‖v i‖ ^ 2 ∈ [0, 2⁻¹]`, yielding the diagonal character
upper bound `‖∏ k, b k k ^ u k‖ ≤ Real.exp (2 * B * η) / √(1 + z.im * η)`.

## Main results

* Upper-half-plane specialization (in `TauCeti`) along `t = a * ((z : ℂ) - Complex.I)`:
`exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le_upperHalfPlane`.

## Provenance

Adapted from `New.Rows.exists_unitary_mul_triangular_upperHalfPlane` in
`grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), allowing `η = 0` and deriving `2⁻¹ ≤ B`
when `η > 0`.
-/

public section

namespace TauCeti

open Finset Matrix Real UpperHalfPlane

/-- An isotropic vector `v` for a `±1` diagonal Hermitian form with `0 < ∑ i, ‖v i‖ ^ 2` forces
both signs `+1` and `-1` to occur among `s`. -/
private theorem exists_sign_eq_one_and_neg_one_of_isotropic {n : Type*} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {v : n → ℂ} (hv : star v ⬝ᵥ diagonal (fun i ↦ (s i : ℂ)) *ᵥ v = 0)
    (hsum_pos : 0 < ∑ i : n, ‖v i‖ ^ 2) :
    (∃ i : n, s i = 1) ∧ (∃ j : n, s j = -1) := by
  have hsum_sign : ∑ k : n, (s k : ℝ) * ‖v k‖ ^ 2 = 0 :=
    Matrix.sum_mul_norm_sq_eq_zero_of_isotropic (by simpa using hv)
  refine ⟨?_, ?_⟩
  · by_contra hno
    have hall : ∀ k : n, s k = -1 := fun k ↦ Int.units_ne_iff_eq_neg.mp fun hk ↦ hno ⟨k, hk⟩
    have hneg : ∑ k : n, (s k : ℝ) * ‖v k‖ ^ 2 = -(∑ k : n, ‖v k‖ ^ 2) := by
      simp [hall, Finset.sum_neg_distrib]
    linarith
  · by_contra hno
    have hall : ∀ k : n, s k = 1 := fun k ↦ by
      by_contra hk; exact hno ⟨k, Int.units_ne_iff_eq_neg.mp hk⟩
    have hpos : ∑ k : n, (s k : ℝ) * ‖v k‖ ^ 2 = ∑ k : n, ‖v k‖ ^ 2 := by simp [hall]
    linarith

/-- **Upper-half-plane specialization of
`exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le`.** Under the
same ordering, gap-`1` weight, and isotropy hypotheses as the preceding theorem, for purely
imaginary `a : ℂ` with `η = a.im * ∑ i, ‖v i‖ ^ 2 ∈ [0, 2⁻¹]` and `z : ℍ`, the transvection
`J.unitaryTransvection (starRingEnd ℂ) v (-(a * ((z : ℂ) - Complex.I)))` factors as `h * b` with
`h ∈ Matrix.unitaryGroupOf J`, `b` invertible and block upper triangular for `o`, and
`‖∏ k, b k k ^ u k‖ ≤ Real.exp (2 * B * η) / √(1 + z.im * η)`. -/
theorem
  exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le_upperHalfPlane
    {n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder α]
    {s : n → ℤˣ} {o : n → α} {u : n → ℤ} {B η : ℝ} {v : n → ℂ} {a : ℂ}
    (ho_inj : Function.Injective o) (ho_pos : ∀ i j, s i = 1 → s j = -1 → o i < o j)
    (hu : ∀ i j, s i = 1 → s j = -1 → u i + 1 ≤ u j)
    (hB : ∀ i : n, |(u i : ℝ)| ≤ B)
    (hv : star v ⬝ᵥ diagonal (fun i ↦ (s i : ℂ)) *ᵥ v = 0)
    (ha : a.re = 0) (hη_eq : η = a.im * ∑ i : n, ‖v i‖ ^ 2) (hη : 0 ≤ η) (hη' : η ≤ 2⁻¹)
    (z : ℍ) :
    ∃ (h : Matrix.unitaryGroupOf (diagonal (fun i ↦ (s i : ℂ)))) (b : Matrix n n ℂ),
      b.BlockTriangular o ∧ b.det ≠ 0 ∧
      (diagonal (fun i ↦ (s i : ℂ))).unitaryTransvection (starRingEnd ℂ) v
          (-(a * ((z : ℂ) - Complex.I))) =
        ((h : GL n ℂ) : Matrix n n ℂ) * b ∧
      ‖∏ k : n, b k k ^ u k‖ ≤ Real.exp (2 * B * η) / √(1 + z.im * η) := by
  rcases hη.eq_or_lt with rfl | hη_pos
  · refine ⟨1, 1, blockTriangular_one, by simp, ?_, by simp⟩
    have hmul0 : a.im = 0 ∨ ∑ i : n, ‖v i‖ ^ 2 = 0 := mul_eq_zero.mp hη_eq.symm
    rcases hmul0 with haim | hv0
    · have ha0 : a = 0 := Complex.ext ha haim
      simp [ha0]
    · have hv_zero : v = 0 := funext fun i ↦
        norm_eq_zero.mp ((Finset.sum_sq_eq_zero_iff _ (fun k ↦ ‖v k‖)).mp hv0 i (Finset.mem_univ i))
      simp [hv_zero]
  · have hsum_pos : 0 < ∑ i : n, ‖v i‖ ^ 2 :=
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦
        hη_pos.ne' (by rw [hη_eq, h0, mul_zero])
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_sign_eq_one_and_neg_one_of_isotropic hv hsum_pos
    have hB₂ : 2⁻¹ ≤ B := by
      have hgap : (u i : ℝ) + 1 ≤ u j := by exact_mod_cast hu i j hi hj
      linarith [(abs_le.mp (hB i)).1, (abs_le.mp (hB j)).2]
    have hre : 1 + z.im * η - η = 1 - (a * ((z : ℂ) - Complex.I)).re * ∑ i : n, ‖v i‖ ^ 2 := by
      simp only [hη_eq, Complex.mul_re, Complex.sub_re, Complex.sub_im, ha, Complex.I_re,
        Complex.I_im, UpperHalfPlane.coe_im, zero_mul, zero_sub]
      ring
    exact exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le
      ho_inj ho_pos hu hB hB₂ hv hre (by linarith [mul_pos z.im_pos hη_pos]) hη_pos.le hη'

end TauCeti
