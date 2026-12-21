/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
import TauCeti.Analysis.Fourier.BooleanCube.PowerEnergy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fourth moments and sharpness of Rademacher comparison

The fourth power of the fourth moment of a real scalar Rademacher sum with coefficients
`aᵢ` is `3 (∑ aᵢ²)² - 2 ∑ aᵢ⁴`, that is, three times the fourth power of its second
moment minus twice the sum of the fourth powers of its coefficients.
For `n > 0` equal scalar coefficients normalized by the square root of their number,
this gives fourth power of the fourth moment `3 - 2 / n` and second moment one.

Consequently every uniform fourth-to-second Rademacher moment multiplier, even on
one fixed real seminormed space with nontrivial topology, has fourth power at least
three. The matching upper bound holds in every real seminormed space, so the fourth power
of the optimal universal fourth-to-second multiplier is exactly three.

For the upper bound, the norm of the degree-one Walsh sum is even. Summing its
coordinate flips and applying the triangle inequality bounds its cube Laplacian by itself.
The square-energy estimate `TauCeti.expect_pow_four_le_three_mul_sq_expect_sq` then
supplies the sharp comparison. No completeness or separation assumption is required.

The scalar calculation reuses the noncommutative pairing expansion
`TauCeti.sum_sum_units_smul_mul_self_mul_mul_self`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace TauCeti

/-- The exact fourth power of the fourth moment of a finite real scalar Rademacher sum. -/
theorem rademacherMoment_four_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    rademacherMoment 4 a ^ 4 = 3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  have h := sum_sum_units_smul_mul_self_mul_mul_self a
  have hmid : ∑ i, a i * (∑ j, a j * a j) * a i = (∑ i, a i * a i) * ∑ j, a j * a j := by
    rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
  have hcross : ∑ i, ∑ j, a i * a j * (a i * a j) = (∑ i, a i * a i) * ∑ j, a j * a j := by
    rw [sum_mul_sum]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hpow (z : ℝ) : z * z * (z * z) = ‖z‖ ^ 4 := by
    rw [Real.norm_eq_abs, (by decide : Even 4).pow_abs]; ring
  rw [hmid, hcross] at h
  simp_rw [hpow] at h
  have hm := rademacherMoment_rpow 4 a
  norm_num only [Real.rpow_ofNat] at hm
  rw [hm, expect_eq_sum_div_card, h]
  simp [nsmul_eq_mul, ← sq, (by decide : Even 4).pow_abs]
  ring

/-- The fourth power of the fourth moment for equal vector coefficients depends only on
their number and the norm of the common vector. -/
theorem rademacherMoment_four_const_pow {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    rademacherMoment 4 (fun _ : ι ↦ x) ^ 4 =
      (3 * (Fintype.card ι : ℝ) ^ 2 - 2 * Fintype.card ι) * ‖x‖ ^ 4 := by
  have h := rademacherMoment_smul_const (p := 4) (by norm_num) (fun _ : ι ↦ (1 : ℝ)) x
  simp only [one_smul] at h
  rw [h, mul_pow, rademacherMoment_four_pow]
  simp

/-- The fourth power of the fourth moment of `n` equal coefficients divided by `√n` is `3 - 2/n`,
multiplied by the fourth power of the vector's norm. -/
theorem rademacherMoment_four_inv_sqrt_smul_const_pow {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) {n : ℕ} (hn : 0 < n) :
    rademacherMoment 4 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹ • x) ^ 4 =
      (3 - 2 / n) * ‖x‖ ^ 4 := by
  rw [rademacherMoment_four_const_pow, Fintype.card_fin, norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow]
  have hs : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
    calc
      _ = (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hs]
  rw [hs4]
  field_simp [hn']

/-- The second moment of `n` equal coefficients divided by `√n` is the norm of the
common vector. -/
theorem rademacherMoment_two_inv_sqrt_smul_const {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) {n : ℕ} (hn : 0 < n) :
    rademacherMoment 2 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹ • x) = ‖x‖ := by
  rw [rademacherMoment_two, rademacherSecondMoment_const, Fintype.card_fin, norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_inv_cancel_left₀ (by positivity)]

/-- The fourth powers of the fourth moments of normalized equal-coefficient sign sums
converge to three times the fourth power of the vector's norm. -/
theorem tendsto_rademacherMoment_four_inv_sqrt_smul_const_pow {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    Tendsto (fun n : ℕ ↦
      rademacherMoment 4 (fun _ : Fin (n + 1) ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ • x) ^ 4)
      atTop (𝓝 (3 * ‖x‖ ^ 4)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have h : Tendsto (fun n : ℕ ↦ (3 - 2 * ((n : ℝ) + 1)⁻¹) * ‖x‖ ^ 4)
      atTop (𝓝 ((3 - 2 * 0) * ‖x‖ ^ 4)) :=
    (tendsto_const_nhds.sub (hinv.const_mul 2)).mul_const _
  simp_rw [rademacherMoment_four_inv_sqrt_smul_const_pow x (Nat.succ_pos _)]
  simpa only [Nat.cast_succ, div_eq_mul_inv, mul_zero, sub_zero] using h

/-- Every fourth-to-second Rademacher comparison valid for all finite families in a fixed
real seminormed space with nontrivial topology has multiplier with fourth power at least three. -/
theorem three_le_pow_four_of_rademacherMoment_four_le_mul {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NontrivialTopology E] {C : ℝ}
    (hC : ∀ (n : ℕ) (x : Fin n → E),
      rademacherMoment 4 x ≤ C * rademacherMoment 2 x) :
    3 ≤ C ^ 4 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1)
  have hbound (n : ℕ) := hC (n + 1)
    (fun _ : Fin (n + 1) ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ • x)
  simp only [rademacherMoment_two_inv_sqrt_smul_const x (Nat.succ_pos _), hx, mul_one] at hbound
  have hlim := tendsto_rademacherMoment_four_inv_sqrt_smul_const_pow x
  rw [hx] at hlim
  norm_num only [one_pow, mul_one] at hlim
  exact le_of_tendsto hlim (.of_forall fun n ↦
    pow_le_pow_left₀ (rademacherMoment_nonneg _ _) (hbound n) 4)

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private theorem expect_norm_sum_walsh_pow_four_le (v : ι → E) :
    (𝔼 x, ‖∑ i, walsh {i} x • v i‖ ^ 4) ≤
      3 * (𝔼 x, ‖∑ i, walsh {i} x • v i‖ ^ 2) ^ 2 := by
  let S : (ι → ZMod 2) → E := fun x ↦ ∑ i, walsh {i} x • v i
  have hflip (x : ι → ZMod 2) (i : ι) :
      S (x + Pi.single i 1) = S x - (2 : ℝ) • (walsh {i} x • v i) := by
    calc
      _ = ∑ j, (walsh {j} x • v j -
          if j = i then (2 : ℝ) • (walsh {j} x • v j) else 0) := by
        apply sum_congr rfl
        intro j _
        simp only [walsh_add, walsh_single_one, mem_singleton]
        by_cases h : j = i
        · subst j; simp [two_smul]
        · simp [h, Ne.symm h]
      _ = _ := by rw [sum_sub_distrib]; simp [S]
  have hunit (i : ι) : walsh {i} (1 : ι → ZMod 2) = -1 := by
    simp [walsh_singleton, ZMod.val_one]
  have heven (x : ι → ZMod 2) : ‖S (x + 1)‖ ^ 2 = ‖S x‖ ^ 2 := by
    simp only [S, walsh_add, hunit, mul_neg, mul_one, neg_smul, sum_neg_distrib, norm_neg]
  apply expect_pow_four_le_three_mul_sq_expect_sq (fun x ↦ norm_nonneg (S x))
  · intro i
    have h := walshCoeff_add_right (fun x ↦ ‖S x‖ ^ 2) 1 {i}
    simp only [heven, hunit, neg_smul, one_smul] at h
    linarith
  · intro x
    have hsum : ∑ i, S (x + Pi.single i 1) = ((Fintype.card ι : ℝ) - 2) • S x := by
      simp_rw [hflip]
      rw [sum_sub_distrib, sum_const, ← smul_sum]
      simp [S, sub_smul, Nat.cast_smul_eq_nsmul]
    have hn := norm_sum_le univ (fun i ↦ S (x + Pi.single i 1))
    rw [hsum, norm_smul, Real.norm_eq_abs] at hn
    have habs : ((Fintype.card ι : ℝ) - 2) * ‖S x‖ ≤
        |(Fintype.card ι : ℝ) - 2| * ‖S x‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    rw [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp only [card_univ]
    nlinarith [habs.trans hn]

/-- **Sharp fourth-to-second sign comparison**, in fourth powers. This holds for finite
families in arbitrary real seminormed spaces, including empty families and zero seminorms. -/
theorem rademacherMoment_four_pow_le_three_mul_two_pow (v : ι → E) :
    rademacherMoment 4 v ^ 4 ≤ 3 * rademacherMoment 2 v ^ 4 := by
  have h := expect_norm_sum_walsh_pow_four_le v
  have hfour := cubeNorm_rpow 4 (fun x ↦ ‖∑ i, walsh {i} x • v i‖)
  norm_num only [Real.rpow_ofNat, abs_of_nonneg (norm_nonneg _)] at hfour
  rw [← hfour, ← cubeNorm_two_sq,
    cubeNorm_norm_sum_walsh_singleton_smul_eq_rademacherMoment,
    cubeNorm_norm_sum_walsh_singleton_smul_eq_rademacherMoment] at h
  simpa only [← pow_mul] using h

/-- **Sharp fourth-to-second sign comparison.** The factor is the fourth root of three. -/
theorem rademacherMoment_four_le_three_rpow_mul (v : ι → E) :
    rademacherMoment 4 v ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * rademacherMoment 2 v := by
  have hroot : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 := by
    simpa using Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 3) (by decide : 4 ≠ 0)
  apply (pow_le_pow_iff_left₀ (rademacherMoment_nonneg _ _)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (rademacherMoment_nonneg _ _))
    (by decide : 4 ≠ 0)).mp
  simpa only [mul_pow, hroot] using rademacherMoment_four_pow_le_three_mul_two_pow v

/-- The fourth power of the least universal fourth-to-second Rademacher multiplier is three.
Normalized equal scalar coefficients approach this value. -/
@[simp] theorem bestSignConstant_four_two_pow :
    (bestSignConstant 4 2 : ℝ) ^ 4 = 3 := by
  apply le_antisymm
  · have h : bestSignConstant 4 2 ≤ ⟨(3 : ℝ) ^ (1 / 4 : ℝ), by positivity⟩ :=
      (bestSignConstant_le_iff (by norm_num) (by norm_num)).2
        (fun _ _ _ _ _ v ↦ rademacherMoment_four_le_three_rpow_mul v)
    have hroot : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 := by
      simpa using Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 3)
        (by decide : 4 ≠ 0)
    have h' : (bestSignConstant 4 2 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) :=
      (NNReal.coe_le_coe.2 h).trans_eq (NNReal.coe_mk _ _)
    exact (pow_le_pow_left₀ (NNReal.coe_nonneg _) h' 4).trans_eq hroot
  · exact three_le_pow_four_of_rademacherMoment_four_le_mul (E := ℝ)
      (fun _ v ↦ rademacherMoment_le_bestSignConstant_mul (by norm_num) (by norm_num) v)

end TauCeti
