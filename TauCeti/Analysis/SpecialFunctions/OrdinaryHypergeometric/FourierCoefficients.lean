/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.Fourier.BinomialPower
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# A Fourier coefficient formula for the Gauss hypergeometric function

`AddCircle.fourierCoeff_one_add_mul_cpow_mul_fourier_neg_cpow_eq_ordinaryHypergeometric`
uses the binomial Fourier coefficients and Fourier convolution to express the nonnegative
modes of a product with opposite frequencies in terms of `₂F₁`.
-/

public section

open Complex MeasureTheory TauCeti

/-- For `‖z‖, ‖w‖ < 1`, the Fourier coefficient at `k ≥ 0` of
`(1 + z e^{iθ})^a (1 + w e^{-iθ})^b` is
`Ring.multichoose (-a) k * (-z)^k * ₂F₁(-a + k, -b; k + 1; z * w)`.
The powers are principal complex powers. -/
theorem AddCircle.fourierCoeff_one_add_mul_cpow_mul_fourier_neg_cpow_eq_ordinaryHypergeometric
    {T : ℝ} [Fact (0 < T)] (a b : ℂ) (k : ℕ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦
      (1 + z * AddCircle.fourier 1 x) ^ a * (1 + w * AddCircle.fourier 1 (-x)) ^ b) k =
      Ring.multichoose (-a) k * (-z) ^ k * ₂F₁ (-a + k) (-b) (k + 1 : ℂ) (z * w) := by
  let f (r u : ℂ) (x : AddCircle T) := (1 + u * AddCircle.fourier 1 x) ^ r
  let c (r u : ℂ) (n : ℕ) := Ring.multichoose (-r) n * (-u) ^ n
  let d (r u : ℂ) (m : ℤ) := if 0 ≤ m then c r u m.toNat else 0
  let j (n : ℕ) : ℤ := (k : ℤ) + n
  have hj : Function.Injective j := fun _ _ h ↦ Nat.cast_injective (add_left_cancel h)
  have hc (r : ℂ) {u : ℂ} (hu : ‖u‖ < 1) : Continuous (f r u) :=
    AddCircle.continuous_one_add_mul_fourier_cpow_of_norm_lt_one r hu
  have hcoeff (r : ℂ) {u : ℂ} (hu : ‖u‖ < 1) : AddCircle.fourierCoeff (f r u) = d r u :=
    funext (AddCircle.fourierCoeff_one_add_mul_cpow_of_norm_lt_one r hu)
  have hlp {g : AddCircle T → ℂ} (hg : Continuous g) : MemLp g 2 AddCircle.haarAddCircle :=
    hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hprod : HasSum (fun m ↦ d a z m * d b w (m - k))
      (AddCircle.fourierCoeff (fun x ↦ f a z x * f b w (-x)) k) := by
    simpa only [Pi.mul_def, Function.comp_def, fourierCoeff_comp_neg, neg_sub,
      hcoeff a hz, hcoeff b hw] using
      (hlp (hc a hz)).hasSum_fourierCoeff_mul (hlp ((hc b hw).comp continuous_neg)) k
  have hext : Function.extend j (fun n ↦ c a z (k + n) * c b w n) 0 =
      fun m ↦ d a z m * d b w (m - k) := by
    funext m
    by_cases hm : 0 ≤ m - (k : ℤ)
    · obtain ⟨n, hn⟩ : m - (k : ℤ) ∈ Set.range (Nat.cast : ℕ → ℤ) :=
        ⟨(m - (k : ℤ)).toNat, Int.toNat_of_nonneg hm⟩
      have hmn : j n = m := by dsimp [j]; omega
      subst m
      simp only [hj.extend_apply, j, add_sub_cancel_left, d]
      rw [← Nat.cast_add]
      simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    · have hnot : m ∉ Set.range j := by
        rintro ⟨n, rfl⟩
        exact hm (by simp [j])
      simp only [Function.extend_apply' _ _ _ hnot, d, ite_eq_right hm, Pi.zero_apply, mul_zero]
  have hzw : ‖z * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt hz
  refine hprod.unique (hext ▸ (hasSum_extend_zero hj).2
    (((hasSum_ordinaryHypergeometric (-a + k) (-b) (k + 1 : ℂ) hzw).mul_left (c a z k)).congr_fun
      fun n ↦ ?_))
  have hfac : ((k + n).factorial : ℂ) = (k.factorial : ℂ) *
      (ascPochhammer ℂ n).eval (k + 1 : ℂ) := by
    rw [← Nat.cast_one, ← Nat.cast_add, ascPochhammer_nat_eq_natCast_ascFactorial, ← Nat.cast_mul,
      Nat.factorial_mul_ascFactorial]
  simp only [smul_eq_mul, c, Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    ordinaryHypergeometricCoefficient_eq_div, ascPochhammer_add_eval, hfac, mul_inv_rev,
    div_eq_mul_inv, pow_add, ← neg_mul_neg z w, mul_pow]
  ring
