/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Poisson.Remainder

/-!
# Optimized Gaussian tails on Euclidean lattices

The mass of the unit-scale Gaussian outside the open ball of radius `c√n`, relative to its
whole mass on a full lattice, is at most `(c√(2π) exp(1/2 - πc²))^n`. The bound at `c = 3/4`
is the primal tail estimate in the proof of Euclidean transference for successive minima.

Reference: W. Banaszczyk, *New bounds in some transference theorems in the geometry of
numbers*, Math. Ann. 296 (1993), Lemma 1.5(i) and Theorem 2.1.
-/

public section

open FourierTransform Module Real
open scoped FourierTransform SchwartzMap

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Widening the primal Gaussian narrows its Fourier transform. After normalizing their Fourier
transforms to agree at zero, the difference has nonnegative Fourier real part. -/
private theorem fourier_gaussian_difference_re_nonneg [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {a : ℝ} (ha : 0 < (a : ℂ).re) (haπ : a ≤ π) (y : E) :
    let B := (√(π / a)) ^ finrank ℝ E
    let f : 𝓢(E, ℂ) :=
      (B : ℂ) • SchwartzMap.gaussian (b := π) (by simpa using pi_pos) - SchwartzMap.gaussian ha
    0 ≤ (𝓕 (f : E → ℂ) y).re := by
  intro B f
  have ha₀ : 0 < a := by simpa using ha
  have hB : (((π : ℂ) / a) ^ ((finrank ℝ E : ℂ) / 2)) = (B : ℂ) := by
    have he : (π / a) ^ ((finrank ℝ E : ℝ) / 2) = B := by
      simp only [B, sqrt_eq_rpow, div_eq_mul_inv, mul_comm (finrank ℝ E : ℝ), one_mul]
      exact rpow_mul_natCast (x := π / a) (by positivity) _ _
    have hcast := congrArg Complex.ofReal he
    simpa only [Complex.ofReal_cpow (by positivity : 0 ≤ π / a), Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat] using hcast
  rw [← SchwartzMap.fourier_coe]
  simp only [f, fourier_sub, fourier_smul, SchwartzMap.fourier_gaussian_pi,
    sub_apply, smul_apply, smul_eq_mul, SchwartzMap.coe_gaussian_ofReal]
  rw [SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace ha, hB]
  have harg : -(π : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 / a = ((-(π ^ 2 / a * ‖y‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re, ← mul_sub]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr (exp_le_exp.mpr ?_))
  have h : π ≤ π ^ 2 / a :=
    (le_div_iff₀ ha₀).2 (by nlinarith [mul_le_mul_of_nonneg_left haπ pi_nonneg])
  linarith [_root_.mul_le_mul_of_nonneg_right h (sq_nonneg ‖y‖)]

/-- On the tail, the narrower Gaussian is dominated by a constant times the wider one. -/
private theorem exp_neg_mul_sq_le_on_tail {a c r : ℝ} {n : ℕ} (haπ : a ≤ π)
    (hac : a * c ^ 2 ≤ 1 / 2) (hr : 0 ≤ c * √(n : ℝ)) (h : c * √(n : ℝ) ≤ r) :
    exp (-(π * r ^ 2)) ≤ exp ((n : ℝ) * (1 / 2 - π * c ^ 2)) * exp (-(a * r ^ 2)) := by
  rw [← exp_add, exp_le_exp]
  have hs := pow_le_pow_left₀ hr h 2
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)] at hs
  nlinarith [_root_.mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr haπ),
    mul_le_mul_of_nonneg_right hac (Nat.cast_nonneg n)]

/-- The Gaussian mass on the closed tail of radius `c * √n` is at most
`(c * √(2π) * exp (1/2 - π * c²))^n` times the full mass, where `n` is the real dimension.
The bound applies when `c` is at least `1 / √(2π)`. -/
theorem tsum_gaussian_tail_le [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ} (hc : (√(2 * π))⁻¹ ≤ c) :
    (∑' x : {x : L // c * √(finrank ℝ E) ≤ ‖(x : E)‖}, exp (-(π * ‖(x.val : E)‖ ^ 2))) ≤
      (c * √(2 * π) * exp (1 / 2 - π * c ^ 2)) ^ finrank ℝ E *
        ∑' x : L, exp (-(π * ‖(x : E)‖ ^ 2)) := by
  let n := finrank ℝ E
  have hs : 0 < √(2 * π) := sqrt_pos.2 (by positivity)
  have hc₀ : 0 < c := (inv_pos.2 hs).trans_le hc
  set a := (2 * c ^ 2)⁻¹ with ha_def
  have ha : 0 < a := by dsimp [a]; positivity
  have hc' : 1 ≤ c * √(2 * π) := by
    simpa only [inv_mul_cancel₀ hs.ne'] using mul_le_mul_of_nonneg_right hc hs.le
  have hs₂ := sq_sqrt (by positivity : 0 ≤ 2 * π)
  have haπ : a ≤ π := by
    rw [ha_def, inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ zero_le_one hc' 2]
  have hA : √(π / a) = c * √(2 * π) := by
    rw [ha_def, div_inv_eq_mul, show π * (2 * c ^ 2) = c ^ 2 * (2 * π) by ring,
      sqrt_mul (sq_nonneg c), sqrt_sq hc₀.le]
  have hab : a * c ^ 2 = 1 / 2 := by dsimp [a]; field_simp
  let K := exp ((n : ℝ) * (1 / 2 - π * c ^ 2))
  have hk : K = exp (1 / 2 - π * c ^ 2) ^ n := exp_natCast_mul _ _
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hsum : Summable fun x : L ↦ exp (-(a * ‖(x : E)‖ ^ 2)) := by
    simpa only [zero_add, SchwartzMap.norm_gaussian_apply, Complex.ofReal_re, neg_mul] using
      ZLattice.summable_norm_poisson_left L (SchwartzMap.gaussian ha' : 𝓢(E, ℂ)) 0
  let S : Set L := {x : L | c * √(finrank ℝ E) ≤ ‖(x : E)‖}
  have hterm (x : S) : exp (-(π * ‖(x.val : E)‖ ^ 2)) ≤ K * exp (-(a * ‖(x.val : E)‖ ^ 2)) :=
    exp_neg_mul_sq_le_on_tail haπ hab.le (by positivity) x.property
  have hscaled := hsum.mul_left K
  have htail := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm (hscaled.subtype (· ∈ S))
  refine (htail.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ ↦ by positivity)
    hterm hscaled).trans ?_
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hπ : 0 < (π : ℂ).re := by simpa using pi_pos
  let B := (√(π / a)) ^ n
  let f : 𝓢(E, ℂ) := (B : ℂ) • SchwartzMap.gaussian hπ - SchwartzMap.gaussian ha'
  have hp := f.tsum_lattice_re_nonneg_of_fourier_re_nonneg L
    (fun y ↦ fourier_gaussian_difference_re_nonneg ha' haπ (y : E))
  have hπsum := ZLattice.summable_poisson_left L (SchwartzMap.gaussian hπ : 𝓢(E, ℂ)) 0
  have hasum := ZLattice.summable_poisson_left L (SchwartzMap.gaussian ha' : 𝓢(E, ℂ)) 0
  simp only [zero_add] at hπsum hasum
  simp only [f, sub_apply, smul_apply, smul_eq_mul] at hp
  rw [Summable.tsum_sub (hπsum.mul_left _) hasum, tsum_mul_left] at hp
  simp only [SchwartzMap.coe_gaussian_ofReal, ← Complex.ofReal_tsum, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re, B, hA] at hp
  rw [tsum_mul_left]
  calc
    _ ≤ K * ((c * √(2 * π)) ^ n * ∑' x : L, exp (-(π * ‖(x : E)‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left (sub_nonneg.mp hp) (exp_pos _).le
    _ = _ := by rw [hk, mul_pow]; ring

/-- In real dimension at least three, the Gaussian mass at norm at least `3√n/4` is less
than `3/20` of the full mass. -/
theorem tsum_gaussian_tail_three_quarters_lt (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 3 ≤ finrank ℝ E) :
    (∑' x : {x : L // (3 / 4) * √(finrank ℝ E) ≤ ‖(x : E)‖}, exp (-(π * ‖(x.val : E)‖ ^ 2))) <
      3 / 20 * ∑' x : L, exp (-(π * ‖(x : E)‖ ^ 2)) := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hs : 0 < √(2 * π) := by positivity
  have hc : (√(2 * π))⁻¹ ≤ (3 : ℝ) / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hs]
    nlinarith [sq_sqrt (by positivity : 0 ≤ 2 * π), pi_gt_three]
  have hs' : √(2 * π) ≤ 2.507 := by
    rw [sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2.507)]
    nlinarith [pi_lt_d4]
  have he : (3.549 : ℝ) ≤ exp (π * (3 / 4) ^ 2 - 1 / 2) := by
    calc
      _ ≤ exp 1.267 := by
        refine le_trans ?_ (sum_le_exp_of_nonneg (x := 1.267) (by norm_num) 8)
        norm_num [Finset.sum_range_succ, Nat.factorial]
      _ ≤ _ := exp_le_exp.mpr (by nlinarith [pi_gt_d4])
  have hb : (3 / 4) * √(2 * π) * exp (1 / 2 - π * (3 / 4) ^ 2) ≤ (0.53 : ℝ) := by
    rw [← neg_sub, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith
  have hπ : 0 < (π : ℂ).re := by simpa using pi_pos
  have hsum : Summable fun x : L ↦ exp (-(π * ‖(x : E)‖ ^ 2)) := by
    simpa only [zero_add, SchwartzMap.norm_gaussian_apply, Complex.ofReal_re, neg_mul] using
      ZLattice.summable_norm_poisson_left L (SchwartzMap.gaussian hπ : 𝓢(E, ℂ)) 0
  have hmass : 0 < ∑' x : L, exp (-(π * ‖(x : E)‖ ^ 2)) :=
    lt_of_lt_of_le (exp_pos _) (hsum.le_tsum (0 : L) fun _ _ ↦ (exp_pos _).le)
  refine (L.tsum_gaussian_tail_le hc).trans_lt (mul_lt_mul_of_pos_right ?_ hmass)
  calc
    _ ≤ (0.53 : ℝ) ^ finrank ℝ E := pow_le_pow_left₀ (by positivity) hb _
    _ ≤ (0.53 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ < _ := by norm_num

end Submodule
