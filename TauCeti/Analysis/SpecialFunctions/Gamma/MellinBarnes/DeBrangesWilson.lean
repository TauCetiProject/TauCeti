/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Contour.VerticalLineShift
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Affine
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# The de Branges–Wilson integral

For `a₁, a₂, a₃, a₄` with positive real parts,
`(4π)⁻¹ ∫_ℝ ∏ₖ Γ(aₖ + it) Γ(aₖ - it) / (Γ(2it) Γ(-2it)) dt
  = ∏_{j<k} Γ(aⱼ + aₖ) / Γ(a₁ + a₂ + a₃ + a₄)`.

## Main results

* `Complex.integrable_deBrangesWilson`: the integrand is integrable for any `n ≥ 3` parameters with
  positive real part.
* `Complex.integral_deBrangesWilson`: the value of the integral for four parameters.

## Implementation notes

The value is not found by a sum of residues. By the reflection formula the integrand is, at
`s = it`, the function `W(s) = ∏ₖ Γ(aₖ + s) Γ(aₖ - s) · (-2 s sin(2πs) / π)`. A shift of the
contour from `Re s = 0` to `Re s = 1` for `sin(2πs) ∏ₖ Γ(aₖ + s) Γ(aₖ + 1 - s)`, which has no poles
in between, gives a recurrence of the integral under `a₁ ↦ a₁ + 1`. The limit `a₁ + n → ∞` then
shows that the integral is a product of Gamma factors with `a₁` and a function of the other
parameters. By symmetry, the quotient of the two sides does not depend on any of the parameters.
At `a₁ = a₂ = a₃ = a₄ = 1/2` the integrand is elementary, `4 π³ t sinh(πt) / cosh(πt)³`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 3.6.2.
* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov), (5.13.5).
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, files
  `DLMF/Gamma/Integrals/WilsonContour.lean` and `DLMF/Gamma/Integrals/FourierAndTrigamma.lean`:
  the recurrence, and the normalization at equal parameters `1/2`.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### The weight -/

/-- The product of the factors `Γ(aᵢ + s) Γ(bᵢ - s)`. -/
private noncomputable def gammaPairs {ι : Type*} [Fintype ι] (a b : ι → ℂ) (s : ℂ) : ℂ :=
  ∏ i, Gamma (a i + s) * Gamma (b i - s)

/-- The de Branges–Wilson weight `∏ᵢ Γ(aᵢ + s) Γ(aᵢ - s) · Γ(2s)⁻¹ Γ(-2s)⁻¹`, with the reciprocal
Gamma factors written as `-2 s sin(2πs) / π`. -/
private noncomputable def wilsonWeight {ι : Type*} [Fintype ι] (a : ι → ℂ) (s : ℂ) : ℂ :=
  gammaPairs a a s * (-(2 * s * sin (2 * π * s)) / π)

/-- The weight on the imaginary axis is the integrand of the de Branges–Wilson integral. -/
private theorem wilsonWeight_mul_I {ι : Type*} [Fintype ι] (a : ι → ℂ) (t : ℝ) :
    wilsonWeight a (t * I) = (∏ k, Gamma (a k + I * t) * Gamma (a k - I * t)) *
      (Gamma (2 * I * t))⁻¹ * (Gamma (-2 * I * t))⁻¹ := by
  have h := inv_Gamma_mul_inv_Gamma_neg (2 * I * t)
  rw [show -(2 * I * (t : ℂ)) = -2 * I * t by ring] at h
  rw [mul_assoc, h, wilsonWeight, gammaPairs, mul_comm (t : ℂ) I, ← mul_assoc 2 I,
    show 2 * (π : ℂ) * (I * t) = π * (2 * I * t) by ring]

section Bounds

variable {ι : Type*} [Fintype ι] {a b : ι → ℂ} {u v : ℝ}

/-- The Gamma pairs are holomorphic where all arguments have positive real part. -/
private theorem differentiableAt_gammaPairs {s : ℂ} (ha : ∀ i, 0 < (a i).re + s.re)
    (hb : ∀ i, 0 < (b i).re - s.re) : DifferentiableAt ℂ (gammaPairs a b) s := by
  unfold gammaPairs
  refine DifferentiableAt.fun_finsetProd fun i _ ↦ ?_
  have h₁ : DifferentiableAt ℂ Gamma (a i + s) := differentiableAt_Gamma _
    (ne_neg_natCast_of_re_pos (by simpa using ha i))
  have h₂ : DifferentiableAt ℂ Gamma (b i - s) := differentiableAt_Gamma _
    (ne_neg_natCast_of_re_pos (by simpa using hb i))
  exact (h₁.comp s (f := fun t ↦ a i + t) (by fun_prop)).mul
    (h₂.comp s (f := fun t ↦ b i - t) (by fun_prop))

/-- `Γ(c + d s)` with `d = 1` or `d = -1` decays like `e^{-π |Im s| / 2}`, up to a power of
`1 + |Im s|`, on a strip where `Re (c + d s)` has a positive lower bound. -/
private theorem exists_norm_Gamma_add_mul_le_of_re_pos (c : ℂ) {d : ℝ} (hd : |d| = 1) {η : ℝ}
    (hη : 0 < η) : ∃ C > 0, ∃ K : ℕ, ∀ s : ℂ, s.re ∈ Icc u v → η ≤ (c + d * s).re →
      ‖Gamma (c + d * s)‖ ≤ C * (1 + |s.im|) ^ K * Real.exp (-(π / 2) * |s.im|) := by
  obtain ⟨C, hC, K, h⟩ := TauCeti.exists_norm_Gamma_add_mul_le c d (u := u) (v := v) hη
  refine ⟨C, hC, K, fun s hs hre ↦ ?_⟩
  have hsep (n : ℕ) : η ≤ ‖c + d * s + n‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, natCast_re]
    exact hre.trans (le_add_of_nonneg_right n.cast_nonneg)
  simpa [hd] using h s hs.1 hs.2 hsep

/-- On a closed strip where all arguments have positive real part, the `n` Gamma pairs are bounded
by a power of `1 + |Im s|` times `e^{-nπ |Im s|}`. -/
private theorem exists_norm_gammaPairs_le (ha : ∀ i, 0 < (a i).re + u)
    (hb : ∀ i, 0 < (b i).re - v) :
    ∃ C > 0, ∃ K : ℕ, ∀ s : ℂ, s.re ∈ Icc u v →
      ‖gammaPairs a b s‖ ≤
        C * (1 + |s.im|) ^ K * Real.exp (-(Fintype.card ι * π * |s.im|)) := by
  choose A hA k hΓA using fun i ↦ exists_norm_Gamma_add_mul_le_of_re_pos (u := u) (v := v) (a i)
    (d := 1) (by simp) (ha i)
  choose B hB j hΓB using fun i ↦ exists_norm_Gamma_add_mul_le_of_re_pos (u := u) (v := v) (b i)
    (d := -1) (by simp) (hb i)
  refine ⟨∏ i, A i * B i, Finset.prod_pos fun i _ ↦ mul_pos (hA i) (hB i), ∑ i, (k i + j i),
    fun s hs ↦ ?_⟩
  calc ‖gammaPairs a b s‖
      ≤ ∏ i, A i * B i * (1 + |s.im|) ^ (k i + j i) * Real.exp (-(π * |s.im|)) := by
        rw [gammaPairs, norm_prod]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        have h₁ := hΓA i s hs (by simpa using hs.1)
        have h₂ := hΓB i s hs (by simp; linarith [hs.2])
        push_cast at h₁ h₂
        rw [one_mul] at h₁
        rw [neg_one_mul, ← sub_eq_add_neg] at h₂
        have he : Real.exp (-(π * |s.im|)) =
            Real.exp (-(π / 2) * |s.im|) * Real.exp (-(π / 2) * |s.im|) := by
          rw [← Real.exp_add]; ring_nf
        rw [norm_mul, he, pow_add]
        refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
        ring
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          Finset.prod_const, ← Real.exp_natCast_mul, Finset.card_univ]
        ring_nf

/-- For at least three pairs, the Gamma pairs times a power of `1 + |Im s|` and `e^{2π |Im s|}` are
bounded by a multiple of `(1 + (Im s)²)⁻¹` on the strip. -/
private theorem exists_norm_gammaPairs_mul_le (hι : 3 ≤ Fintype.card ι)
    (ha : ∀ i, 0 < (a i).re + u) (hb : ∀ i, 0 < (b i).re - v) (m : ℕ) :
    ∃ C, ∀ s : ℂ, s.re ∈ Icc u v →
      ‖gammaPairs a b s‖ * (1 + |s.im|) ^ m * Real.exp (2 * π * |s.im|) ≤
        C * (1 + s.im ^ 2)⁻¹ := by
  obtain ⟨C, hC, K, h⟩ := exists_norm_gammaPairs_le ha hb
  refine ⟨C * ((K + m + 2).factorial * Real.exp π / π ^ (K + m + 2)), fun s hs ↦ ?_⟩
  have hD : (1 + |s.im|) ^ (K + m) * Real.exp (-(π * |s.im|)) ≤
      (K + m + 2).factorial * Real.exp π / π ^ (K + m + 2) * (1 + s.im ^ 2)⁻¹ := by
    have h := TauCeti.one_add_pow_mul_exp_neg_mul_le Real.pi_pos
      (by linarith [abs_nonneg s.im] : -1 ≤ |s.im|) (K + m + 2)
    have hsq : 1 + s.im ^ 2 ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im, sq_abs s.im]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h
    rw [mul_right_comm, pow_add _ (K + m) 2, neg_mul]
    gcongr
  have hn : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  calc ‖gammaPairs a b s‖ * (1 + |s.im|) ^ m * Real.exp (2 * π * |s.im|)
      ≤ C * (1 + |s.im|) ^ K * Real.exp (-(3 * π * |s.im|)) * (1 + |s.im|) ^ m *
          Real.exp (2 * π * |s.im|) := by
        gcongr
        refine (h s hs).trans ?_
        gcongr
    _ = C * ((1 + |s.im|) ^ (K + m) * Real.exp (-(π * |s.im|))) := by
        rw [show -(π * |s.im|) = -(3 * π * |s.im|) + 2 * π * |s.im| by ring, Real.exp_add]
        ring
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hD hC.le

/-- `‖sin (2πs)‖ ≤ e^{2π |Im s|}`. -/
private theorem norm_sin_two_pi_mul_le (s : ℂ) :
    ‖sin (2 * π * s)‖ ≤ Real.exp (2 * π * |s.im|) := by
  have h := norm_sin_le_exp_abs_im (2 * π * s)
  have him : (2 * π * s).im = 2 * π * s.im := by
    rw [mul_assoc, ← ofReal_ofNat, im_ofReal_mul, im_ofReal_mul, mul_assoc]
  rwa [him, abs_mul, abs_of_pos Real.two_pi_pos] at h

/-- All polynomial moments of the weight on the imaginary axis exist, for at least three
parameters with positive real part. -/
private theorem integrable_wilsonWeight_mul_pow (hι : 3 ≤ Fintype.card ι)
    (ha : ∀ i, 0 < (a i).re) (m : ℕ) :
    Integrable fun t : ℝ ↦ wilsonWeight a (t * I) * (t * I) ^ m := by
  obtain ⟨C, hC⟩ := exists_norm_gammaPairs_mul_le (u := 0) (v := 0) hι (by simpa using ha)
    (by simpa using ha) (m + 1)
  have hcont : Continuous fun t : ℝ ↦ gammaPairs a a (t * I) :=
    continuous_iff_continuousAt.2 fun t ↦
      (differentiableAt_gammaPairs (by simpa using ha) (by simpa using ha)).continuousAt.comp'
        (f := fun t : ℝ ↦ (t : ℂ) * I) (by fun_prop)
  refine ((integrable_inv_one_add_sq.const_mul C).const_mul (2 / π)).mono'
    (Continuous.aestronglyMeasurable (by unfold wilsonWeight; fun_prop)) (.of_forall fun t ↦ ?_)
  have hs := hC (t * I) (by simp)
  have hsin := norm_sin_two_pi_mul_le (t * I)
  rw [show ((t : ℂ) * I).im = t by simp] at hs hsin
  have ht : |t| ^ m * |t| ≤ (1 + |t|) ^ (m + 1) := by
    rw [← pow_succ]; gcongr; linarith
  calc ‖wilsonWeight a (t * I) * (t * I) ^ m‖
      = 2 / π * (‖gammaPairs a a (t * I)‖ * (|t| ^ m * |t|) * ‖sin (2 * π * (t * I))‖) := by
        simp only [wilsonWeight, norm_mul, norm_div, norm_neg, norm_pow, norm_I, mul_one,
          norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_ofNat]
        ring
    _ ≤ 2 / π * (‖gammaPairs a a (t * I)‖ * (1 + |t|) ^ (m + 1) * Real.exp (2 * π * |t|)) := by
        gcongr
    _ ≤ _ := by gcongr

/-- The weight on the imaginary axis is integrable. -/
private theorem integrable_wilsonWeight (hι : 3 ≤ Fintype.card ι) (ha : ∀ i, 0 < (a i).re) :
    Integrable fun t : ℝ ↦ wilsonWeight a (t * I) := by
  simpa using integrable_wilsonWeight_mul_pow hι ha 0

end Bounds

/-! ### The recurrence in one parameter -/

section Recurrence

variable {a : Fin 4 → ℂ}

/-- The function whose integrals over the lines `Re s = 0` and `Re s = 1` agree. -/
private noncomputable def wilsonShift (a : Fin 4 → ℂ) (s : ℂ) : ℂ :=
  sin (2 * π * s) * gammaPairs a (fun i ↦ a i + 1) s

/-- Bringing the function of the contour shift from the line `Re s = 1` back to `Re s = 0`. -/
private theorem wilsonShift_one_add (a : Fin 4 → ℂ) (s : ℂ) :
    wilsonShift a (1 + s) = -wilsonShift a (-s) := by
  have hsin : sin (2 * π * (1 + s)) = -sin (2 * π * -s) := by
    rw [mul_neg, sin_neg, neg_neg, mul_add, mul_one, add_comm, sin_add_two_pi]
  rw [wilsonShift, wilsonShift, hsin, neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm]
  ring_nf

/-- On the imaginary axis the factors `Γ(aᵢ + 1 - s)` are `(aᵢ - s) Γ(aᵢ - s)`. -/
private theorem wilsonShift_eq (ha : ∀ i, 0 < (a i).re) {s : ℂ} (hs : s.re = 0) :
    wilsonShift a s = sin (2 * π * s) * gammaPairs a a s * ∏ i, (a i - s) := by
  rw [mul_assoc, wilsonShift, gammaPairs, gammaPairs, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : a i - s ≠ 0 := ne_zero_of_re_pos (by simpa [hs] using ha i)
  rw [show a i + 1 - s = a i - s + 1 by ring, Gamma_add_one _ hi]
  ring

/-- A bound on the function of the contour shift in the strip `0 ≤ Re s ≤ 1`. -/
private theorem exists_norm_wilsonShift_le (ha : ∀ i, 0 < (a i).re) :
    ∃ C, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖wilsonShift a s‖ ≤ C * (1 + s.im ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_gammaPairs_mul_le (a := a) (b := fun i ↦ a i + 1) (u := 0) (v := 1)
    (by simp) (by simpa using ha) (by simpa using ha) 0
  refine ⟨C, fun s h₀ h₁ ↦ le_trans ?_ (hC s ⟨h₀, h₁⟩)⟩
  rw [wilsonShift, norm_mul, mul_comm, pow_zero, mul_one]
  gcongr
  exact norm_sin_two_pi_mul_le s

/-- The function of the contour shift is holomorphic on the strip. -/
private theorem differentiableAt_wilsonShift (ha : ∀ i, 0 < (a i).re) {s : ℂ} (h₀ : 0 ≤ s.re)
    (h₁ : s.re ≤ 1) : DifferentiableAt ℂ (wilsonShift a) s :=
  DifferentiableAt.mul (by fun_prop) (differentiableAt_gammaPairs
    (fun i ↦ by linarith [ha i]) fun i ↦ by simp only [add_re, one_re]; linarith [ha i])

/-- The integrals of the shifted function over `Re s = 1` and `Re s = 0` agree. -/
private theorem integral_wilsonShift_one_add (ha : ∀ i, 0 < (a i).re) :
    ∫ t : ℝ, wilsonShift a (1 + t * I) = ∫ t : ℝ, wilsonShift a (t * I) := by
  obtain ⟨C, hC⟩ := exists_norm_wilsonShift_le ha
  have hd {s : ℂ} := differentiableAt_wilsonShift ha (s := s)
  simpa using TauCeti.Contour.integral_vertical_eq_of_norm_le_inv_one_add_sq (F := wilsonShift a)
    zero_le_one (fun s hs ↦ (hd hs.1 hs.2).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd hs.1.le hs.2.le).differentiableWithinAt) hC

/-- The function of the contour shift is integrable on the lines `Re s = x`, `0 ≤ x ≤ 1`. -/
private theorem integrable_wilsonShift (ha : ∀ i, 0 < (a i).re) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Integrable fun t : ℝ ↦ wilsonShift a (x + t * I) := by
  obtain ⟨C, hC⟩ := exists_norm_wilsonShift_le ha
  refine (integrable_inv_one_add_sq.const_mul C).mono' (Continuous.aestronglyMeasurable
    (continuous_iff_continuousAt.2 fun t ↦ ?_)) (.of_forall fun t ↦ ?_)
  · exact (differentiableAt_wilsonShift ha (by simpa using hx.1)
      (by simpa using hx.2)).continuousAt.comp' (f := fun t : ℝ ↦ (x : ℂ) + t * I) (by fun_prop)
  · simpa using hC (x + t * I) (by simpa using hx.1) (by simpa using hx.2)

/-- With `e₁, e₃` the elementary symmetric functions of the parameters, the integral of the weight
times `e₁ s² + e₃` vanishes. -/
private theorem integral_wilsonWeight_mul_quadratic {a b c d : ℂ}
    (h : ∀ i, 0 < (![a, b, c, d] i).re) :
    ∫ t : ℝ, wilsonWeight ![a, b, c, d] (t * I) * ((a + b + c + d) * (t * I) ^ 2 +
      (a * b * c + a * b * d + a * c * d + b * c * d)) = 0 := by
  have h₀ := integrable_wilsonShift h (x := 0) (by simp)
  have h₁ := integrable_wilsonShift h (x := 1) (by simp)
  simp only [ofReal_zero, ofReal_one, zero_add] at h₀ h₁
  have he (t : ℝ) : wilsonWeight ![a, b, c, d] (t * I) * ((a + b + c + d) * (t * I) ^ 2 +
      (a * b * c + a * b * d + a * c * d + b * c * d)) =
      -(π : ℂ)⁻¹ * (wilsonShift ![a, b, c, d] (1 + t * I) - wilsonShift ![a, b, c, d] (t * I)) := by
    have hG : gammaPairs ![a, b, c, d] ![a, b, c, d] (-(t * I)) =
        gammaPairs ![a, b, c, d] ![a, b, c, d] (t * I) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [wilsonShift_one_add, wilsonShift_eq h (by simp), wilsonShift_eq h (by simp), hG,
      wilsonWeight, mul_neg, sin_neg]
    simp only [Fin.prod_univ_four, Matrix.cons_val]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub h₁ h₀, integral_wilsonShift_one_add h, sub_self, mul_zero]

/-- The integral of the weight over the imaginary axis. -/
private noncomputable def wilsonIntegral {ι : Type*} [Fintype ι] (a : ι → ℂ) : ℂ :=
  ∫ t : ℝ, wilsonWeight a (t * I)

/-- Raising a parameter by one multiplies the integral by a rational function. -/
private theorem wilsonIntegral_add_one {a b c d : ℂ} (h : ∀ i, 0 < (![a, b, c, d] i).re) :
    (a + b + c + d) * wilsonIntegral ![a + 1, b, c, d] =
      (a + b) * (a + c) * (a + d) * wilsonIntegral ![a, b, c, d] := by
  have ha : 0 < a.re := h 0
  have h₀ := integrable_wilsonWeight (by simp) h
  have h₂ := integrable_wilsonWeight_mul_pow (by simp) h 2
  have he (t : ℝ) : wilsonWeight ![a + 1, b, c, d] (t * I) =
      a ^ 2 * wilsonWeight ![a, b, c, d] (t * I) -
        wilsonWeight ![a, b, c, d] (t * I) * (t * I) ^ 2 := by
    have h₁ : a + t * I ≠ 0 := ne_zero_of_re_pos (by simpa using ha)
    have h₂ : a - t * I ≠ 0 := ne_zero_of_re_pos (by simpa using ha)
    simp only [wilsonWeight, gammaPairs, Fin.prod_univ_four, Matrix.cons_val,
      add_right_comm a 1, add_sub_right_comm a 1, Gamma_add_one _ h₁, Gamma_add_one _ h₂]
    ring
  have hm := integral_wilsonWeight_mul_quadratic h
  have hsplit (w x y z : ℂ) : w * (x * y + z) = x * (w * y) + w * z := by ring
  simp_rw [hsplit] at hm
  rw [integral_add (h₂.const_mul _) (h₀.mul_const _), integral_const_mul, integral_mul_const] at hm
  simp_rw [wilsonIntegral, he]
  rw [integral_sub (h₀.const_mul _) h₂, integral_const_mul]
  linear_combination -hm

end Recurrence

/-! ### The limit of a large parameter -/

section Limit

/-- The size `n! n^(z - 1)` of `Γ(z + n)` for large `n`. -/
private noncomputable def gammaScale (z : ℂ) (n : ℕ) : ℂ := n.factorial * (n : ℂ) ^ (z - 1)

/-- Shifting the argument of `gammaScale` multiplies it by a power of `n`. -/
private theorem gammaScale_add (z w : ℂ) {n : ℕ} (hn : n ≠ 0) :
    gammaScale (z + w) n = gammaScale z n * (n : ℂ) ^ w := by
  rw [gammaScale, gammaScale, add_sub_right_comm, cpow_add _ _ (Nat.cast_ne_zero.2 hn), mul_assoc]

/-- `gammaScale` does not vanish for `n ≠ 0`. -/
private theorem gammaScale_ne_zero (z : ℂ) {n : ℕ} (hn : n ≠ 0) : gammaScale z n ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero)
    (cpow_ne_zero_iff.2 (.inl (Nat.cast_ne_zero.2 hn)))

/-- `Γ(z + n)` divided by its size tends to `1`. -/
private theorem tendsto_Gamma_div_gammaScale (z : ℂ) :
    Tendsto (fun n : ℕ ↦ Gamma (z + n) / gammaScale z n) atTop (𝓝 1) := by
  simpa [gammaScale, div_eq_mul_inv, mul_comm] using
    (tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow z).inv₀ one_ne_zero

/-- A pair of Gamma factors with opposite shifts, relative to the square of the size. -/
private theorem tendsto_Gamma_pair_div (a w : ℂ) :
    Tendsto (fun n : ℕ ↦ Gamma (a + n + w) * Gamma (a + n - w) / gammaScale a n ^ 2) atTop
      (𝓝 1) := by
  have h := (tendsto_Gamma_div_gammaScale (a + w)).mul (tendsto_Gamma_div_gammaScale (a + -w))
  rw [one_mul] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hw : (n : ℂ) ^ w * (n : ℂ) ^ (-w) = 1 := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.2 hn), add_neg_cancel, cpow_zero]
  rw [div_mul_div_comm, gammaScale_add a w hn, gammaScale_add a (-w) hn, mul_mul_mul_comm, hw,
    mul_one, ← sq, add_right_comm a w, add_right_comm a (-w), ← sub_eq_add_neg]

/-- The Gamma factors that contain the first parameter. -/
private noncomputable def wilsonRatio (a b c d : ℂ) : ℂ :=
  Gamma (a + b) * Gamma (a + c) * Gamma (a + d) / Gamma (a + b + c + d)

/-- The Gamma factors with a large first parameter, relative to the square of the size. -/
private theorem tendsto_wilsonRatio_div (a b c d : ℂ) :
    Tendsto (fun n : ℕ ↦ wilsonRatio (a + n) b c d / gammaScale a n ^ 2) atTop (𝓝 1) := by
  have h := (((tendsto_Gamma_div_gammaScale (a + b)).mul (tendsto_Gamma_div_gammaScale
    (a + c))).mul (tendsto_Gamma_div_gammaScale (a + d))).div
    (tendsto_Gamma_div_gammaScale (a + (b + c + d))) one_ne_zero
  simp only [one_mul, div_one] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hs := gammaScale_ne_zero a hn
  have hp (w : ℂ) : (n : ℂ) ^ w ≠ 0 := cpow_ne_zero_iff.2 (.inl hn')
  have hG (w : ℂ) : a + n + w = a + w + n := add_right_comm _ _ _
  have hsum : a + b + n + c + d = a + (b + c + d) + n := by ring
  simp only [Pi.div_apply, wilsonRatio, hG, hsum, gammaScale_add a _ hn, cpow_add _ _ hn']
  field_simp [hp b, hp c, hp d]

/-- For large `n`, the function `Γ` on the line `Re s = Re a + n` is at most twice the size of
`Γ(a + n)`. -/
private theorem eventually_norm_Gamma_le (a : ℂ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℂ, s.re = a.re + n → ‖Gamma s‖ ≤ 2 * ‖gammaScale a n‖ := by
  have h := (tendsto_Gamma_div_gammaScale (a.re : ℂ)).norm.eventually_le_const
    (u := 2) (by norm_num)
  have hre : ∀ᶠ n : ℕ in atTop, -a.re < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (-a.re)
  filter_upwards [h, eventually_ne_atTop 0, hre] with n h hn hre s hs
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hscale : ‖gammaScale (a.re : ℂ) n‖ = ‖gammaScale a n‖ := by
    simp [gammaScale, norm_natCast_cpow_of_pos hn0]
  rw [norm_div, hscale, div_le_iff₀ (norm_pos_iff.2 (gammaScale_ne_zero a hn))] at h
  have hpos : 0 < s.re := by linarith
  refine (norm_Gamma_le_Gamma_re hpos).trans (le_trans ?_ h)
  rw [hs, ← ofReal_natCast, ← ofReal_add, Gamma_ofReal, norm_real]
  exact le_abs_self _

/-- As the first parameter grows, the four-parameter integral, relative to the square of the size of
`Γ(a + n)`, tends to the three-parameter integral. -/
private theorem tendsto_wilsonIntegral_div (a : ℂ) {b c d : ℂ} (h : ∀ i, 0 < (![b, c, d] i).re) :
    Tendsto (fun n : ℕ ↦ wilsonIntegral ![a + n, b, c, d] / gammaScale a n ^ 2) atTop
      (𝓝 (wilsonIntegral ![b, c, d])) := by
  have h₄ : ∀ᶠ n : ℕ in atTop, ∀ i, 0 < (![a + n, b, c, d] i).re :=
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (-a.re)).mono fun n hn ↦
      Fin.cases (by simpa using neg_lt_iff_pos_add'.1 hn) h
  have he (n : ℕ) (t : ℝ) : wilsonWeight ![a + n, b, c, d] (t * I) / gammaScale a n ^ 2 =
      Gamma (a + n + t * I) * Gamma (a + n - t * I) / gammaScale a n ^ 2 *
        wilsonWeight ![b, c, d] (t * I) := by
    simp only [wilsonWeight, gammaPairs, Fin.prod_univ_succ (n := 3), Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring
  simp_rw [wilsonIntegral, ← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ 4 * ‖wilsonWeight ![b, c, d] (t * I)‖) (h₄.mono fun n hn ↦
      ((integrable_wilsonWeight (by simp) hn).div_const _).aestronglyMeasurable) ?_
    ((integrable_wilsonWeight (by simp) h).norm.const_mul 4) (.of_forall fun t ↦ ?_)
  · filter_upwards [eventually_norm_Gamma_le a, eventually_ne_atTop 0] with n hΓ hn
    refine .of_forall fun t ↦ ?_
    have hs := norm_pos_iff.2 (gammaScale_ne_zero a hn)
    rw [he, norm_mul, norm_div, norm_mul, norm_pow]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * ‖gammaScale a n‖ * (2 * ‖gammaScale a n‖) := by
            gcongr <;> exact hΓ _ (by simp)
      _ = _ := by ring
  · simp_rw [he]
    simpa using (tendsto_Gamma_pair_div a (t * I)).mul_const (wilsonWeight ![b, c, d] (t * I))

/-- The four-parameter integral is the product of the Gamma factors with the first parameter and an
integral that does not depend on that parameter. -/
private theorem wilsonIntegral_eq_ratio_mul {a b c d : ℂ} (h : ∀ i, 0 < (![a, b, c, d] i).re) :
    wilsonIntegral ![a, b, c, d] = wilsonRatio a b c d * wilsonIntegral ![b, c, d] := by
  obtain ⟨ha, hb, hc, hd⟩ : 0 < a.re ∧ 0 < b.re ∧ 0 < c.re ∧ 0 < d.re := ⟨h 0, h 1, h 2, h 3⟩
  have h₄ (n : ℕ) : ∀ i, 0 < (![a + n, b, c, d] i).re :=
    Fin.cases (by simpa using add_pos_of_pos_of_nonneg (h 0) n.cast_nonneg) fun i ↦ h i.succ
  -- The quotient of the integral and the Gamma factors does not change under `a ↦ a + n`.
  have hn (n : ℕ) : wilsonIntegral ![a + n, b, c, d] * wilsonRatio a b c d =
      wilsonIntegral ![a, b, c, d] * wilsonRatio (a + n) b c d := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hrec := wilsonIntegral_add_one (h₄ n)
      have hpos (w : ℂ) (hw : 0 < w.re) : a + n + w ≠ 0 := ne_zero_of_re_pos (by
        simp only [add_re, natCast_re]; positivity)
      have hbcd : a + n + b + c + d ≠ 0 := by
        simpa only [add_assoc] using hpos (b + (c + d)) (by simp only [add_re]; positivity)
      have hr : wilsonRatio (a + n + 1) b c d = (a + n + b) * (a + n + c) * (a + n + d) /
          (a + n + b + c + d) * wilsonRatio (a + n) b c d := by
        simp only [wilsonRatio, add_right_comm _ (1 : ℂ), Gamma_add_one _ (hpos b hb),
          Gamma_add_one _ (hpos c hc), Gamma_add_one _ (hpos d hd), Gamma_add_one _ hbcd]
        rw [div_mul_div_comm]
        ring_nf
      rw [Nat.cast_succ, ← add_assoc, hr]
      field_simp
      linear_combination wilsonRatio a b c d * hrec +
        (a + n + b) * (a + n + c) * (a + n + d) * ih
  have h₁ := (tendsto_wilsonIntegral_div a fun i ↦ h i.succ).mul_const (wilsonRatio a b c d)
  have h₂ := (tendsto_wilsonRatio_div a b c d).const_mul (wilsonIntegral ![a, b, c, d])
  rw [mul_one] at h₂
  rw [mul_comm]
  refine tendsto_nhds_unique (h₂.congr fun n ↦ ?_) h₁
  rw [div_mul_eq_mul_div, hn, mul_div_assoc]

end Limit

/-! ### The evaluation -/

/-- At four parameters `1/2` the weight is an elementary function. -/
private theorem wilsonWeight_half (t : ℝ) :
    wilsonWeight ![1 / 2, 1 / 2, 1 / 2, 1 / 2] (t * I) =
      ((4 * π ^ 2 * (π * t * (Real.sinh (π * t) / Real.cosh (π * t) ^ 3)) : ℝ) : ℂ) := by
  have hcosh : (Real.cosh (π * t) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos _).ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hΓ : Gamma (1 / 2 + t * I) * Gamma (1 / 2 - t * I) = π / Real.cosh (π * t) := by
    have h := inv_Gamma_one_half_add_mul_inv_Gamma_one_half_sub (t * I)
    rw [← mul_assoc, cos_mul_I, ← mul_inv] at h
    rw [← inv_inj, h, inv_div]
    push_cast
    rfl
  have hsin : sin (2 * π * (t * I)) = 2 * Real.sinh (π * t) * Real.cosh (π * t) * I := by
    rw [← mul_assoc, sin_mul_I, mul_assoc, sinh_two_mul]
    push_cast
    rfl
  simp only [wilsonWeight, gammaPairs, Fin.prod_univ_four, Matrix.cons_val, hΓ, hsin]
  push_cast at hcosh ⊢
  field_simp
  linear_combination (-4 * (t : ℂ) * sinh (π * t)) * I_sq

/-- The integral with all parameters equal to `1/2`. -/
private theorem wilsonIntegral_half : wilsonIntegral ![1 / 2, 1 / 2, 1 / 2, 1 / 2] = 4 * π := by
  rw [wilsonIntegral]
  simp_rw [wilsonWeight_half]
  rw [integral_complex_ofReal, integral_const_mul, Measure.integral_comp_mul_left
    (fun x ↦ x * (Real.sinh x / Real.cosh x ^ 3)), TauCeti.integral_mul_sinh_div_cosh_pow_three,
    abs_of_pos (inv_pos.2 Real.pi_pos), smul_eq_mul, mul_one]
  push_cast
  field_simp

/-- The integral for arbitrary parameters with positive real part. -/
private theorem wilsonIntegral_eq {a b c d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re)
    (hd : 0 < d.re) : wilsonIntegral ![a, b, c, d] = 4 * π * (wilsonRatio a b c d *
      (Gamma (b + c) * Gamma (b + d) * Gamma (c + d))) := by
  have hΓ {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) : Gamma (z + w) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simpa using add_pos hz hw)
  -- The quotient of the integral and the Gamma factors.
  let J (a b c d : ℂ) : ℂ := wilsonIntegral ![a, b, c, d] /
    (wilsonRatio a b c d * (Gamma (b + c) * Gamma (b + d) * Gamma (c + d)))
  have hratio {a b c d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
      wilsonRatio a b c d ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (hΓ ha hb) (hΓ ha hc)) (hΓ ha hd))
      (hΓ (by simp only [add_re]; positivity) hd)
  have hfirst {a a' b c d : ℂ} (ha : 0 < a.re) (ha' : 0 < a'.re) (hb : 0 < b.re) (hc : 0 < c.re)
      (hd : 0 < d.re) : J a b c d = J a' b c d := by
    have h {z : ℂ} (hz : 0 < z.re) : ∀ i, 0 < (![z, b, c, d] i).re := by
      intro i; fin_cases i <;> assumption
    simp only [J]
    rw [wilsonIntegral_eq_ratio_mul (h ha), wilsonIntegral_eq_ratio_mul (h ha'),
      mul_div_mul_left _ _ (hratio ha hb hc hd), mul_div_mul_left _ _ (hratio ha' hb hc hd)]
  have hrot (a b c d : ℂ) : J a b c d = J b c d a := by
    have hI : wilsonIntegral ![a, b, c, d] = wilsonIntegral ![b, c, d, a] := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [wilsonWeight, gammaPairs, Fin.prod_univ_four, Matrix.cons_val]
      ring
    simp only [J, wilsonRatio, hI, add_comm b a, add_comm c a, add_comm d a,
      show b + c + d + a = a + b + c + d by ring]
    ring
  have hh : 0 < ((1 / 2 : ℂ)).re := by norm_num
  have hJ : J a b c d = 4 * π := by
    rw [hfirst ha hh hb hc hd, hrot, hfirst hb hh hc hd hh, hrot, hfirst hc hh hd hh hh, hrot,
      hfirst hd hh hh hh hh]
    have h2 : Gamma (1 + 1 / 2 + 1 / 2) = 1 := by
      rw [add_assoc, add_halves, Gamma_add_one _ one_ne_zero, Gamma_one, mul_one]
    simp only [J, wilsonRatio, wilsonIntegral_half, add_halves, h2, Gamma_one, mul_one, div_one]
  exact (div_eq_iff (mul_ne_zero (hratio ha hb hc hd)
    (mul_ne_zero (mul_ne_zero (hΓ hb hc) (hΓ hb hd)) (hΓ hc hd)))).1 hJ

/-- The integrand of the de Branges–Wilson integral, for any number `n ≥ 3` of parameters with
positive real part, is integrable. -/
theorem integrable_deBrangesWilson {ι : Type*} [Fintype ι] (hι : 3 ≤ Fintype.card ι) {a : ι → ℂ}
    (ha : ∀ k, 0 < (a k).re) :
    Integrable fun t : ℝ ↦ (∏ k, Gamma (a k + I * t) * Gamma (a k - I * t)) *
      (Gamma (2 * I * t))⁻¹ * (Gamma (-2 * I * t))⁻¹ := by
  simpa only [wilsonWeight_mul_I] using integrable_wilsonWeight hι ha

/-- **The de Branges–Wilson integral** (DLMF 5.13.5): for four parameters with positive real part,
`(4π)⁻¹ ∫_ℝ ∏ₖ Γ(aₖ + it) Γ(aₖ - it) · Γ(2it)⁻¹ Γ(-2it)⁻¹ dt` is
`∏_{j<k} Γ(aⱼ + aₖ) · Γ(a₁ + a₂ + a₃ + a₄)⁻¹`. -/
theorem integral_deBrangesWilson {a : Fin 4 → ℂ} (ha : ∀ k, 0 < (a k).re) :
    1 / (4 * π) * ∫ t : ℝ, (∏ k, Gamma (a k + I * t) * Gamma (a k - I * t)) *
        (Gamma (2 * I * t))⁻¹ * (Gamma (-2 * I * t))⁻¹ =
      (∏ j, ∏ k, if j < k then Gamma (a j + a k) else 1) * (Gamma (∑ k, a k))⁻¹ := by
  have h := wilsonIntegral_eq (ha 0) (ha 1) (ha 2) (ha 3)
  rw [← List.ofFn_inj.1 (by simp : List.ofFn a = List.ofFn ![a 0, a 1, a 2, a 3])] at h
  simp_rw [← wilsonWeight_mul_I]
  rw [← wilsonIntegral, h, ← mul_assoc, one_div_mul_cancel (by simp), one_mul,
    wilsonRatio]
  simp [Fin.prod_univ_four, Fin.sum_univ_four]
  ring

end Complex
