/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Trig.Polynomial
public import Mathlib.Analysis.Fourier.ZMod
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.FinEquiv

/-!
# Equispaced sampling of finite trigonometric polynomials

`sampleDFT N f k` is the normalized discrete Fourier transform of the samples of `f` at
`2πj/N`, for `j < N`. It is linear in `f` and periodic in the frequency `k` modulo `N`.
For a finite trigonometric polynomial, sampling groups its coefficients by residue modulo `N`.
No continuity or summability assumption on the sampled function is needed.

## Main results

* `TauCeti.sampleDFT_eq_sum`: the explicit sum over the equispaced nodes.
* `TauCeti.trigPoly_apply_node`: node values expressed through the inverse DFT.
* `TauCeti.sampleDFT_trigPoly`: exact finite aliasing by congruent frequencies.
* `TauCeti.sampleDFT_congr`: dependence only on the sampled values.
-/

public section

open Complex Real

namespace TauCeti

/-- The **trapezoidal value** `N⁻¹ ∑_{j < N} f (2πj/N) w_N^{jk}`, `w_N = exp (-2πi/N)`, of the
`k`-th Fourier coefficient of `f` on `[0, 2π]`, written with `ZMod.dft` of the samples. -/
noncomputable def sampleDFT (N : ℕ) [NeZero N] (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft (fun j : ZMod N ↦ f (2 * π * j.val / N)) (k : ZMod N)

/-- The defining formula of `sampleDFT`. -/
theorem sampleDFT_def (N : ℕ) [NeZero N] (f : ℝ → ℂ) (k : ℤ) :
    sampleDFT N f k = (N : ℂ)⁻¹ * ZMod.dft (fun j : ZMod N ↦ f (2 * π * j.val / N)) (k : ZMod N) :=
  (rfl)

/-- The sampled Fourier coefficient as an explicit sum over the equispaced nodes. -/
theorem sampleDFT_eq_sum (N : ℕ) [NeZero N] (f : ℝ → ℂ) (k : ℤ) :
    sampleDFT N f k = (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N,
      f (2 * π * j / N) * cexp (-(k * (2 * π * j / N : ℝ) * I)) := by
  rw [sampleDFT_def, ZMod.dft_apply, ← ZMod.sum_val_eq_sum_range fun j ↦
    f (2 * π * j / N) * cexp (-(k * (2 * π * j / N : ℝ) * I))]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  simpa only [smul_eq_mul, Int.cast_neg, mul_neg, neg_mul, mul_comm] using
    congrArg (fun z : ℂ ↦ z * f (2 * π * j.val / N))
      (ZMod.stdAddChar_mul_intCast_eq_exp j (-k))

/-- The values of a finite trigonometric polynomial at sampling nodes are the inverse DFT
of its coefficients grouped by residue, scaled by the sample count. -/
theorem trigPoly_apply_node (N : ℕ) [NeZero N] (s : Finset ℤ) (d : ℤ → ℂ) (j : ZMod N) :
    trigPoly s d (2 * π * j.val / N) =
      (N : ℂ) * ZMod.dft.symm
        (fun r : ZMod N ↦ ∑ l ∈ s, if (l : ZMod N) = r then d l else 0) j := by
  rw [ZMod.invDFT_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul, trigPoly_def]
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [mul_comm, ZMod.stdAddChar_mul_intCast_eq_exp]

/-- **Finite aliasing.** Sampling a finite trigonometric polynomial collects exactly the
coefficients whose frequencies are congruent to `k` modulo the sample count `N`. -/
theorem sampleDFT_trigPoly (N : ℕ) [NeZero N] (s : Finset ℤ) (d : ℤ → ℂ) (k : ℤ) :
    sampleDFT N (trigPoly s d) k =
      ∑ l ∈ s, if (l : ZMod N) = (k : ZMod N) then d l else 0 := by
  have hs : (fun j : ZMod N ↦ trigPoly s d (2 * π * j.val / N)) =
      (N : ℂ) • ZMod.dft.symm
        (fun r : ZMod N ↦ ∑ l ∈ s, if (l : ZMod N) = r then d l else 0) :=
    funext (trigPoly_apply_node N s d)
  rw [sampleDFT_def, hs]
  simp [map_smul, smul_eq_mul, NeZero.ne]

/-- Sampled Fourier coefficients depend only on the values at the sampling nodes. -/
theorem sampleDFT_congr (N : ℕ) [NeZero N] {f g : ℝ → ℂ}
    (h : ∀ j < N, f (2 * π * j / N) = g (2 * π * j / N)) :
    sampleDFT N f = sampleDFT N g := by
  have hs : (fun j : ZMod N ↦ f (2 * π * j.val / N)) =
      (fun j : ZMod N ↦ g (2 * π * j.val / N)) :=
    funext fun j ↦ h j.val (ZMod.val_lt j)
  funext k
  rw [sampleDFT_def, sampleDFT_def, hs]

/-- The trapezoidal value of the zero function vanishes. -/
@[simp]
theorem sampleDFT_zero (N : ℕ) [NeZero N] (k : ℤ) : sampleDFT N 0 k = 0 := by
  simp [sampleDFT_def, ← Pi.zero_def]

/-- The trapezoidal value is additive in the sampled function. -/
theorem sampleDFT_add (N : ℕ) [NeZero N] (f g : ℝ → ℂ) (k : ℤ) :
    sampleDFT N (f + g) k = sampleDFT N f k + sampleDFT N g k := by
  -- the samples of `f + g` are the sum of the samples, by definition of `+` on functions
  have h : (fun j : ZMod N ↦ (f + g) (2 * π * j.val / N)) =
      (fun j : ZMod N ↦ f (2 * π * j.val / N)) + fun j : ZMod N ↦ g (2 * π * j.val / N) := rfl
  rw [sampleDFT_def, sampleDFT_def, sampleDFT_def, h, map_add, Pi.add_apply, mul_add]

/-- The trapezoidal value is homogeneous in the sampled function. -/
theorem sampleDFT_smul (N : ℕ) [NeZero N] (c : ℂ) (f : ℝ → ℂ) (k : ℤ) :
    sampleDFT N (c • f) k = c * sampleDFT N f k := by
  -- the samples of `c • f` are `c` times the samples, by definition of `•` on functions
  have h : (fun j : ZMod N ↦ (c • f) (2 * π * j.val / N)) =
      c • fun j : ZMod N ↦ f (2 * π * j.val / N) := rfl
  rw [sampleDFT_def, sampleDFT_def, h, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The trapezoidal value is `N`-periodic in the frequency. -/
theorem sampleDFT_add_mul_natCast (N : ℕ) [NeZero N] (f : ℝ → ℂ) (k m : ℤ) :
    sampleDFT N f (k + m * N) = sampleDFT N f k := by
  simp [sampleDFT_def]

/-- With one sample, the trapezoidal value is `f 0` for every `k`. -/
@[simp]
theorem sampleDFT_one (f : ℝ → ℂ) (k : ℤ) : sampleDFT 1 f k = f 0 := by
  rw [sampleDFT_def, ZMod.dft_apply, Fintype.sum_subsingleton _ 0]
  simp

end TauCeti
