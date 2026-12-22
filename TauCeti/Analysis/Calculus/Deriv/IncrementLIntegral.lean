/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.ODE.Gronwall.InnerDeriv
import TauCeti.MeasureTheory.Integral.Lebesgue.OrdConnected

/-!
# Taylor remainders bounded by lower integrals of higher derivatives

If a curve `f : ℝ → E` in a real normed space has derivative `f'` and `f'` has derivative
`f''` on `[a, b]`, then

`‖f b - f a - (b - a) f'(b)‖ ≤ (b - a) ∫ₐᵇ ‖f''‖`

(`TauCeti.eNorm_sub_sub_smul_le_mul_lintegral`). This is the consistency error of a backward
difference quotient, the local truncation error of the backward Euler method. The same bound
holds with `f'(a)` (`TauCeti.eNorm_sub_sub_smul_left_le_mul_lintegral`), and the second-order
remainders at either end point are bounded by `((b - a)² / 2) ∫ₐᵇ ‖f'''‖`
(`TauCeti.eNorm_taylor_two_left_le_mul_lintegral`,
`TauCeti.eNorm_taylor_two_right_le_mul_lintegral`). Splitting `[a, b]` at its midpoint `m` gives
the two consistency errors of the Crank–Nicolson method, with the constants of their Peano
kernels:

* the midpoint rule, `‖f b - f a - (b - a) f'(m)‖ ≤ ((b - a)² / 8) ∫ₐᵇ ‖f'''‖`
  (`TauCeti.eNorm_sub_sub_smul_add_div_two_le_mul_lintegral`);
* the trapezoid average against the midpoint value,
  `‖(f a + f b) / 2 - f m‖ ≤ ((b - a) / 4) ∫ₐᵇ ‖f''‖`
  (`TauCeti.eNorm_inv_two_smul_add_sub_add_div_two_le_mul_lintegral`).

The bounds are in `ℝ≥0∞` with lower Lebesgue integrals, so the highest derivative need be
neither continuous, measurable nor integrable.

## Proof route

Each Taylor remainder, as a function of the expansion point, vanishes at one end point and has
derivative a multiple of the highest derivative, by a weight of size at most the constant; its
increment is bounded by the lower integral of the norm of its derivative
(`TauCeti.enorm_sub_le_lintegral_of_hasDerivWithinAt`), in the form
`TauCeti.enorm_sub_le_ofReal_mul_lintegral_of_hasDerivWithinAt`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  the proof of Theorem 1.6, pp. 16–17, for the two Crank–Nicolson consistency errors.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An increment bounded by a multiple of a lower integral.** If `φ` has derivative `φ'`
within `[a, b]` at every point of `[a, b]` and `‖φ' x‖ ≤ c g x` there, then
`‖φ b - φ a‖ ≤ c ∫ₐᵇ g`. -/
theorem enorm_sub_le_ofReal_mul_lintegral_of_hasDerivWithinAt {φ φ' : ℝ → E} {g : ℝ → ℝ≥0∞}
    {a b c : ℝ} (hab : a ≤ b) (hφ : ∀ x ∈ Icc a b, HasDerivWithinAt φ (φ' x) (Icc a b) x)
    (hle : ∀ x ∈ Icc a b, ‖φ' x‖ₑ ≤ ENNReal.ofReal c * g x) :
    ‖φ b - φ a‖ₑ ≤ ENNReal.ofReal c * ∫⁻ x in Icc a b, g x := by
  calc ‖φ b - φ a‖ₑ ≤ ∫⁻ x in Icc a b, ‖φ' x‖ₑ :=
        enorm_sub_le_lintegral_of_hasDerivWithinAt hab
          (fun x hx ↦ (hφ x hx).continuousWithinAt)
          (fun x hx ↦ ((hφ x (Ioo_subset_Icc_self hx)).hasDerivAt
            (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    _ ≤ ∫⁻ x in Icc a b, ENNReal.ofReal c * g x := setLIntegral_mono' measurableSet_Icc hle
    _ = ENNReal.ofReal c * ∫⁻ x in Icc a b, g x := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The Taylor remainder at the right end point.** If `f` has derivative `f'` and `f'` has
derivative `f''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'(b)‖ ≤ (b - a) ∫ₐᵇ ‖f''‖`. -/
theorem eNorm_sub_sub_smul_le_mul_lintegral {f f' f'' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' b‖ₑ ≤ ENNReal.ofReal (b - a) * ∫⁻ x in Icc a b, ‖f'' x‖ₑ := by
  -- The remainder `f x - f a - (x - a) f'(x)` vanishes at `a`, with derivative
  -- `-(x - a) f''(x)`.
  have h := enorm_sub_le_ofReal_mul_lintegral_of_hasDerivWithinAt
    (φ := fun x ↦ f x - f a - (x - a) • f' x) (φ' := fun x ↦ -((x - a) • f'' x))
    (g := fun x ↦ ‖f'' x‖ₑ) (c := b - a) hab
    (fun x hx ↦ (((hf x hx).sub_const (f a)).sub
      (((hasDerivWithinAt_id x _).sub_const a).smul (hf' x hx))).congr_deriv (by
        simp only [id, one_smul]; abel))
    fun x hx ↦ by
      rw [eNorm_neg, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.2 hx.1)]
      gcongr
      exact hx.2
  simpa using h

/-- **The Taylor remainder at the left end point.** If `f` has derivative `f'` and `f'` has
derivative `f''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'(a)‖ ≤ (b - a) ∫ₐᵇ ‖f''‖`. -/
theorem eNorm_sub_sub_smul_left_le_mul_lintegral {f f' f'' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' a‖ₑ ≤ ENNReal.ofReal (b - a) * ∫⁻ x in Icc a b, ‖f'' x‖ₑ := by
  -- The remainder `f b - f x - (b - x) f'(x)` vanishes at `b`, with derivative
  -- `-(b - x) f''(x)`.
  have h := enorm_sub_le_ofReal_mul_lintegral_of_hasDerivWithinAt
    (φ := fun x ↦ f b - f x - (b - x) • f' x) (φ' := fun x ↦ -((b - x) • f'' x))
    (g := fun x ↦ ‖f'' x‖ₑ) (c := b - a) hab
    (fun x hx ↦ (((hf x hx).const_sub (f b)).sub
      (((hasDerivWithinAt_id x _).const_sub b).smul (hf' x hx))).congr_deriv (by
        simp only [id, neg_smul, one_smul]; abel))
    fun x hx ↦ by
      rw [eNorm_neg, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.2 hx.2)]
      gcongr
      exact hx.1
  rw [← eNorm_neg]
  simpa using h

/-- **The second-order Taylor remainder at the left end point.** If `f`, `f'` and `f''` have
derivatives `f'`, `f''` and `f'''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'(a) - ((b - a)² / 2) f''(a)‖ ≤ ((b - a)² / 2) ∫ₐᵇ ‖f'''‖`. -/
theorem eNorm_taylor_two_left_le_mul_lintegral {f f' f'' f''' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivWithinAt f'' (f''' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' a - ((b - a) ^ 2 / 2) • f'' a‖ₑ ≤
      ENNReal.ofReal ((b - a) ^ 2 / 2) * ∫⁻ x in Icc a b, ‖f''' x‖ₑ := by
  -- The remainder `f b - f x - (b - x) f'(x) - ((b - x)² / 2) f''(x)` vanishes at `b`, with
  -- derivative `-((b - x)² / 2) f'''(x)`.
  have hq (x : ℝ) : HasDerivWithinAt (fun y ↦ (b - y) ^ 2 / 2) (-(b - x)) (Icc a b) x := by
    convert ((((hasDerivAt_id' x).const_sub b).pow 2).div_const 2).hasDerivWithinAt using 1
    ring
  have h := enorm_sub_le_ofReal_mul_lintegral_of_hasDerivWithinAt
    (φ := fun x ↦ f b - f x - (b - x) • f' x - ((b - x) ^ 2 / 2) • f'' x)
    (φ' := fun x ↦ -(((b - x) ^ 2 / 2) • f''' x)) (g := fun x ↦ ‖f''' x‖ₑ)
    (c := (b - a) ^ 2 / 2) hab
    (fun x hx ↦ ((((hf x hx).const_sub (f b)).sub
      (((hasDerivWithinAt_id x _).const_sub b).smul (hf' x hx))).sub
        ((hq x).smul (hf'' x hx))).congr_deriv (by simp only [id, neg_smul, one_smul]; abel))
    fun x hx ↦ by
      rw [eNorm_neg, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      gcongr
      · exact sub_nonneg.2 hx.2
      · exact hx.1
  rw [← eNorm_neg]
  simpa using h

/-- **The second-order Taylor remainder at the right end point.** If `f`, `f'` and `f''` have
derivatives `f'`, `f''` and `f'''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'(b) + ((b - a)² / 2) f''(b)‖ ≤ ((b - a)² / 2) ∫ₐᵇ ‖f'''‖`. -/
theorem eNorm_taylor_two_right_le_mul_lintegral {f f' f'' f''' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivWithinAt f'' (f''' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' b + ((b - a) ^ 2 / 2) • f'' b‖ₑ ≤
      ENNReal.ofReal ((b - a) ^ 2 / 2) * ∫⁻ x in Icc a b, ‖f''' x‖ₑ := by
  -- The remainder `f x - f a - (x - a) f'(x) + ((x - a)² / 2) f''(x)` vanishes at `a`, with
  -- derivative `((x - a)² / 2) f'''(x)`.
  have hq (x : ℝ) : HasDerivWithinAt (fun y ↦ (y - a) ^ 2 / 2) (x - a) (Icc a b) x := by
    convert ((((hasDerivAt_id' x).sub_const a).pow 2).div_const 2).hasDerivWithinAt using 1
    ring
  have h := enorm_sub_le_ofReal_mul_lintegral_of_hasDerivWithinAt
    (φ := fun x ↦ f x - f a - (x - a) • f' x + ((x - a) ^ 2 / 2) • f'' x)
    (φ' := fun x ↦ ((x - a) ^ 2 / 2) • f''' x) (g := fun x ↦ ‖f''' x‖ₑ)
    (c := (b - a) ^ 2 / 2) hab
    (fun x hx ↦ ((((hf x hx).sub_const (f a)).sub
      (((hasDerivWithinAt_id x _).sub_const a).smul (hf' x hx))).add
        ((hq x).smul (hf'' x hx))).congr_deriv (by simp only [id, one_smul]; abel))
    fun x hx ↦ by
      rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      gcongr
      · exact sub_nonneg.2 hx.1
      · exact hx.2
  simpa using h

private theorem hasDerivWithinAt_mono {f f' : ℝ → E} {s t : Set ℝ} (hst : s ⊆ t)
    (hf : ∀ x ∈ t, HasDerivWithinAt f (f' x) t x) :
    ∀ x ∈ s, HasDerivWithinAt f (f' x) s x :=
  fun x hx ↦ (hf x (hst hx)).mono hst

/-- **The midpoint rule.** If `f`, `f'` and `f''` have derivatives `f'`, `f''` and `f'''`
within `[a, b]` at every point of `[a, b]`, then the increment of `f` over `[a, b]`
satisfies the midpoint-rule bound
`‖f b - f a - (b - a) f'((a + b) / 2)‖ ≤ ((b - a)² / 8) ∫ₐᵇ ‖f'''‖`. -/
theorem eNorm_sub_sub_smul_add_div_two_le_mul_lintegral {f f' f'' f''' : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivWithinAt f'' (f''' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' ((a + b) / 2)‖ₑ ≤
      ENNReal.ofReal ((b - a) ^ 2 / 8) * ∫⁻ x in Icc a b, ‖f''' x‖ₑ := by
  have ham : a ≤ (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 ≤ b := by linarith
  set m := (a + b) / 2
  have hL := eNorm_taylor_two_right_le_mul_lintegral ham
    (hasDerivWithinAt_mono (Icc_subset_Icc_right hmb) hf)
    (hasDerivWithinAt_mono (Icc_subset_Icc_right hmb) hf')
    (hasDerivWithinAt_mono (Icc_subset_Icc_right hmb) hf'')
  have hR := eNorm_taylor_two_left_le_mul_lintegral hmb
    (hasDerivWithinAt_mono (Icc_subset_Icc_left ham) hf)
    (hasDerivWithinAt_mono (Icc_subset_Icc_left ham) hf')
    (hasDerivWithinAt_mono (Icc_subset_Icc_left ham) hf'')
  -- The midpoint `m` splits `[a, b]` into two halves of length `(b - a) / 2`.
  have hbm : b - m = m - a := by ring
  have hba : b - a = (m - a) + (m - a) := by ring
  have hbm_sq : (b - m) ^ 2 / 2 = (b - a) ^ 2 / 8 := by ring
  have hma_sq : (m - a) ^ 2 / 2 = (b - a) ^ 2 / 8 := by ring
  calc ‖f b - f a - (b - a) • f' m‖ₑ
      = ‖(f b - f m - (b - m) • f' m - ((b - m) ^ 2 / 2) • f'' m) +
          (f m - f a - (m - a) • f' m + ((m - a) ^ 2 / 2) • f'' m)‖ₑ := by
        congr 1
        rw [hbm, hba, add_smul]
        abel
    _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add hR hL)
    _ = _ := by
        rw [← setLIntegral_Icc_add_setLIntegral_Icc ham hmb Real.volume_singleton, hbm_sq,
          hma_sq]
        ring

/-- **The trapezoid average against the midpoint value.** If `f` has derivative `f'` and `f'`
has derivative `f''` within `[a, b]` at every point of `[a, b]`, then
`‖(f a + f b) / 2 - f ((a + b) / 2)‖ ≤ ((b - a) / 4) ∫ₐᵇ ‖f''‖`. -/
theorem eNorm_inv_two_smul_add_sub_add_div_two_le_mul_lintegral {f f' f'' : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x) :
    ‖(2⁻¹ : ℝ) • (f a + f b) - f ((a + b) / 2)‖ₑ ≤
      ENNReal.ofReal ((b - a) / 4) * ∫⁻ x in Icc a b, ‖f'' x‖ₑ := by
  have ham : a ≤ (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 ≤ b := by linarith
  set m := (a + b) / 2
  have hL := eNorm_sub_sub_smul_le_mul_lintegral ham
    (hasDerivWithinAt_mono (Icc_subset_Icc_right hmb) hf)
    (hasDerivWithinAt_mono (Icc_subset_Icc_right hmb) hf')
  have hR := eNorm_sub_sub_smul_left_le_mul_lintegral hmb
    (hasDerivWithinAt_mono (Icc_subset_Icc_left ham) hf)
    (hasDerivWithinAt_mono (Icc_subset_Icc_left ham) hf')
  -- The midpoint `m` splits `[a, b]` into two halves of length `(b - a) / 2`.
  have hma : m - a = (b - a) / 2 := by ring
  have hbm : b - m = (b - a) / 2 := by ring
  have hquarter : (b - a) / 4 = 2⁻¹ * ((b - a) / 2) := by ring
  rw [hma] at hL
  rw [hbm] at hR
  calc ‖(2⁻¹ : ℝ) • (f a + f b) - f m‖ₑ
      = ENNReal.ofReal 2⁻¹ * ‖(f b - f m - ((b - a) / 2) • f' m) -
          (f m - f a - ((b - a) / 2) • f' m)‖ₑ := by
        rw [← Real.eNorm_of_nonneg (by norm_num), ← eNorm_smul]
        congr 1
        module
    _ ≤ ENNReal.ofReal 2⁻¹ * (ENNReal.ofReal ((b - a) / 2) * (∫⁻ x in Icc m b, ‖f'' x‖ₑ) +
          ENNReal.ofReal ((b - a) / 2) * ∫⁻ x in Icc a m, ‖f'' x‖ₑ) := by
        gcongr
        exact eNorm_sub_le.trans (add_le_add hR hL)
    _ = _ := by
        rw [← setLIntegral_Icc_add_setLIntegral_Icc ham hmb Real.volume_singleton, hquarter,
          ENNReal.ofReal_mul (by norm_num)]
        ring

end TauCeti
