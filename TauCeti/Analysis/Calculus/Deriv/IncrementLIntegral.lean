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
import Mathlib.Tactic.Module
import TauCeti.Analysis.ODE.Gronwall.InnerDeriv
import TauCeti.MeasureTheory.Integral.Lebesgue.OrdConnected

/-!
# Taylor remainders bounded by lower integrals of the derivatives

If a curve `f : ℝ → E` in a real normed space has derivative `f'` and `f'` has derivative
`f''` on `[a, b]`, then

`‖f b - f a - (b - a) f'(b)‖ ≤ (b - a) ∫ₐᵇ ‖f''‖`

(`TauCeti.eNorm_sub_sub_smul_le_mul_lintegral`). This is the consistency error of a backward
difference quotient, the local truncation error of the backward Euler method. The same bound
holds with `f'(a)` in place of `f'(b)` (`TauCeti.eNorm_sub_sub_smul_left_le_mul_lintegral`).

With `m = (a + b) / 2` the midpoint of `[a, b]`, the two consistency errors of the
Crank–Nicolson method are bounded with the maxima of their Peano kernels as constants:

* the difference quotient against the midpoint derivative, if moreover `f''` has derivative
  `f'''`: `‖f b - f a - (b - a) f'(m)‖ ≤ ((b - a)² / 8) ∫ₐᵇ ‖f'''‖`
  (`TauCeti.eNorm_sub_sub_smul_add_div_two_le_mul_lintegral`);
* the trapezoidal average against the midpoint value:
  `‖(f a + f b) / 2 - f m‖ ≤ ((b - a) / 4) ∫ₐᵇ ‖f''‖`
  (`TauCeti.eNorm_inv_two_smul_add_sub_add_div_two_le_mul_lintegral`).

The bounds are in `ℝ≥0∞` with lower Lebesgue integrals, so the highest derivative need be
neither continuous, measurable nor integrable.

## Proof route

Each remainder is the increment of a Taylor curve about a point `p` of the interval, whose
derivative is a weight times the highest derivative: `f x + (p - x) f'(x)` has derivative
`(p - x) f''(x)`, and `f x + (p - x) f'(x) + ((p - x)² / 2) f''(x)` has derivative
`((p - x)² / 2) f'''(x)`. An increment is bounded by the lower integral of the norm of the
derivative (`TauCeti.enorm_sub_le_lintegral_of_hasDerivWithinAt`), and the weight by its maximum
(`TauCeti.eNorm_sub_le_mul_lintegral_of_hasDerivWithinAt_smul`). The first-order remainders
expand about an end point of `[a, b]`, and the midpoint bounds about the end points of each half
of `[a, b]`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  the proof of Theorem 1.6, (1.55)–(1.57), pp. 16–17, for the two consistency errors of the
  Crank–Nicolson method.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An increment bounded by a multiple of a lower integral.** If `φ` has derivative `φ'`
within `[a, b]` at every point of `[a, b]` and `‖φ' x‖ ≤ c g x` there, then
`‖φ b - φ a‖ ≤ c ∫ₐᵇ g`. -/
theorem eNorm_sub_le_ofReal_mul_lintegral_of_hasDerivWithinAt {φ φ' : ℝ → E} {g : ℝ → ℝ≥0∞}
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

/-- **An increment bounded by a weighted integral.** If `R` has derivative `φ x • g x` within
`[a, b]` at every point of `[a, b]` and `|φ| ≤ c` on `[a, b]`, then
`‖R b - R a‖ ≤ c ∫ₐᵇ ‖g‖`. -/
theorem eNorm_sub_le_mul_lintegral_of_hasDerivWithinAt_smul {R g : ℝ → E} {φ : ℝ → ℝ}
    {a b c : ℝ} (hab : a ≤ b) (hR : ∀ x ∈ Icc a b, HasDerivWithinAt R (φ x • g x) (Icc a b) x)
    (hφ : ∀ x ∈ Icc a b, |φ x| ≤ c) :
    ‖R b - R a‖ₑ ≤ ENNReal.ofReal c * ∫⁻ x in Icc a b, ‖g x‖ₑ := by
  refine eNorm_sub_le_ofReal_mul_lintegral_of_hasDerivWithinAt hab hR (fun x hx ↦ ?_)
  rw [eNorm_smul, Real.eNorm_eq_ofReal_abs]
  gcongr
  exact hφ x hx

/-- The first-order Taylor curve `f x + (p - x) f'(x)` about a point `p ∈ [a, b]` has increment
over `[a, b]` at most `(b - a) ∫ₐᵇ ‖f''‖`. -/
private theorem eNorm_sub_taylorOne_le {f f' f'' : ℝ → E} {a b p : ℝ} (hp : p ∈ Icc a b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x) :
    ‖(f b + (p - b) • f' b) - (f a + (p - a) • f' a)‖ₑ ≤
      ENNReal.ofReal (b - a) * ∫⁻ x in Icc a b, ‖f'' x‖ₑ := by
  refine eNorm_sub_le_mul_lintegral_of_hasDerivWithinAt_smul
    (R := fun x ↦ f x + (p - x) • f' x) (g := f'') (φ := fun x ↦ p - x) (hp.1.trans hp.2)
    (fun x hx ↦ ?_) (fun x hx ↦ abs_sub_le_iff.2 ⟨by linarith [hp.2, hx.1], by
      linarith [hp.1, hx.2]⟩)
  -- The derivative is `f' + (-f' + (p - x) f'')`.
  have hl : HasDerivWithinAt (fun y : ℝ ↦ p - y) (-1) (Icc a b) x := by
    simpa using (hasDerivWithinAt_id x (Icc a b)).const_sub p
  refine ((hf x hx).add (hl.smul (hf' x hx))).congr_deriv ?_
  simp only [neg_smul, one_smul]
  abel

/-- **The Taylor remainder at the right end point.** If `f` has derivative `f'` and `f'` has
derivative `f''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'(b)‖ ≤ (b - a) ∫ₐᵇ ‖f''‖`. -/
theorem eNorm_sub_sub_smul_le_mul_lintegral {f f' f'' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' b‖ₑ ≤ ENNReal.ofReal (b - a) * ∫⁻ x in Icc a b, ‖f'' x‖ₑ := by
  convert eNorm_sub_taylorOne_le (left_mem_Icc.2 hab) hf hf' using 2
  module

/-- **The Taylor remainder at the left end point.** If `f` has derivative `f'` and `f'` has
derivative `f''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'(a)‖ ≤ (b - a) ∫ₐᵇ ‖f''‖`. -/
theorem eNorm_sub_sub_smul_left_le_mul_lintegral {f f' f'' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' a‖ₑ ≤ ENNReal.ofReal (b - a) * ∫⁻ x in Icc a b, ‖f'' x‖ₑ := by
  convert eNorm_sub_taylorOne_le (right_mem_Icc.2 hab) hf hf' using 2
  module

/-- The second-order Taylor curve `f x + (p - x) f'(x) + ((p - x)² / 2) f''(x)` about a point
`p ∈ [a, b]` has increment over `[a, b]` at most `((b - a)² / 2) ∫ₐᵇ ‖f'''‖`. -/
private theorem eNorm_sub_taylorTwo_le {f f' f'' f''' : ℝ → E} {a b p : ℝ} (hp : p ∈ Icc a b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivWithinAt f'' (f''' x) (Icc a b) x) :
    ‖(f b + (p - b) • f' b + ((p - b) ^ 2 / 2) • f'' b) -
        (f a + (p - a) • f' a + ((p - a) ^ 2 / 2) • f'' a)‖ₑ ≤
      ENNReal.ofReal ((b - a) ^ 2 / 2) * ∫⁻ x in Icc a b, ‖f''' x‖ₑ := by
  refine eNorm_sub_le_mul_lintegral_of_hasDerivWithinAt_smul
    (R := fun x ↦ f x + (p - x) • f' x + ((p - x) ^ 2 / 2) • f'' x) (g := f''')
    (φ := fun x ↦ (p - x) ^ 2 / 2) (hp.1.trans hp.2) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · -- The derivative is `f' + (-f' + (p - x) f'') + (-(p - x) f'' + ((p - x)² / 2) f''')`.
    have hl : HasDerivWithinAt (fun y : ℝ ↦ p - y) (-1) (Icc a b) x := by
      simpa using (hasDerivWithinAt_id x (Icc a b)).const_sub p
    have hq : HasDerivWithinAt (fun y : ℝ ↦ (p - y) ^ 2 / 2) (-(p - x)) (Icc a b) x := by
      convert (hl.pow 2).div_const 2 using 1
      ring
    refine (((hf x hx).add (hl.smul (hf' x hx))).add (hq.smul (hf'' x hx))).congr_deriv ?_
    simp only [neg_smul, one_smul]
    abel
  · rw [abs_of_nonneg (by positivity)]
    have h1 : |p - x| ≤ b - a := abs_sub_le_iff.2 ⟨by linarith [hp.2, hx.1], by
      linarith [hp.1, hx.2]⟩
    have h2 : (p - x) ^ 2 ≤ (b - a) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    linarith

/-- **The second-order Taylor remainder at the left end point.** If `f`, `f'` and `f''` have
derivatives `f'`, `f''` and `f'''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'(a) - ((b - a)² / 2) f''(a)‖ ≤ ((b - a)² / 2) ∫ₐᵇ ‖f'''‖`. -/
theorem eNorm_taylor_two_left_le_mul_lintegral {f f' f'' f''' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivWithinAt f'' (f''' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' a - ((b - a) ^ 2 / 2) • f'' a‖ₑ ≤
      ENNReal.ofReal ((b - a) ^ 2 / 2) * ∫⁻ x in Icc a b, ‖f''' x‖ₑ := by
  convert eNorm_sub_taylorTwo_le (right_mem_Icc.2 hab) hf hf' hf'' using 2
  module

/-- **The second-order Taylor remainder at the right end point.** If `f`, `f'` and `f''` have
derivatives `f'`, `f''` and `f'''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'(b) + ((b - a)² / 2) f''(b)‖ ≤ ((b - a)² / 2) ∫ₐᵇ ‖f'''‖`. -/
theorem eNorm_taylor_two_right_le_mul_lintegral {f f' f'' f''' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivWithinAt f'' (f''' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' b + ((b - a) ^ 2 / 2) • f'' b‖ₑ ≤
      ENNReal.ofReal ((b - a) ^ 2 / 2) * ∫⁻ x in Icc a b, ‖f''' x‖ₑ := by
  convert eNorm_sub_taylorTwo_le (left_mem_Icc.2 hab) hf hf' hf'' using 2
  module

/-- Derivatives within `[a, b]` restrict to the two halves of `[a, b]`. -/
private theorem hasDerivWithinAt_Icc_halves {g g' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) :
    (∀ x ∈ Icc a ((a + b) / 2), HasDerivWithinAt g (g' x) (Icc a ((a + b) / 2)) x) ∧
      ∀ x ∈ Icc ((a + b) / 2) b, HasDerivWithinAt g (g' x) (Icc ((a + b) / 2) b) x := by
  have ham : a ≤ (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 ≤ b := by linarith
  exact ⟨fun x hx ↦ (hg x ⟨hx.1, hx.2.trans hmb⟩).mono (Icc_subset_Icc_right hmb),
    fun x hx ↦ (hg x ⟨ham.trans hx.1, hx.2⟩).mono (Icc_subset_Icc_left ham)⟩

/-- **The consistency error of the midpoint derivative.** If `f`, `f'` and `f''` have
derivatives `f'`, `f''` and `f'''` within `[a, b]` at every point of `[a, b]`, then
`‖f b - f a - (b - a) f'((a + b) / 2)‖ ≤ ((b - a)² / 8) ∫ₐᵇ ‖f'''‖`. -/
theorem eNorm_sub_sub_smul_add_div_two_le_mul_lintegral {f f' f'' f''' : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivWithinAt f'' (f''' x) (Icc a b) x) :
    ‖f b - f a - (b - a) • f' ((a + b) / 2)‖ₑ ≤
      ENNReal.ofReal ((b - a) ^ 2 / 8) * ∫⁻ x in Icc a b, ‖f''' x‖ₑ := by
  have ham : a ≤ (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 ≤ b := by linarith
  obtain ⟨hf₁, hf₂⟩ := hasDerivWithinAt_Icc_halves hab hf
  obtain ⟨hf'₁, hf'₂⟩ := hasDerivWithinAt_Icc_halves hab hf'
  obtain ⟨hf''₁, hf''₂⟩ := hasDerivWithinAt_Icc_halves hab hf''
  -- Expand about `a` on `[a, m]` and about `b` on `[m, b]`, where `m = (a + b) / 2`.
  have h1 := eNorm_taylor_two_right_le_mul_lintegral ham hf₁ hf'₁ hf''₁
  have h2 := eNorm_taylor_two_left_le_mul_lintegral hmb hf₂ hf'₂ hf''₂
  have e1 : ((a + b) / 2 - a) ^ 2 / 2 = (b - a) ^ 2 / 8 := by ring
  have e2 : (b - (a + b) / 2) ^ 2 / 2 = (b - a) ^ 2 / 8 := by ring
  rw [e1] at h1
  rw [e2] at h2
  refine le_trans (le_of_eq ?_) ((eNorm_add_le _ _).trans (add_le_add h1 h2)) |>.trans_eq ?_
  · congr 1
    module
  · rw [← mul_add, setLIntegral_Icc_add_setLIntegral_Icc ham hmb Real.volume_singleton]

/-- **The trapezoidal average against the midpoint value.** If `f` has derivative `f'` and `f'`
has derivative `f''` within `[a, b]` at every point of `[a, b]`, then
`‖(f a + f b) / 2 - f((a + b) / 2)‖ ≤ ((b - a) / 4) ∫ₐᵇ ‖f''‖`. -/
theorem eNorm_inv_two_smul_add_sub_add_div_two_le_mul_lintegral {f f' f'' : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x) :
    ‖(2⁻¹ : ℝ) • (f a + f b) - f ((a + b) / 2)‖ₑ ≤
      ENNReal.ofReal ((b - a) / 4) * ∫⁻ x in Icc a b, ‖f'' x‖ₑ := by
  set m := (a + b) / 2 with hm
  have ham : a ≤ m := by linarith
  have hmb : m ≤ b := by linarith
  obtain ⟨hf₁, hf₂⟩ := hasDerivWithinAt_Icc_halves hab hf
  obtain ⟨hf'₁, hf'₂⟩ := hasDerivWithinAt_Icc_halves hab hf'
  -- Expand about `m` on both halves; both have length `(b - a) / 2`.
  have h1 := eNorm_sub_sub_smul_le_mul_lintegral ham hf₁ hf'₁
  have h2 := eNorm_sub_sub_smul_left_le_mul_lintegral hmb hf₂ hf'₂
  have e1 : m - a = (b - a) / 2 := by rw [hm]; ring
  have e2 : b - m = (b - a) / 2 := by rw [hm]; ring
  rw [e1] at h1
  rw [e2] at h2
  have hc : ENNReal.ofReal 2⁻¹ * ENNReal.ofReal ((b - a) / 2) =
      ENNReal.ofReal ((b - a) / 4) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
  calc ‖(2⁻¹ : ℝ) • (f a + f b) - f m‖ₑ = ‖(2⁻¹ : ℝ) • ((f b - f m - ((b - a) / 2) • f' m) -
        (f m - f a - ((b - a) / 2) • f' m))‖ₑ := by
        congr 1
        module
    _ = ENNReal.ofReal 2⁻¹ * ‖(f b - f m - ((b - a) / 2) • f' m) -
        (f m - f a - ((b - a) / 2) • f' m)‖ₑ := by
        rw [eNorm_smul, Real.eNorm_eq_ofReal (by norm_num)]
    _ ≤ ENNReal.ofReal 2⁻¹ * (ENNReal.ofReal ((b - a) / 2) * (∫⁻ x in Icc m b, ‖f'' x‖ₑ) +
          ENNReal.ofReal ((b - a) / 2) * ∫⁻ x in Icc a m, ‖f'' x‖ₑ) := by
        gcongr
        exact eNorm_sub_le.trans (add_le_add h2 h1)
    _ = _ := by
        rw [← mul_add, ← mul_assoc, hc, add_comm,
          setLIntegral_Icc_add_setLIntegral_Icc ham hmb Real.volume_singleton]

end TauCeti
