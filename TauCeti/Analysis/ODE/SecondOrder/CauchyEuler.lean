/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Cauchy–Euler equation in normal form

On `(0, ∞)` the equation `g'' = (ν² - 1/4) / y² · g` has the solutions `y^{1/2 + ν}` and
`y^{1/2 - ν}`, and for `ν = 0` the solutions `√y` and `√y log y`. This file proves that there are no
others, for complex-valued `g` and complex `ν`.

For the real coefficient `g'' = -λ / y² · g` it then determines the solutions with
`∫^∞ |g(y)|² y⁻² dy < ∞`. For `λ ≥ 1/4` the only one is `0`: in the variable `x = log y` the
function `|g(y)|² / y` is periodic, or for `λ = 1/4` the square of the absolute value of an affine
function, and is integrable at infinity only if it vanishes. For `λ < 1/4` they are the multiples of
the smaller power `y^{1/2 - √(1/4 - λ)}`. This is the equation of the constant term at a cusp of an
eigenfunction of the hyperbolic Laplacian of eigenvalue `λ`, and `dy / y²` is the measure induced on
the heights by the hyperbolic area.

## Main results

* `TauCeti.exists_eqOn_cpow_add_cpow_of_deriv_deriv_eq`: the general solution for `ν ≠ 0`.
* `TauCeti.exists_eqOn_sqrt_add_sqrt_mul_log_of_deriv_deriv_eq`: the general solution for `ν = 0`.
* `TauCeti.eqOn_zero_of_deriv_deriv_eq_of_integrableOn`: for `λ ≥ 1/4` a solution that is
  square-integrable at infinity against `dy / y²` vanishes.
* `TauCeti.exists_eqOn_mul_rpow_of_deriv_deriv_eq_of_integrableOn`: for `λ < 1/4` such a solution is
  a multiple of `y^{1/2 - √(1/4 - λ)}`.

## References

* E. L. Ince, *Ordinary Differential Equations*, Longmans, Green and Co., 1926, Chapter VI (Euler's
  linear equation).
-/

public section

open Set Filter MeasureTheory Topology Complex

namespace TauCeti

variable {g : ℝ → ℂ} {ν : ℂ} {a lam : ℝ}

/-! ### The general solution -/

/-- Two solutions on `(0, ∞)` whose Wronskian at `1` is nonzero span the solutions `g` of an
equation written with `deriv`. -/
private theorem exists_eqOn_of_hasDerivAt {q φ φ' ψ ψ' : ℝ → ℂ}
    (hg : DifferentiableOn ℝ g (Ioi 0)) (hg' : DifferentiableOn ℝ (deriv g) (Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → deriv (deriv g) y = q y * g y)
    (hφ : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' y) y)
    (hφ' : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt φ' (q y * φ y) y)
    (hψ : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' y) y)
    (hψ' : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt ψ' (q y * ψ y) y)
    (hW : φ 1 * ψ' 1 - φ' 1 * ψ 1 ≠ 0) :
    ∃ A B : ℂ, EqOn g (fun y ↦ A * φ y + B * ψ y) (Ioi 0) := by
  have hG (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : HasDerivAt g (deriv g y) y :=
    ((hg y hy).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
  have hG' (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : HasDerivAt (deriv g) (q y * g y) y :=
    hode y hy ▸ ((hg' y hy).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
  exact exists_eqOn_of_wronskian_ne_zero isOpen_Ioi isPreconnected_Ioi hG hG' hφ hφ' hψ hψ'
    (mem_Ioi.mpr one_pos) hW

/-- The power `y^{1/2 + ν}` solves `g'' = (ν² - 1/4) / y² · g`. -/
private theorem hasDerivAt_ofReal_cpow_one_half_add (ν : ℂ) {y : ℝ} (hy : y ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (1 / 2 + ν)) ((1 / 2 + ν) * (y : ℂ) ^ (ν - 1 / 2)) y ∧
    HasDerivAt (fun x : ℝ ↦ (1 / 2 + ν) * (x : ℂ) ^ (ν - 1 / 2))
      ((ν ^ 2 - 1 / 4) / y ^ 2 * (y : ℂ) ^ (1 / 2 + ν)) y := by
  have hs : (y : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hy)
  have h (c : ℂ) : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ c) (c * (y : ℂ) ^ (c - 1)) y := by
    simpa using ((hasDerivAt_id (y : ℂ)).cpow_const (c := c) hs).comp_ofReal
  refine ⟨(h _).congr_deriv (by ring_nf), ((h _).const_mul _).congr_deriv ?_⟩
  rw [show 1 / 2 + ν = ν - 1 / 2 - 1 + (2 : ℕ) by push_cast; ring, cpow_add _ _ hy0, cpow_natCast]
  field_simp
  ring

/-- **The general solution of the Cauchy–Euler equation, distinct exponents.** For `ν ≠ 0`, every
solution of `g'' = (ν² - 1/4) / y² · g` on `(0, ∞)` is a combination of `y^{1/2 + ν}` and
`y^{1/2 - ν}`. -/
theorem exists_eqOn_cpow_add_cpow_of_deriv_deriv_eq (hν : ν ≠ 0)
    (hg : DifferentiableOn ℝ g (Ioi 0)) (hg' : DifferentiableOn ℝ (deriv g) (Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → deriv (deriv g) y = (ν ^ 2 - 1 / 4) / y ^ 2 * g y) :
    ∃ A B : ℂ, EqOn g (fun y ↦ A * (y : ℂ) ^ (1 / 2 + ν) + B * (y : ℂ) ^ (1 / 2 - ν)) (Ioi 0) := by
  refine exists_eqOn_of_hasDerivAt hg hg' hode
    (fun y hy ↦ (hasDerivAt_ofReal_cpow_one_half_add ν hy).1)
    (fun y hy ↦ (hasDerivAt_ofReal_cpow_one_half_add ν hy).2)
    (ψ' := fun y ↦ (1 / 2 - ν) * (y : ℂ) ^ (-ν - 1 / 2)) (fun y hy ↦ ?_) (fun y hy ↦ ?_) ?_
  · simpa only [← sub_eq_add_neg] using (hasDerivAt_ofReal_cpow_one_half_add (-ν) hy).1
  · simpa only [← sub_eq_add_neg, neg_sq] using (hasDerivAt_ofReal_cpow_one_half_add (-ν) hy).2
  · rw [ofReal_one, one_cpow, one_cpow, one_cpow, one_cpow]
    ring_nf
    simpa using hν

/-- **The general solution of the Cauchy–Euler equation, equal exponents.** Every solution of
`g'' = -(1/4) / y² · g` on `(0, ∞)` is a combination of `√y` and `√y log y`. -/
theorem exists_eqOn_sqrt_add_sqrt_mul_log_of_deriv_deriv_eq
    (hg : DifferentiableOn ℝ g (Ioi 0)) (hg' : DifferentiableOn ℝ (deriv g) (Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → deriv (deriv g) y = -(1 / 4) / y ^ 2 * g y) :
    ∃ A B : ℂ, EqOn g (fun y ↦ A * √y + B * (√y * Real.log y)) (Ioi 0) := by
  have hs {y : ℝ} (hy : 0 < y) : HasDerivAt Real.sqrt (√y / (2 * y)) y :=
    (Real.hasDerivAt_sqrt hy.ne').congr_deriv (by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination -2 * Real.sq_sqrt hy.le)
  have hφ' {y : ℝ} (hy : 0 < y) :
      HasDerivAt (fun x ↦ √x / (2 * x)) (-(1 / 4) / y ^ 2 * √y) y :=
    ((hs hy).fun_div ((hasDerivAt_id' y).const_mul 2) (by positivity)).congr_deriv (by
      field_simp
      ring)
  have hψ {y : ℝ} (hy : 0 < y) : HasDerivAt (fun x ↦ √x * Real.log x)
      (√y / (2 * y) * (Real.log y + 2)) y :=
    ((hs hy).fun_mul (Real.hasDerivAt_log hy.ne')).congr_deriv (by field_simp)
  have hψ' {y : ℝ} (hy : 0 < y) : HasDerivAt (fun x ↦ √x / (2 * x) * (Real.log x + 2))
      (-(1 / 4) / y ^ 2 * (√y * Real.log y)) y :=
    ((hφ' hy).fun_mul ((Real.hasDerivAt_log hy.ne').add_const 2)).congr_deriv (by
      field_simp
      ring)
  have h := exists_eqOn_of_hasDerivAt hg hg' (q := fun y ↦ -(1 / 4) / y ^ 2) hode
    (fun y hy ↦ (hs hy).ofReal_comp)
    (fun y hy ↦ (hφ' hy).ofReal_comp.congr_deriv (by push_cast; rfl))
    (fun y hy ↦ (hψ hy).ofReal_comp)
    (fun y hy ↦ (hψ' hy).ofReal_comp.congr_deriv (by push_cast; rfl))
    (by simp)
  simpa only [ofReal_mul] using h

/-! ### Solutions that are square-integrable at infinity -/

/-- In the variable `x = log y`, square-integrability at infinity against `dy / y²` of `g` with
`g(eˣ) = e^{x/2} k(x)` is square-integrability of `k` against `dx`. -/
private theorem integrableOn_norm_sq_of_comp_exp {k : ℝ → ℂ}
    (hk : ∀ x : ℝ, g (Real.exp x) = Real.exp (x / 2) * k x)
    (hint : IntegrableOn (fun y ↦ ‖g y‖ ^ 2 / y ^ 2) (Ioi a)) :
    IntegrableOn (fun x ↦ ‖k x‖ ^ 2) (Ioi (Real.log (max a 1))) := by
  have h := (integrableOn_comp_exp_Ioi (fun y ↦ ‖g y‖ ^ 2 / y ^ 2) (Real.log (max a 1))).mpr
    (by
      rw [Real.exp_log (by positivity)]
      exact hint.mono_set (Ioi_subset_Ioi (le_max_left _ _)))
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  have hx : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [smul_eq_mul, hk, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hx]
  field_simp

/-- An affine function that is square-integrable at infinity vanishes. -/
private theorem eq_zero_of_integrableOn_norm_sq_add_mul {A B : ℂ}
    (hint : IntegrableOn (fun x : ℝ ↦ ‖A + B * x‖ ^ 2) (Ioi a)) : A = 0 ∧ B = 0 := by
  by_cases hB : B = 0
  · subst hB
    refine ⟨by_contra fun hA ↦ ?_, rfl⟩
    exact MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm (ε := ‖A‖ ^ 2) (by positivity) _
      (.of_forall fun x ↦ by simp) hint
  · refine absurd hint (MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm one_pos _ ?_)
    have ht : Tendsto (fun x : ℝ ↦ ‖B‖ * x - ‖A‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (norm_pos_iff.mpr hB))
    filter_upwards [ht.eventually_ge_atTop 1, eventually_ge_atTop 0] with x hx hx0
    have h := norm_sub_le (A + B * x) A
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hx0] at h
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_le_pow₀ (by linarith)

/-- A combination of `e^{irx}` and `e^{-irx}`, `r > 0`, that is square-integrable at infinity
vanishes. -/
private theorem eq_zero_of_integrableOn_norm_sq_exp_add_exp {A B : ℂ} {r : ℝ} (hr : 0 < r)
    (hint : IntegrableOn (fun x : ℝ ↦ ‖A * cexp (r * x * I) + B * cexp (-(r * x * I))‖ ^ 2) (Ioi a))
    (x : ℝ) : A * cexp (r * x * I) + B * cexp (-(r * x * I)) = 0 := by
  have hper : Function.Periodic
      (fun x : ℝ ↦ ‖A * cexp (r * x * I) + B * cexp (-(r * x * I))‖ ^ 2) (2 * Real.pi / r) := by
    intro x
    have hx : (r : ℂ) * ((x + 2 * Real.pi / r : ℝ) : ℂ) * I = r * x * I + 2 * Real.pi * I := by
      have : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
      push_cast
      field_simp
    simp only [hx, neg_add, Complex.exp_add, Complex.exp_neg (2 * Real.pi * I),
      exp_two_pi_mul_I, inv_one, mul_one]
  simpa using congrFun (hper.eq_zero_of_integrableOn_Ioi (by positivity) (by fun_prop) hint) x

/-- **Oscillating solutions of the Cauchy–Euler equation are not square-integrable.** For
`λ ≥ 1/4`, a solution of `g'' = -λ / y² · g` on `(0, ∞)` with `∫^∞ |g(y)|² y⁻² dy < ∞` vanishes. -/
theorem eqOn_zero_of_deriv_deriv_eq_of_integrableOn (hlam : 1 / 4 ≤ lam)
    (hg : DifferentiableOn ℝ g (Ioi 0)) (hg' : DifferentiableOn ℝ (deriv g) (Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → deriv (deriv g) y = -(lam / y ^ 2) * g y)
    (hint : IntegrableOn (fun y ↦ ‖g y‖ ^ 2 / y ^ 2) (Ioi a)) : EqOn g 0 (Ioi 0) := by
  -- it suffices that `g(eˣ) = e^{x/2} k(x)` with `k = 0`
  suffices h0 : ∃ k : ℝ → ℂ, (∀ x : ℝ, g (Real.exp x) = Real.exp (x / 2) * k x) ∧ ∀ x, k x = 0 by
    obtain ⟨k, hk, hk0⟩ := h0
    intro y hy
    simpa [Real.exp_log hy, hk0] using hk (Real.log y)
  rcases hlam.eq_or_lt with rfl | hlam
  · obtain ⟨A, B, hAB⟩ := exists_eqOn_sqrt_add_sqrt_mul_log_of_deriv_deriv_eq hg hg'
      fun y hy ↦ by rw [hode y hy]; push_cast; ring
    have hk (x : ℝ) : g (Real.exp x) = Real.exp (x / 2) * (A + B * x) := by
      rw [hAB (Real.exp_pos x)]
      simp only [Real.log_exp, Real.exp_half]
      ring
    obtain ⟨rfl, rfl⟩ := eq_zero_of_integrableOn_norm_sq_add_mul
      (integrableOn_norm_sq_of_comp_exp hk hint)
    exact ⟨_, hk, by simp⟩
  · set r := √(lam - 1 / 4)
    have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hlam)
    have hr2 : (r : ℂ) ^ 2 = lam - 1 / 4 := by
      rw [← ofReal_pow, Real.sq_sqrt (sub_pos.mpr hlam).le]
      push_cast
      ring
    obtain ⟨A, B, hAB⟩ := exists_eqOn_cpow_add_cpow_of_deriv_deriv_eq (ν := r * I)
      (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') I_ne_zero) hg hg'
      fun y hy ↦ by rw [hode y hy, mul_pow, I_sq, hr2]; ring
    have hc (x : ℝ) (c : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ c = cexp (x * c) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
        ← ofReal_log (Real.exp_pos x).le, Real.log_exp]
    have hk (x : ℝ) : g (Real.exp x) =
        Real.exp (x / 2) * (A * cexp (r * x * I) + B * cexp (-(r * x * I))) := by
      rw [hAB (Real.exp_pos x)]
      simp only [hc]
      rw [ofReal_exp, mul_add (cexp _), mul_left_comm _ A, mul_left_comm _ B, ← Complex.exp_add,
        ← Complex.exp_add]
      push_cast
      ring_nf
    exact ⟨_, hk, eq_zero_of_integrableOn_norm_sq_exp_add_exp hr
      (integrableOn_norm_sq_of_comp_exp hk hint)⟩

/-- **Square-integrable solutions of the Cauchy–Euler equation with real exponents.** For
`λ < 1/4`, a solution of `g'' = -λ / y² · g` on `(0, ∞)` with `∫^∞ |g(y)|² y⁻² dy < ∞` is a multiple
of `y^{1/2 - √(1/4 - λ)}`. -/
theorem exists_eqOn_mul_rpow_of_deriv_deriv_eq_of_integrableOn (hlam : lam < 1 / 4)
    (hg : DifferentiableOn ℝ g (Ioi 0)) (hg' : DifferentiableOn ℝ (deriv g) (Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → deriv (deriv g) y = -(lam / y ^ 2) * g y)
    (hint : IntegrableOn (fun y ↦ ‖g y‖ ^ 2 / y ^ 2) (Ioi a)) :
    ∃ B : ℂ, EqOn g (fun y ↦ B * (y ^ (1 / 2 - √(1 / 4 - lam)) : ℝ)) (Ioi 0) := by
  set t := √(1 / 4 - lam)
  have ht : 0 < t := Real.sqrt_pos.mpr (sub_pos.mpr hlam)
  have ht2 : (t : ℂ) ^ 2 = 1 / 4 - lam := by
    rw [← ofReal_pow, Real.sq_sqrt (sub_pos.mpr hlam).le]
    push_cast
    ring
  obtain ⟨A, B, hAB⟩ := exists_eqOn_cpow_add_cpow_of_deriv_deriv_eq (ν := t)
    (ofReal_ne_zero.mpr ht.ne') hg hg' fun y hy ↦ by rw [hode y hy, ht2]; ring
  have hval {y : ℝ} (hy : 0 < y) :
      g y = A * (y ^ (1 / 2 + t) : ℝ) + B * (y ^ (1 / 2 - t) : ℝ) := by
    rw [hAB hy, ofReal_cpow hy.le, ofReal_cpow hy.le]
    push_cast
    rfl
  suffices hA : A = 0 from ⟨B, fun y hy ↦ by simp [hval hy, hA]⟩
  -- otherwise `y^{1/2 + t}` would be square-integrable at infinity too
  by_contra hA
  have hsq {y : ℝ} (hy : 0 < y) (c : ℝ) : (y ^ (1 / 2 + c)) ^ 2 / y ^ 2 = y ^ (2 * c - 1) := by
    rw [← Real.rpow_mul_natCast hy.le, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy]
    congr 1
    push_cast
    ring
  have hB : IntegrableOn (fun y : ℝ ↦ y ^ (2 * -t - 1)) (Ioi (max a 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
  have hbd : IntegrableOn (fun y : ℝ ↦ ‖A‖ ^ 2 * y ^ (2 * t - 1)) (Ioi (max a 1)) := by
    refine (((hint.mono_set (Ioi_subset_Ioi (le_max_left a 1))).const_mul 2).add
      (hB.const_mul (2 * ‖B‖ ^ 2))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := (by positivity : (0 : ℝ) < max a 1).trans hy
    have h1 : ‖A‖ * y ^ (1 / 2 + t) ≤ ‖g y‖ + ‖B‖ * y ^ (1 / 2 - t) := by
      have h := norm_sub_le (g y) (B * (y ^ (1 / 2 - t) : ℝ))
      rwa [hval hy0, add_sub_cancel_right, ← hval hy0, norm_mul, norm_mul, norm_real, norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← hsq hy0, ← hsq hy0,
      ← sub_eq_add_neg, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    gcongr
    nlinarith [sq_nonneg (‖g y‖ - ‖B‖ * y ^ (1 / 2 - t)),
      pow_le_pow_left₀ (by positivity) h1 2]
  have h := (integrableOn_Ioi_rpow_iff (by positivity)).mp
    ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA))) _).mp hbd)
  linarith

end TauCeti
