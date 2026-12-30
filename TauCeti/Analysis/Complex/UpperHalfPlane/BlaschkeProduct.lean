/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Calculus.LogDerivUniformlyOn
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.InfiniteProd
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

/-!
# Blaschke products of the upper half-plane

For `λ` in the upper half-plane `ℂ₊` consider the Blaschke factor `(z - λ) / (z - conj λ)`. Away
from `conj λ`, it is holomorphic and vanishes exactly at `λ`. It has modulus less than `1` on `ℂ₊`
and modulus `1` on `ℝ`. We multiply it by the unimodular constant `ε_λ = |λ² + 1| / (λ² + 1)` (and
`ε_i = 1`), which makes its value at `i` nonnegative (`TauCeti.upperHalfPlaneBlaschkeFactor`,
`TauCeti.upperHalfPlaneBlaschkeFactor_I`).

For a family `a` of points of `ℂ₊` satisfying the **Blaschke condition**
`∑ Im aᵢ / (1 + |aᵢ|²) < ∞`, the product `B` of these factors
(`TauCeti.upperHalfPlaneBlaschkeProduct`) converges locally uniformly on the complement of the
closure of the points `conj aᵢ`, by the bound
`TauCeti.norm_one_sub_upperHalfPlaneBlaschkeFactor_le`. The complement contains `ℂ₊`
(`TauCeti.notMem_closure_range_conj_of_im_nonneg`), and it contains all of `ℝ` when the `aᵢ` have
no real accumulation point.

## Main results

* `TauCeti.one_sub_norm_sq_upperHalfPlaneBlaschkeFactor`:
  `1 - |b_l(z)|² = 4 Im z Im l / |z - conj l|²` for the factor `b_l` with zero `l`.
* `TauCeti.im_div_le_mul_one_sub_norm_upperHalfPlaneBlaschkeFactor`: the reverse estimate, which
  bounds `Im l / (1 + |l|²)` by a multiple of `1 - |b_l(z)|`.
* `TauCeti.hasProdLocallyUniformlyOn_upperHalfPlaneBlaschkeProduct`: the finite products converge
  to `B` locally uniformly off the closure of the points `conj aᵢ`.
* `TauCeti.differentiableOn_upperHalfPlaneBlaschkeProduct`,
  `TauCeti.analyticAt_upperHalfPlaneBlaschkeProduct`: `B` is holomorphic off the closure of the
  points `conj aᵢ`.
* `TauCeti.analyticOrderAt_upperHalfPlaneBlaschkeProduct`: the order of `B` at a point `z` off
  the closure of the points `conj aᵢ`, in particular at any `z` in `ℂ₊`, is the number of indices
  with `aᵢ = z`.
* `TauCeti.upperHalfPlaneBlaschkeProduct_eq_zero_iff`: off the closure of the points `conj aᵢ`,
  `B` vanishes exactly at the points `aᵢ`.
* `TauCeti.norm_upperHalfPlaneBlaschkeProduct_le_one`,
  `TauCeti.norm_upperHalfPlaneBlaschkeProduct_ofReal`: `|B| ≤ 1` on the closed upper
  half-plane, and `|B| = 1` on `ℝ`.
* `TauCeti.upperHalfPlaneBlaschkeProduct_I`: the value of `B` at `i` is the nonnegative number
  `∏ |aᵢ - i| / |aᵢ + i|`.
* `TauCeti.hasSum_logDeriv_upperHalfPlaneBlaschkeProduct`: off the zeros and the closure of the
  points `conj aᵢ`, `B'(z) / B(z) = ∑ (1 / (z - aᵢ) - 1 / (z - conj aᵢ))`.
* `TauCeti.logDeriv_upperHalfPlaneBlaschkeProduct_ofReal`: at a real point `x` that is not an
  accumulation point of the `aᵢ`,
  `B'(x) / B(x) = i ∑ 2 Im aᵢ / |x - aᵢ|²`. The series converges
  (`TauCeti.hasSum_im_logDeriv_upperHalfPlaneBlaschkeProduct_ofReal`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace TauCeti

/-! ### Blaschke factors -/

/-- The normalized **Blaschke factor** of the upper half-plane with zero `l`: the function
`(z - l) / (z - conj l)` multiplied by `|l² + 1| / (l² + 1)`, or by `1` if `l = i`. The constant
makes the value at `i` nonnegative. -/
noncomputable def upperHalfPlaneBlaschkeFactor (l z : ℂ) : ℂ :=
  (if l = I then 1 else ‖l ^ 2 + 1‖ / (l ^ 2 + 1)) * ((z - l) / (z - conj l))

variable {l z : ℂ}

/-- The defining formula of the normalized Blaschke factor. -/
theorem upperHalfPlaneBlaschkeFactor_def (l z : ℂ) : upperHalfPlaneBlaschkeFactor l z =
    (if l = I then 1 else ‖l ^ 2 + 1‖ / (l ^ 2 + 1)) * ((z - l) / (z - conj l)) := (rfl)

/-- A Blaschke factor vanishes at `l`. -/
@[simp]
theorem upperHalfPlaneBlaschkeFactor_self (l : ℂ) : upperHalfPlaneBlaschkeFactor l l = 0 := by
  simp [upperHalfPlaneBlaschkeFactor_def]

/-- The normalizing constant has modulus `1`. -/
private theorem norm_blaschkeUnit (hl : 0 < l.im) :
    ‖(if l = I then 1 else ‖l ^ 2 + 1‖ / (l ^ 2 + 1) : ℂ)‖ = 1 := by
  split_ifs with h
  · exact norm_one
  · have h0 : l ^ 2 + 1 ≠ 0 := by
      rw [show l ^ 2 + 1 = (l - I) * (l + I) by linear_combination I_sq]
      exact mul_ne_zero (sub_ne_zero.2 h) (add_I_ne_zero_of_im_nonneg hl.le)
    rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]

/-- The modulus of a Blaschke factor does not see the normalizing constant. -/
theorem norm_upperHalfPlaneBlaschkeFactor (hl : 0 < l.im) (z : ℂ) :
    ‖upperHalfPlaneBlaschkeFactor l z‖ = ‖z - l‖ / ‖z - conj l‖ := by
  rw [upperHalfPlaneBlaschkeFactor_def, norm_mul, norm_blaschkeUnit hl, one_mul, norm_div]

/-- The defect of a Blaschke factor from modulus `1`:
`1 - |b_l(z)|² = 4 Im z Im l / |z - conj l|²`. -/
theorem one_sub_norm_sq_upperHalfPlaneBlaschkeFactor (hl : 0 < l.im) (hz : z ≠ conj l) :
    1 - ‖upperHalfPlaneBlaschkeFactor l z‖ ^ 2 = 4 * z.im * l.im / ‖z - conj l‖ ^ 2 := by
  rw [norm_upperHalfPlaneBlaschkeFactor hl, div_pow,
    one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))), norm_sub_conj_sq,
    add_sub_cancel_left]

/-- A Blaschke factor has modulus `1` on the real line. -/
@[simp]
theorem norm_upperHalfPlaneBlaschkeFactor_ofReal (hl : 0 < l.im) (x : ℝ) :
    ‖upperHalfPlaneBlaschkeFactor l x‖ = 1 := by
  rw [norm_upperHalfPlaneBlaschkeFactor hl, ← norm_div]
  exact norm_sub_div_sub_conj_of_im_eq_zero (ofReal_im x) hl.ne'

/-- A Blaschke factor has modulus less than `1` on the upper half-plane. -/
theorem norm_upperHalfPlaneBlaschkeFactor_lt_one (hl : 0 < l.im) (hz : 0 < z.im) :
    ‖upperHalfPlaneBlaschkeFactor l z‖ < 1 := by
  rw [norm_upperHalfPlaneBlaschkeFactor hl, ← norm_div]
  simpa only [UpperHalfPlane.discCoordinate_def] using
    UpperHalfPlane.norm_discCoordinate_lt_one ⟨l, hl⟩ ⟨z, hz⟩

/-- The value of a normalized Blaschke factor at `i` is the nonnegative number
`|l - i| / |l + i|`. -/
theorem upperHalfPlaneBlaschkeFactor_I (hl : 0 < l.im) :
    upperHalfPlaneBlaschkeFactor l I = (‖l - I‖ / ‖l + I‖ : ℝ) := by
  rw [upperHalfPlaneBlaschkeFactor_def]
  split_ifs with h
  · simp [h]
  · have h1 := add_I_ne_zero_of_im_nonneg hl.le
    have h2 : l - I ≠ 0 := sub_ne_zero.2 h
    have h3 : I - conj l = -conj (l + I) := by simp [sub_eq_add_neg]
    have h4 : conj (l + I) ≠ 0 := (map_ne_zero _).2 h1
    have h5 : (‖l + I‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h1
    have h7 : (‖l - I‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h2
    have h6 : (‖l + I‖ : ℂ) * ‖l + I‖ = (l + I) * conj (l + I) := by rw [mul_conj', sq]
    rw [show l ^ 2 + 1 = (l - I) * (l + I) by linear_combination I_sq, h3, norm_mul,
      ← neg_sub l I]
    push_cast
    field_simp
    linear_combination h6

/-- A Blaschke factor is holomorphic off its pole `conj l`. -/
theorem differentiableAt_upperHalfPlaneBlaschkeFactor (hz : z ≠ conj l) :
    DifferentiableAt ℂ (upperHalfPlaneBlaschkeFactor l) z := by
  have h : z - conj l ≠ 0 := sub_ne_zero.2 hz
  simp only [funext (upperHalfPlaneBlaschkeFactor_def l)]
  fun_prop (disch := exact h)

/-- A Blaschke factor is analytic off its pole `conj l`. -/
theorem analyticAt_upperHalfPlaneBlaschkeFactor (hz : z ≠ conj l) :
    AnalyticAt ℂ (upperHalfPlaneBlaschkeFactor l) z :=
  DifferentiableOn.analyticAt (s := {conj l}ᶜ)
    (fun _ hw ↦ (differentiableAt_upperHalfPlaneBlaschkeFactor hw).differentiableWithinAt)
    (isOpen_compl_singleton.mem_nhds hz)

/-- A Blaschke factor vanishes, off its pole, exactly at `l`. -/
theorem upperHalfPlaneBlaschkeFactor_eq_zero_iff (hl : 0 < l.im) (hz : z ≠ conj l) :
    upperHalfPlaneBlaschkeFactor l z = 0 ↔ z = l := by
  rw [← norm_eq_zero, norm_upperHalfPlaneBlaschkeFactor hl, div_eq_zero_iff,
    or_iff_left (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)), norm_eq_zero, sub_eq_zero]

/-- The zero of a Blaschke factor is simple. -/
theorem analyticOrderAt_upperHalfPlaneBlaschkeFactor (hl : 0 < l.im) (hz : z ≠ conj l) :
    analyticOrderAt (upperHalfPlaneBlaschkeFactor l) z = if l = z then 1 else 0 := by
  have ha := analyticAt_upperHalfPlaneBlaschkeFactor hz
  split_ifs with h
  · subst h
    have hu : (if l = I then 1 else ‖l ^ 2 + 1‖ / (l ^ 2 + 1) : ℂ) ≠ 0 :=
      norm_ne_zero_iff.1 (by rw [norm_blaschkeUnit hl]; exact one_ne_zero)
    have hd : l - conj l ≠ 0 := sub_ne_zero.2 hz
    refine (ha.analyticOrderAt_eq_natCast (n := 1)).2
      ⟨fun w ↦ (if l = I then 1 else ‖l ^ 2 + 1‖ / (l ^ 2 + 1)) * (w - conj l)⁻¹, ?_, ?_, ?_⟩
    · fun_prop (disch := exact hd)
    · exact mul_ne_zero hu (inv_ne_zero hd)
    · refine .of_forall fun w ↦ ?_
      rw [upperHalfPlaneBlaschkeFactor_def, pow_one, smul_eq_mul]
      ring
  · exact ha.analyticOrderAt_eq_zero.2 fun h0 ↦
      h ((upperHalfPlaneBlaschkeFactor_eq_zero_iff hl hz).1 h0).symm

/-- The logarithmic derivative of a Blaschke factor, off its zero `l` and its pole `conj l`, is
`1 / (z - l) - 1 / (z - conj l)`. -/
theorem logDeriv_upperHalfPlaneBlaschkeFactor (hl : 0 < l.im) (hz : z ≠ l) (hz' : z ≠ conj l) :
    logDeriv (upperHalfPlaneBlaschkeFactor l) z = (z - l)⁻¹ - (z - conj l)⁻¹ := by
  have hu : (if l = I then 1 else ‖l ^ 2 + 1‖ / (l ^ 2 + 1) : ℂ) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_blaschkeUnit hl]; exact one_ne_zero)
  have hd : logDeriv (fun w : ℂ ↦ (w - l) / (w - conj l)) z =
      logDeriv (fun w ↦ w - l) z - logDeriv (fun w ↦ w - conj l) z :=
    logDeriv_div z (sub_ne_zero.2 hz) (sub_ne_zero.2 hz') (by fun_prop) (by fun_prop)
  rw [funext (upperHalfPlaneBlaschkeFactor_def l), logDeriv_const_mul _ _ hu, hd]
  simp [logDeriv_apply]

/-- The logarithmic derivative of a Blaschke factor at a real point `x` is
`2 i Im l / |x - l|²`. -/
theorem logDeriv_upperHalfPlaneBlaschkeFactor_ofReal (hl : 0 < l.im) (x : ℝ) :
    logDeriv (upperHalfPlaneBlaschkeFactor l) x = (2 * l.im / ‖(x : ℂ) - l‖ ^ 2 : ℝ) * I := by
  have h1 : (x : ℂ) - conj l ≠ 0 := sub_conj_ne_zero_of_im_nonneg (by simp) hl
  have h2 : (x : ℂ) - l ≠ 0 := fun h ↦ h1 (by simpa using congrArg conj h)
  have h3 : ((‖(x : ℂ) - l‖ : ℂ)) ^ 2 = (x - l) * (x - conj l) := by
    rw [← mul_conj']
    simp
  have h4 : l - conj l = 2 * l.im * I := by rw [sub_conj]; push_cast; ring
  rw [logDeriv_upperHalfPlaneBlaschkeFactor hl (sub_ne_zero.1 h2) (sub_ne_zero.1 h1)]
  push_cast
  rw [h3]
  field_simp
  linear_combination h4

/-- The distance of a normalized Blaschke factor from `1` at the point `i`. -/
private theorem norm_one_sub_blaschkeFactor_I_le (hl : 0 < l.im) :
    ‖1 - upperHalfPlaneBlaschkeFactor l I‖ ≤ 4 * (l.im / ‖l + I‖ ^ 2) := by
  have h1 : ‖upperHalfPlaneBlaschkeFactor l I‖ ≤ 1 :=
    (norm_upperHalfPlaneBlaschkeFactor_lt_one hl (by simp)).le
  have hI : upperHalfPlaneBlaschkeFactor l I = (‖upperHalfPlaneBlaschkeFactor l I‖ : ℂ) := by
    rw [upperHalfPlaneBlaschkeFactor_I hl, norm_real, Real.norm_of_nonneg (by positivity)]
  have h := one_sub_norm_sq_upperHalfPlaneBlaschkeFactor (z := I) hl
    (sub_ne_zero.1 (sub_conj_ne_zero_of_im_nonneg (by simp) hl))
  rw [norm_I_sub_conj, I_im, mul_one] at h
  calc ‖1 - upperHalfPlaneBlaschkeFactor l I‖
      = 1 - ‖upperHalfPlaneBlaschkeFactor l I‖ := by
        conv_lhs => rw [hI]
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.2 h1)]
    _ ≤ 1 - ‖upperHalfPlaneBlaschkeFactor l I‖ ^ 2 :=
        sub_le_sub_left (pow_le_of_le_one (norm_nonneg _) h1 two_ne_zero) 1
    _ = 4 * (l.im / ‖l + I‖ ^ 2) := by rw [h, mul_div_assoc]

/-- The variation of a Blaschke factor between `i` and `z`. -/
private theorem norm_blaschkeFactor_I_sub_le (hl : 0 < l.im) {δ r : ℝ} (hδ : 0 < δ)
    (hz : δ ≤ ‖z - conj l‖) (hr : ‖z - I‖ ≤ r) :
    ‖upperHalfPlaneBlaschkeFactor l I - upperHalfPlaneBlaschkeFactor l z‖ ≤
      2 * r * (1 + r / δ) * (l.im / ‖l + I‖ ^ 2) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have h1 := add_I_ne_zero_of_im_nonneg hl.le
  have hz0 : 0 < ‖z - conj l‖ := hδ.trans_le hz
  have hz1 : z - conj l ≠ 0 := norm_pos_iff.1 hz0
  have hI1 : I - conj l ≠ 0 := sub_conj_ne_zero_of_im_nonneg (by simp) hl
  have hid : (I - l) / (I - conj l) - (z - l) / (z - conj l) =
      2 * l.im * I * (I - z) / ((I - conj l) * (z - conj l)) := by
    have h4 : l - conj l = 2 * l.im * I := by rw [sub_conj]; push_cast; ring
    rw [div_sub_div _ _ hI1 hz1, ← h4]
    ring
  have hratio : ‖l + I‖ / ‖z - conj l‖ ≤ 1 + r / δ := by
    have h5 : ‖l + I‖ ≤ r + ‖z - conj l‖ := by
      calc ‖l + I‖ = ‖(z - conj l) - (z - I)‖ := by rw [← norm_I_sub_conj]; congr 1; ring
        _ ≤ ‖z - conj l‖ + ‖z - I‖ := norm_sub_le _ _
        _ ≤ r + ‖z - conj l‖ := by linarith
    calc ‖l + I‖ / ‖z - conj l‖ ≤ (r + ‖z - conj l‖) / ‖z - conj l‖ := by gcongr
      _ = r / ‖z - conj l‖ + 1 := by rw [add_div, div_self hz0.ne']
      _ ≤ 1 + r / δ := by rw [add_comm]; gcongr
  rw [upperHalfPlaneBlaschkeFactor_def, upperHalfPlaneBlaschkeFactor_def, ← mul_sub, norm_mul,
    norm_blaschkeUnit hl, one_mul, hid]
  calc ‖2 * l.im * I * (I - z) / ((I - conj l) * (z - conj l))‖
      = 2 * ‖z - I‖ * (‖l + I‖ / ‖z - conj l‖) * (l.im / ‖l + I‖ ^ 2) := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_I_sub_conj, norm_real,
          Real.norm_of_nonneg hl.le, norm_sub_rev I z]
        simp only [norm_ofNat]
        field_simp
    _ ≤ 2 * r * (1 + r / δ) * (l.im / ‖l + I‖ ^ 2) := by gcongr

/-- **The convergence estimate for Blaschke products**: if `z` has distance at least `δ > 0` from
the pole `conj l` and at most `r` from `i`, then the normalized Blaschke factor at `z` differs from
`1` by at most a constant, depending on `δ` and `r` only, times `Im l / (1 + |l|²)`. -/
theorem norm_one_sub_upperHalfPlaneBlaschkeFactor_le (hl : 0 < l.im) {δ r : ℝ} (hδ : 0 < δ)
    (hz : δ ≤ ‖z - conj l‖) (hr : ‖z - I‖ ≤ r) :
    ‖1 - upperHalfPlaneBlaschkeFactor l z‖ ≤
      (4 + 2 * r * (1 + r / δ)) * (l.im / (1 + ‖l‖ ^ 2)) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have hA : l.im / ‖l + I‖ ^ 2 ≤ l.im / (1 + ‖l‖ ^ 2) := by
    have h : ‖l + I‖ ^ 2 = 1 + ‖l‖ ^ 2 + 2 * l.im := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, I_re, I_im]
      ring
    exact div_le_div_of_nonneg_left hl.le (by positivity) (by linarith)
  calc ‖1 - upperHalfPlaneBlaschkeFactor l z‖
      ≤ 4 * (l.im / ‖l + I‖ ^ 2) + 2 * r * (1 + r / δ) * (l.im / ‖l + I‖ ^ 2) := by
        rw [← sub_add_sub_cancel _ (upperHalfPlaneBlaschkeFactor l I)]
        exact norm_add_le_of_le (norm_one_sub_blaschkeFactor_I_le hl)
          (norm_blaschkeFactor_I_sub_le hl hδ hz hr)
    _ = (4 + 2 * r * (1 + r / δ)) * (l.im / ‖l + I‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- **The reverse estimate**: for fixed `z` in the upper half-plane, `Im l / (1 + |l|²)` is at most
a constant times `1 - |b_l(z)|`. So the Blaschke condition for a family `(aᵢ)` follows from the
convergence of `∑ (1 - |b_{aᵢ}(z)|)` at a single `z`. -/
theorem im_div_le_mul_one_sub_norm_upperHalfPlaneBlaschkeFactor (hz : 0 < z.im) (hl : 0 < l.im) :
    l.im / (1 + ‖l‖ ^ 2) ≤
      (1 + ‖z‖) ^ 2 / z.im * (1 - ‖upperHalfPlaneBlaschkeFactor l z‖) := by
  have hd := sub_conj_ne_zero_of_im_nonneg hz.le hl
  have hd0 : 0 < ‖z - conj l‖ := norm_pos_iff.2 hd
  have h1 : 2 * z.im * l.im / ‖z - conj l‖ ^ 2 ≤ 1 - ‖upperHalfPlaneBlaschkeFactor l z‖ := by
    have h := one_sub_norm_sq_upperHalfPlaneBlaschkeFactor hl (sub_ne_zero.1 hd)
    have h' : 4 * z.im * l.im / ‖z - conj l‖ ^ 2 = 2 * (2 * z.im * l.im / ‖z - conj l‖ ^ 2) := by
      ring
    nlinarith [sq_nonneg (1 - ‖upperHalfPlaneBlaschkeFactor l z‖)]
  have h2 : ‖z - conj l‖ ^ 2 ≤ 2 * (1 + ‖z‖) ^ 2 * (1 + ‖l‖ ^ 2) := by
    have h3 : ‖z - conj l‖ ≤ ‖z‖ + ‖l‖ := (norm_sub_le _ _).trans_eq (by simp)
    have h4 : ‖z - conj l‖ ^ 2 ≤ (‖z‖ + ‖l‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖z‖ - ‖l‖), norm_nonneg z, norm_nonneg l,
      mul_nonneg (norm_nonneg z) (sq_nonneg ‖l‖), mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖l‖)]
  calc l.im / (1 + ‖l‖ ^ 2)
      = (1 + ‖z‖) ^ 2 / z.im *
          (2 * z.im * l.im / (2 * (1 + ‖z‖) ^ 2 * (1 + ‖l‖ ^ 2))) := by
        have : 0 < 1 + ‖z‖ := by positivity
        field_simp
    _ ≤ (1 + ‖z‖) ^ 2 / z.im * (2 * z.im * l.im / ‖z - conj l‖ ^ 2) := by gcongr
    _ ≤ _ := by gcongr

/-! ### Blaschke products -/

variable {ι : Type*} {a : ι → ℂ}

/-- The **Blaschke product** of the upper half-plane with zeros `aᵢ`, in which each factor is
normalized to be nonnegative at `i`. It converges off the closure of the points `conj aᵢ` when the
`aᵢ` satisfy the Blaschke condition `∑ Im aᵢ / (1 + |aᵢ|²) < ∞`. -/
noncomputable def upperHalfPlaneBlaschkeProduct (a : ι → ℂ) (z : ℂ) : ℂ :=
  ∏' i, upperHalfPlaneBlaschkeFactor (a i) z

/-- The defining formula of a Blaschke product. -/
theorem upperHalfPlaneBlaschkeProduct_def (a : ι → ℂ) (z : ℂ) :
    upperHalfPlaneBlaschkeProduct a z = ∏' i, upperHalfPlaneBlaschkeFactor (a i) z := (rfl)

/-- The Blaschke product of an empty family is `1`. -/
@[simp]
theorem upperHalfPlaneBlaschkeProduct_of_isEmpty [IsEmpty ι] (a : ι → ℂ) :
    upperHalfPlaneBlaschkeProduct a = 1 := by
  ext z
  simp [upperHalfPlaneBlaschkeProduct_def]

/-- **The normalization of a Blaschke product**: its value at `i` is the nonnegative number
`∏ |aᵢ - i| / |aᵢ + i|`. No Blaschke condition is needed: where the products diverge, both sides
are `1` by convention. -/
theorem upperHalfPlaneBlaschkeProduct_I (ha : ∀ i, 0 < (a i).im) :
    upperHalfPlaneBlaschkeProduct a I = (∏' i, ‖a i - I‖ / ‖a i + I‖ : ℝ) := by
  rw [upperHalfPlaneBlaschkeProduct_def,
    tprod_congr fun i ↦ upperHalfPlaneBlaschkeFactor_I (ha i)]
  simpa only [ofRealHom_eq_coe] using
    (isometry_ofReal.isClosedEmbedding.map_tprod _ (g := ofRealHom)).symm

/-- The value of a Blaschke product at `i` is real. -/
theorem upperHalfPlaneBlaschkeProduct_I_im (ha : ∀ i, 0 < (a i).im) :
    (upperHalfPlaneBlaschkeProduct a I).im = 0 := by
  rw [upperHalfPlaneBlaschkeProduct_I ha, ofReal_im]

/-- The value of a Blaschke product at `i` is nonnegative. -/
theorem upperHalfPlaneBlaschkeProduct_I_re_nonneg (ha : ∀ i, 0 < (a i).im) :
    0 ≤ (upperHalfPlaneBlaschkeProduct a I).re := by
  rw [upperHalfPlaneBlaschkeProduct_I ha, ofReal_re]
  exact tprod_nonneg fun i ↦ by positivity

/-- A Blaschke product is bounded by `1` on the closed upper half-plane. No Blaschke condition is
needed: where the product diverges, its value is `1` by convention. -/
theorem norm_upperHalfPlaneBlaschkeProduct_le_one (ha : ∀ i, 0 < (a i).im) (hz : 0 ≤ z.im) :
    ‖upperHalfPlaneBlaschkeProduct a z‖ ≤ 1 := by
  rw [upperHalfPlaneBlaschkeProduct_def]
  by_cases hm : Multipliable fun i ↦ upperHalfPlaneBlaschkeFactor (a i) z
  · refine le_of_tendsto hm.hasProd.norm (.of_forall fun s ↦
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_)
    rw [norm_upperHalfPlaneBlaschkeFactor (ha i), ← norm_div]
    exact norm_sub_div_sub_conj_le_one hz (ha i).le
  · rw [tprod_eq_one_of_not_multipliable hm, norm_one]

/-- **A Blaschke product has modulus `1` on the real line.** No Blaschke condition is needed: where
the product diverges, its value is `1` by convention. -/
@[simp]
theorem norm_upperHalfPlaneBlaschkeProduct_ofReal (ha : ∀ i, 0 < (a i).im) (x : ℝ) :
    ‖upperHalfPlaneBlaschkeProduct a x‖ = 1 := by
  rw [upperHalfPlaneBlaschkeProduct_def]
  by_cases hm : Multipliable fun i ↦ upperHalfPlaneBlaschkeFactor (a i) x
  · rw [hm.norm_tprod, tprod_congr fun i ↦ norm_upperHalfPlaneBlaschkeFactor_ofReal (ha i) x,
      tprod_one]
  · rw [tprod_eq_one_of_not_multipliable hm, norm_one]

section Convergence

variable (ha : ∀ i, 0 < (a i).im) (hs : Summable fun i ↦ (a i).im / (1 + ‖a i‖ ^ 2))

include ha hs

/-- The Blaschke factors of a family satisfying the Blaschke condition converge to `1`, summably
and uniformly on compact sets off the closure of the poles. -/
private theorem summableUniformlyOn_norm_factor_sub_one {K : Set ℂ}
    (hK : K ⊆ (closure (range fun i ↦ conj (a i)))ᶜ) (hKc : IsCompact K) :
    SummableUniformlyOn (fun i z ↦ ‖upperHalfPlaneBlaschkeFactor (a i) z - 1‖) K := by
  obtain ⟨δ, hδ, hd⟩ := (disjoint_left.2 fun z hz ↦ hK hz :
    Disjoint K (closure (range fun i ↦ conj (a i)))).exists_thickenings hKc isClosed_closure
  obtain ⟨r, hr⟩ := hKc.exists_bound_of_continuousOn (f := fun z ↦ z - I) (by fun_prop)
  refine (HasSumUniformlyOn.of_norm_le_summable
    (hs.mul_left (4 + 2 * r * (1 + r / δ))) fun i z hz ↦ ?_).summableUniformlyOn
  rw [norm_norm, norm_sub_rev]
  refine norm_one_sub_upperHalfPlaneBlaschkeFactor_le (ha i) hδ ?_ (hr z hz)
  by_contra! h
  refine disjoint_left.1 hd (self_subset_thickening hδ K hz) (mem_thickening_iff.2
    ⟨conj (a i), subset_closure (mem_range_self i), by rwa [dist_eq_norm]⟩)

omit ha hs in
/-- The holomorphy of the factors, in the form used for infinite products. -/
private theorem differentiableOn_factor_sub_one (i : ι) :
    DifferentiableOn ℂ (fun z ↦ upperHalfPlaneBlaschkeFactor (a i) z - 1)
      (closure (range fun i ↦ conj (a i)))ᶜ := fun _ hz ↦
  ((differentiableAt_upperHalfPlaneBlaschkeFactor fun h ↦
    hz (subset_closure ⟨i, h.symm⟩)).sub_const 1).differentiableWithinAt

/-- **Locally uniform convergence of a Blaschke product** off the closure of its poles, in
particular on the upper half-plane. -/
theorem hasProdLocallyUniformlyOn_upperHalfPlaneBlaschkeProduct :
    HasProdLocallyUniformlyOn (fun i z ↦ upperHalfPlaneBlaschkeFactor (a i) z)
      (upperHalfPlaneBlaschkeProduct a) (closure (range fun i ↦ conj (a i)))ᶜ := by
  simpa [funext (upperHalfPlaneBlaschkeProduct_def a)] using
    hasProdLocallyUniformlyOn_one_add_of_forall_isCompact isClosed_closure.isOpen_compl
      (fun _ ↦ summableUniformlyOn_norm_factor_sub_one ha hs)
      fun i ↦ (differentiableOn_factor_sub_one i).continuousOn

/-- **Convergence of a Blaschke product** off the closure of its poles. -/
theorem hasProd_upperHalfPlaneBlaschkeProduct (hz : z ∉ closure (range fun i ↦ conj (a i))) :
    HasProd (fun i ↦ upperHalfPlaneBlaschkeFactor (a i) z) (upperHalfPlaneBlaschkeProduct a z) :=
  (hasProdLocallyUniformlyOn_upperHalfPlaneBlaschkeProduct ha hs).hasProd hz

/-- **A Blaschke product is holomorphic** off the closure of its poles, in particular on the upper
half-plane. -/
theorem differentiableOn_upperHalfPlaneBlaschkeProduct :
    DifferentiableOn ℂ (upperHalfPlaneBlaschkeProduct a)
      (closure (range fun i ↦ conj (a i)))ᶜ := by
  simpa [funext (upperHalfPlaneBlaschkeProduct_def a)] using
    differentiableOn_tprod_one_add isClosed_closure.isOpen_compl
      differentiableOn_factor_sub_one
      fun _ ↦ summableUniformlyOn_norm_factor_sub_one ha hs

/-- A Blaschke product is analytic at each point off the closure of its poles. -/
theorem analyticAt_upperHalfPlaneBlaschkeProduct
    (hz : z ∉ closure (range fun i ↦ conj (a i))) :
    AnalyticAt ℂ (upperHalfPlaneBlaschkeProduct a) z :=
  (differentiableOn_upperHalfPlaneBlaschkeProduct ha hs).analyticAt
    (isClosed_closure.isOpen_compl.mem_nhds hz)

/-- **The zeros of a Blaschke product**: its order at `z`, off the closure of the poles, is the
number of indices `i` with `aᵢ = z`. -/
theorem analyticOrderAt_upperHalfPlaneBlaschkeProduct
    (hz : z ∉ closure (range fun i ↦ conj (a i))) :
    analyticOrderAt (upperHalfPlaneBlaschkeProduct a) z = {i | a i = z}.encard := by
  have h := analyticOrderAt_tprod_one_add isClosed_closure.isOpen_compl
    differentiableOn_factor_sub_one
    (fun _ ↦ summableUniformlyOn_norm_factor_sub_one ha hs) hz
  simp only [add_sub_cancel] at h
  have hord (i : ι) : analyticOrderAt (fun w ↦ upperHalfPlaneBlaschkeFactor (a i) w) z =
      if a i = z then 1 else 0 :=
    analyticOrderAt_upperHalfPlaneBlaschkeFactor (ha i) fun h ↦ hz (subset_closure ⟨i, h.symm⟩)
  have hfin : {i | a i = z}.Finite := by
    refine (finite_analyticOrderAt_one_add_ne_zero isClosed_closure.isOpen_compl
      differentiableOn_factor_sub_one
      (fun _ ↦ summableUniformlyOn_norm_factor_sub_one ha hs) hz).subset fun i hi ↦ ?_
    simp only [add_sub_cancel, mem_ofPred_eq] at hi ⊢
    rw [hord i, ite_eq_left hi]
    exact one_ne_zero
  rw [funext (upperHalfPlaneBlaschkeProduct_def a), h, tsum_congr hord,
    tsum_eq_sum (s := hfin.toFinset) fun i hi ↦ by simpa using hi,
    hfin.encard_eq_coe_toFinset_card, Finset.sum_congr rfl fun i hi ↦
      ite_eq_left (by simpa using hi)]
  simp

/-- A Blaschke product vanishes, off the closure of its poles, exactly at the points `aᵢ`. -/
theorem upperHalfPlaneBlaschkeProduct_eq_zero_iff
    (hz : z ∉ closure (range fun i ↦ conj (a i))) :
    upperHalfPlaneBlaschkeProduct a z = 0 ↔ ∃ i, a i = z := by
  rw [← not_iff_not, ← ne_eq,
    ← (analyticAt_upperHalfPlaneBlaschkeProduct ha hs hz).analyticOrderAt_eq_zero,
    analyticOrderAt_upperHalfPlaneBlaschkeProduct ha hs hz, encard_eq_zero,
    eq_empty_iff_forall_notMem, not_exists]
  simp only [mem_ofPred_eq]

/-- **The logarithmic derivative of a Blaschke product**: at each `z` off the closure of the poles
that is not one of the zeros `aᵢ`, the series `∑ (1 / (z - aᵢ) - 1 / (z - conj aᵢ))` converges to
`B'(z) / B(z)`. -/
theorem hasSum_logDeriv_upperHalfPlaneBlaschkeProduct
    (hz : z ∉ closure (range fun i ↦ conj (a i))) (hz' : ∀ i, a i ≠ z) :
    HasSum (fun i ↦ (z - a i)⁻¹ - (z - conj (a i))⁻¹)
      (logDeriv (upperHalfPlaneBlaschkeProduct a) z) := by
  have hp (i : ι) : z ≠ conj (a i) := fun h ↦ hz (subset_closure ⟨i, h.symm⟩)
  refine ((hasProdLocallyUniformlyOn_upperHalfPlaneBlaschkeProduct ha hs).hasSum_logDeriv
    isClosed_closure.isOpen_compl
    (fun i ↦ by simpa using (differentiableOn_factor_sub_one i).add_const 1) hz
    (fun i ↦ (upperHalfPlaneBlaschkeFactor_eq_zero_iff (ha i) (hp i)).not.2 (hz' i).symm)
    ((upperHalfPlaneBlaschkeProduct_eq_zero_iff ha hs hz).not.2 (not_exists.2 hz'))).congr_fun
    fun i ↦ (logDeriv_upperHalfPlaneBlaschkeFactor (ha i) (hz' i).symm (hp i)).symm

/-- The logarithmic derivative of a Blaschke product at a real point off the closure of the poles
is the sum of those of its factors. -/
private theorem hasSum_logDeriv_blaschkeProduct_ofReal {x : ℝ}
    (hx : (x : ℂ) ∉ closure (range fun i ↦ conj (a i))) :
    HasSum (fun i ↦ ((2 * (a i).im / ‖(x : ℂ) - a i‖ ^ 2 : ℝ) : ℂ) * I)
      (logDeriv (upperHalfPlaneBlaschkeProduct a) x) := by
  have hx' (i : ι) : a i ≠ x := fun h ↦ (ha i).ne' (by simp [h])
  refine (hasSum_logDeriv_upperHalfPlaneBlaschkeProduct ha hs hx hx').congr_fun fun i ↦ ?_
  rw [← logDeriv_upperHalfPlaneBlaschkeFactor_ofReal (ha i),
    logDeriv_upperHalfPlaneBlaschkeFactor (ha i) (hx' i).symm
      fun h ↦ hx (subset_closure ⟨i, h.symm⟩)]

/-- **Convergence of the series for the logarithmic derivative of a Blaschke product**: at each
real `x` off the closure of the poles, the series `∑ 2 Im aᵢ / |x - aᵢ|²` converges to the imaginary
part of `B'(x) / B(x)`. -/
theorem hasSum_im_logDeriv_upperHalfPlaneBlaschkeProduct_ofReal {x : ℝ}
    (hx : (x : ℂ) ∉ closure (range fun i ↦ conj (a i))) :
    HasSum (fun i ↦ 2 * (a i).im / ‖(x : ℂ) - a i‖ ^ 2)
      (logDeriv (upperHalfPlaneBlaschkeProduct a) x).im := by
  simpa only [re_ofReal_mul, im_ofReal_mul, I_im, mul_one] using
    hasSum_im (hasSum_logDeriv_blaschkeProduct_ofReal ha hs hx)

/-- **The logarithmic derivative of a Blaschke product on the real line**:
`B'(x) / B(x) = i ∑ 2 Im aᵢ / |x - aᵢ|²` at each real `x` off the closure of the poles. -/
theorem logDeriv_upperHalfPlaneBlaschkeProduct_ofReal {x : ℝ}
    (hx : (x : ℂ) ∉ closure (range fun i ↦ conj (a i))) :
    logDeriv (upperHalfPlaneBlaschkeProduct a) x =
      (∑' i, 2 * (a i).im / ‖(x : ℂ) - a i‖ ^ 2 : ℝ) * I := by
  rw [← (hasSum_logDeriv_blaschkeProduct_ofReal ha hs hx).tsum_eq, tsum_mul_right, ofReal_tsum]

end Convergence

end TauCeti
