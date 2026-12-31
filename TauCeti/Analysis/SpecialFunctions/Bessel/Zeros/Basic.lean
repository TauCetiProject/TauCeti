/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Real.PositiveZero
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Normalized
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Real
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.ODE.Sturm
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.ContinuedFraction
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The positive zeros of the Bessel function `J_ν`

For every real order `ν`, the positive zeros of `J_ν` are simple, infinite in number, and form a
strictly increasing sequence `j_{ν,1} < j_{ν,2} < ⋯` that tends to infinity (DLMF §10.21(i)). The
`m`th one is `Real.besselJZero ν m`, counted from `m = 1`.

*Simple zeros.* If `J_ν` and `J_ν′` vanish at a point `z` of the slit plane, then so does `J_{ν+1}`.
For `z ≠ 0`, the minimal solution `n ↦ J_{ν+n}(z)` of the three-term recurrence is nonzero,
so its first two terms cannot both vanish.

*Infinitely many zeros.* Bessel's equation is `(x y′)′ + (x - ν²/x) y = 0`. It is compared with
`(x u′)′ + u/x = 0`, which is solved by `u = sin (log (x / a))` with zeros `a` and `e^π a`. The
coefficients satisfy `1/x < x - ν²/x` for `x² > ν² + 1`, so Sturm's comparison theorem gives a zero
of every real solution `y` in `(a, e^π a)` when `a² ≥ ν² + 1`.

*No accumulation at `0`.* Away from `z = 0` the zeros of `J_ν` are those of the entire function
`z ↦ E_ν(z²) = z^{-ν} J_ν(z)`, which is not identically zero, so a disc contains finitely many of
them. This includes the orders `ν < 0`, where `J_ν` itself need not be bounded near `0`.

## Main declarations

* `Complex.besselJ_add_one_ne_zero_of_eq_zero`: `J_ν` and `J_{ν+1}` have no common zero `z ≠ 0`.
* `Complex.deriv_besselJ_ne_zero_of_eq_zero`: the zeros of `J_ν` in the slit plane are simple.
* `TauCeti.deriv_besselJNormalized_ne_zero_of_eq_zero` proves simplicity for `𝔧_ν` whenever
  the complex order `ν` is not a negative integer.
* `Complex.finite_setOf_norm_le_and_besselJ_eq_zero`: a disc contains finitely many zeros of `J_ν`.
* `Real.exists_mem_Ioo_eq_zero_of_bessel_ode`, `Real.infinite_setOf_eq_zero_of_bessel_ode`: a zero
  in `(a, e^π a)`, and infinitely many positive zeros, for every real solution of Bessel's
  equation.
* `Real.besselJZero`: the `m`th positive zero `j_{ν,m}` of `J_ν`.
* `Real.besselJZero_spec`: the positive zeros of `J_ν` are simple, increasing in `m`, and all
  enumerated; with the single facts `Real.besselJZero_pos`, `Real.besselJ_besselJZero`,
  `Real.deriv_besselJ_besselJZero_ne_zero`, `Real.besselJZero_lt_besselJZero_add_one`,
  `Real.exists_eq_besselJZero`, and `Real.strictMono_besselJZero_add_one`,
  `Real.range_besselJZero_add_one`, `Real.tendsto_besselJZero_atTop`.
* `Real.besselJZero_one_half`: `j_{1/2,m} = m π`; `Real.besselJZero_neg_intCast`:
  `j_{-n,m} = j_{n,m}` for an integer `n`.

## References

* NIST *Digital Library of Mathematical Functions*, §10.21(i), <https://dlmf.nist.gov/10.21>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 7,
  Theorem 6.1, pp. 244–245.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, Theorem 9.1, p. 241.

The results are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Bessel/SturmZeros.lean` and `DLMF/Bessel/PositiveZeroSequence.lean`, with different proofs of
the simplicity and of the infinitude of the zeros.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Complex

/-- `J_ν` and `J_{ν+1}` have no common zero `z ≠ 0`, for every complex order `ν`. -/
theorem besselJ_add_one_ne_zero_of_eq_zero {ν z : ℂ} (hz : z ≠ 0) (h : besselJ ν z = 0) :
    besselJ (ν + 1) z ≠ 0 := by
  intro h₁
  have hJ := isMinimalSolution_besselJ ν hz
  exact hJ.ne_zero (hJ.isRecurrenceSolution.eq_zero_of_zero_of_one
    (by simpa using h) (by simpa using h₁))

/-- The zeros of `J_ν` in the slit plane are simple, for every complex order `ν`. -/
theorem deriv_besselJ_ne_zero_of_eq_zero {ν z : ℂ} (hz : z ∈ slitPlane) (h : besselJ ν z = 0) :
    deriv (besselJ ν) z ≠ 0 := by
  rw [deriv_besselJ ν hz, h, mul_zero, zero_sub, neg_ne_zero]
  exact besselJ_add_one_ne_zero_of_eq_zero (slitPlane_ne_zero hz) h

end Complex

namespace TauCeti

open Complex

/-- The zeros of `𝔧_ν` are simple, for every complex `ν` that is not a negative integer. -/
theorem deriv_besselJNormalized_ne_zero_of_eq_zero {ν z : ℂ} (hν : Gamma (ν + 1) ≠ 0)
    (h : besselJNormalized ν z = 0) : deriv (besselJNormalized ν) z ≠ 0 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact one_ne_zero ((besselJNormalized_zero_right hν).symm.trans h)
  have hν1 : ν + 1 ≠ 0 := fun h0 ↦ hν (by rw [h0, Gamma_zero])
  have hν2 : Gamma (ν + 1 + 1) ≠ 0 := by
    rw [Gamma_add_one _ hν1]
    exact mul_ne_zero hν1 hν
  have hJ := besselJ_add_one_ne_zero_of_eq_zero hz ((besselJNormalized_eq_zero_iff hν hz).1 h)
  rw [deriv_besselJNormalized]
  exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero hz (mul_ne_zero two_ne_zero hν1)))
    ((besselJNormalized_eq_zero_iff hν2 hz).not.2 hJ)

end TauCeti

namespace Complex

/-- A disc contains only finitely many zeros of `J_ν`, for every complex order `ν`. -/
theorem finite_setOf_norm_le_and_besselJ_eq_zero (ν : ℂ) (R : ℝ) :
    {z | ‖z‖ ≤ R ∧ besselJ ν z = 0}.Finite := by
  have hE : AnalyticOnNhd ℂ (fun z => besselJEntire ν (z ^ 2)) univ :=
    ((differentiable_besselJEntire ν).comp (differentiable_id.pow 2)).differentiableOn.analyticOnNhd
      isOpen_univ
  obtain ⟨w, hw⟩ : ∃ w : ℂ, besselJEntire ν (w ^ 2) ≠ 0 := by
    by_contra! h
    have hJ : besselJ ν = 0 := funext fun z => by simp [besselJ_eq_cpow_mul_besselJEntire, h z]
    exact deriv_besselJ_ne_zero_of_eq_zero (ν := ν) one_mem_slitPlane (by simp [hJ]) (by simp [hJ])
  refine ((hE.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ w) hw
    (isCompact_closedBall 0 R) (subset_univ _)).insert 0).subset fun z hz => ?_
  refine or_iff_not_imp_left.2 fun hz₀ => ⟨by simpa using hz.1, ?_⟩
  have hJ := hz.2
  rw [besselJ_eq_cpow_mul_besselJEntire] at hJ
  exact (mul_eq_zero.1 hJ).resolve_left (by simp [cpow_eq_zero_iff, hz₀])

open MeasureTheory in
/-- For `z ≠ 0`, the integral `∫₀¹ t |J_ν(zt)|² dt` is positive when it converges. -/
theorem integral_mul_norm_besselJ_sq_pos {ν z : ℂ} (hz : z ≠ 0)
    (hi : IntervalIntegrable (fun t : ℝ ↦ t * ‖besselJ ν (z * t)‖ ^ 2) volume 0 1) :
    0 < ∫ t in (0 : ℝ)..1, t * ‖besselJ ν (z * t)‖ ^ 2 := by
  -- The integrand vanishes at finitely many points of `(0, 1)` only.
  have hfin : {t : ℝ | t ∈ Ioo 0 1 ∧ besselJ ν (z * t) = 0}.Finite := by
    refine ((finite_setOf_norm_le_and_besselJ_eq_zero ν ‖z‖).preimage
      ((mul_right_injective₀ hz).comp ofReal_injective).injOn).subset fun t ht ↦ ⟨?_, ht.2⟩
    rw [Function.comp_apply, norm_mul, norm_real, Real.norm_of_nonneg ht.1.1.le]
    exact mul_le_of_le_one_right (norm_nonneg z) ht.1.2.le
  apply TauCeti.intervalIntegral.integral_pos_of_ae_pos (by simp [Real.volume_Ioo]) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hfin.countable.ae_notMem _] with t ht hn
  exact mul_pos ht.1 (pow_pos (norm_pos_iff.mpr fun h ↦ hn ⟨ht, h⟩) 2)

end Complex

namespace Real

/-! ### Sturm comparison for Bessel's equation -/

/-- **Sturm comparison for Bessel's equation.** Let `y` be a real solution of Bessel's equation of
order `ν` on `(0, ∞)`, written as `y′ = y'` and `y'′ = (ν²/x² - 1) y - y'/x`. If `a² ≥ ν² + 1`,
then `y` has a zero in `(a, e^π a)`. -/
theorem exists_mem_Ioo_eq_zero_of_bessel_ode {ν a : ℝ} {y y' : ℝ → ℝ} (ha : 0 < a)
    (haν : ν ^ 2 + 1 ≤ a ^ 2) (hy : ∀ x, 0 < x → HasDerivAt y (y' x) x)
    (hy' : ∀ x, 0 < x → HasDerivAt y' ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x) :
    ∃ x ∈ Ioo a (a * exp π), y x = 0 := by
  have hab : a < a * exp π := lt_mul_of_one_lt_right ha (one_lt_exp_iff.2 pi_pos)
  have hpos {x : ℝ} (hx : x ∈ Icc a (a * exp π)) : 0 < x := ha.trans_le hx.1
  -- `deriv y = y'` on `(0, ∞)`, so `deriv y` has the derivative given by the equation.
  have hd {x : ℝ} (hx : 0 < x) :
      HasDerivAt (deriv y) ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x :=
    (hy' x hx).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hx] with t ht using (hy t ht).deriv)
  -- The comparison function `u = sin (log x - log a)` and its first two derivatives.
  have hlog {x : ℝ} (hx : 0 < x) : HasDerivAt (fun t => log t - log a) x⁻¹ x :=
    (hasDerivAt_log hx.ne').sub_const _
  have hu {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun t => sin (log t - log a)) (cos (log x - log a) * x⁻¹) x := (hlog hx).sin
  have hu' {x : ℝ} (hx : 0 < x) : HasDerivAt (deriv fun t => sin (log t - log a))
      (-sin (log x - log a) * x⁻¹ * x⁻¹ + cos (log x - log a) * -(x ^ 2)⁻¹) x := by
    refine ((hlog hx).cos.mul (hasDerivAt_inv hx.ne')).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with t ht using (hu ht).deriv
  have hcoef {x : ℝ} (hx : x ∈ Ioo a (a * exp π)) : x⁻¹ < x - ν ^ 2 / x := by
    have hx₀ : 0 < x := ha.trans hx.1
    rw [inv_eq_one_div, lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hx₀]
    nlinarith [hx.1]
  refine TauCeti.exists_mem_Ioo_eq_zero_of_sturmLiouville_of_lt (p := id) (p' := 1)
    (q₁ := fun x => x⁻¹) (q₂ := fun x => x - ν ^ 2 / x) (u := fun t => sin (log t - log a)) hab
    (fun x _ => hasDerivAt_id x) (fun x hx => ha.trans hx.1)
    (fun x hx => (hu (hpos hx)).differentiableAt) (fun x hx => (hu' (hpos hx)).differentiableAt)
    (fun x hx => (hy x (hpos hx)).differentiableAt) (fun x hx => (hd (hpos hx)).differentiableAt)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => (hcoef hx).le) ?_ (by simp) ?_ ?_
  · have hx₀ := (hpos hx).ne'
    rw [(hu' (hpos hx)).deriv, (hu (hpos hx)).deriv, id, Pi.one_apply]
    field_simp
    ring
  · have hx₀ := (hpos hx).ne'
    rw [(hd (hpos hx)).deriv, (hy x (hpos hx)).deriv, id, Pi.one_apply]
    field_simp
    ring
  · obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
    exact ⟨x, hx, hcoef hx⟩
  · simp [log_mul ha.ne' (exp_pos π).ne']
  · intro x hx
    have hx₀ : 0 < x := ha.trans hx.1
    refine (sin_pos_of_pos_of_lt_pi (sub_pos.2 (log_lt_log ha hx.1)) ?_).ne'
    have h := log_lt_log hx₀ hx.2
    rw [log_mul ha.ne' (exp_pos π).ne', log_exp] at h
    linarith

/-- Every real solution of Bessel's equation on `(0, ∞)`, written as `y′ = y'` and
`y'′ = (ν²/x² - 1) y - y'/x`, has infinitely many positive zeros, for every real order `ν`. -/
theorem infinite_setOf_eq_zero_of_bessel_ode {ν : ℝ} {y y' : ℝ → ℝ}
    (hy : ∀ x, 0 < x → HasDerivAt y (y' x) x)
    (hy' : ∀ x, 0 < x → HasDerivAt y' ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x) :
    {x | 0 < x ∧ y x = 0}.Infinite := by
  refine infinite_of_forall_exists_gt fun M => ?_
  set a := |M| + |ν| + 1
  have ha : 0 < a := by positivity
  have haν : ν ^ 2 + 1 ≤ a ^ 2 := by
    nlinarith [abs_nonneg M, abs_nonneg ν, sq_abs ν, mul_nonneg (abs_nonneg M) (abs_nonneg ν)]
  obtain ⟨x, hx, hx₀⟩ := exists_mem_Ioo_eq_zero_of_bessel_ode ha haν hy hy'
  exact ⟨x, ⟨ha.trans hx.1, hx₀⟩, by linarith [hx.1, le_abs_self M, abs_nonneg ν]⟩

/-! ### The positive zeros of `J_ν` -/

/-- `J_ν` has infinitely many positive zeros, for every real order `ν`. -/
theorem infinite_setOf_besselJ_eq_zero (ν : ℝ) : {x | 0 < x ∧ besselJ ν x = 0}.Infinite :=
  infinite_setOf_eq_zero_of_bessel_ode
    (fun _ hx => (hasDerivAt_besselJ ν hx.ne').differentiableAt.hasDerivAt)
    fun _ hx => hasDerivAt_deriv_besselJ ν hx.ne'

/-- Only finitely many positive zeros of `J_ν` lie below a given bound, for every real order
`ν`. -/
theorem finite_setOf_pos_and_le_and_besselJ_eq_zero (ν R : ℝ) :
    {x | 0 < x ∧ x ≤ R ∧ besselJ ν x = 0}.Finite :=
  ((Complex.finite_setOf_norm_le_and_besselJ_eq_zero ν R).preimage
    Complex.ofReal_injective.injOn).subset
    fun x hx => ⟨by simpa [abs_of_pos hx.1] using hx.2.1,
      (besselJ_eq_zero_iff ν hx.1.le).1 hx.2.2⟩

/-- The positive zeros of `J_ν` are simple, for every real order `ν`. -/
theorem deriv_besselJ_ne_zero_of_eq_zero {ν x : ℝ} (hx : 0 < x) (h : besselJ ν x = 0) :
    deriv (besselJ ν) x ≠ 0 := by
  rw [deriv_besselJ ν hx.ne', h, mul_zero, zero_sub, neg_ne_zero, Ne, besselJ_eq_zero_iff _ hx.le]
  push_cast
  exact Complex.besselJ_add_one_ne_zero_of_eq_zero (by simpa using hx.ne')
    ((besselJ_eq_zero_iff ν hx.le).1 h)

/-- `j_{ν,m}`, the `m`th positive zero of `J_ν`, counted from `m = 1`. -/
def besselJZero (ν : ℝ) (m : ℕ) : ℝ := positiveZero (besselJ ν) m

/-- Unfolds `Real.besselJZero` to the `m`th positive zero of `Real.besselJ ν`. -/
theorem besselJZero_def (ν : ℝ) (m : ℕ) : besselJZero ν m = positiveZero (besselJ ν) m :=
  (rfl)

/-- The index `0` repeats the first positive zero of `J_ν`. -/
@[simp]
theorem besselJZero_zero_right (ν : ℝ) : besselJZero ν 0 = besselJZero ν 1 :=
  positiveZero_zero _

/-- The zeros `j_{ν,m}` are positive. -/
theorem besselJZero_pos (ν : ℝ) (m : ℕ) : 0 < besselJZero ν m :=
  (positiveZero_mem (finite_setOf_pos_and_le_and_besselJ_eq_zero ν)
    (infinite_setOf_besselJ_eq_zero ν) m).1

/-- `J_ν(j_{ν,m}) = 0`. -/
@[simp]
theorem besselJ_besselJZero (ν : ℝ) (m : ℕ) : besselJ ν (besselJZero ν m) = 0 :=
  (positiveZero_mem (finite_setOf_pos_and_le_and_besselJ_eq_zero ν)
    (infinite_setOf_besselJ_eq_zero ν) m).2

/-- `J_ν′(j_{ν,m}) ≠ 0`: the positive zeros of `J_ν` are simple. -/
theorem deriv_besselJ_besselJZero_ne_zero (ν : ℝ) (m : ℕ) :
    deriv (besselJ ν) (besselJZero ν m) ≠ 0 :=
  deriv_besselJ_ne_zero_of_eq_zero (besselJZero_pos ν m) (besselJ_besselJZero ν m)

/-- Exactly `m - 1` positive zeros of `J_ν` lie below `j_{ν,m}`. -/
theorem ncard_setOf_lt_besselJZero (ν : ℝ) (m : ℕ) :
    {x | 0 < x ∧ x < besselJZero ν m ∧ besselJ ν x = 0}.ncard = m - 1 :=
  ncard_setOf_lt_positiveZero (finite_setOf_pos_and_le_and_besselJ_eq_zero ν)
    (infinite_setOf_besselJ_eq_zero ν) m

/-- The positive zeros `j_{ν,1}, j_{ν,2}, …` of `J_ν` are strictly increasing. -/
theorem strictMono_besselJZero_add_one (ν : ℝ) : StrictMono fun n => besselJZero ν (n + 1) :=
  strictMono_positiveZero_add_one (finite_setOf_pos_and_le_and_besselJ_eq_zero ν)
    (infinite_setOf_besselJ_eq_zero ν)

/-- `j_{ν,m} < j_{ν,m+1}` for `m ≥ 1`. -/
theorem besselJZero_lt_besselJZero_add_one (ν : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    besselJZero ν m < besselJZero ν (m + 1) :=
  positiveZero_lt_positiveZero_add_one (finite_setOf_pos_and_le_and_besselJ_eq_zero ν)
    (infinite_setOf_besselJ_eq_zero ν) hm

/-- The `j_{ν,m}` with `m ≥ 1` are exactly the positive zeros of `J_ν`. -/
theorem range_besselJZero_add_one (ν : ℝ) :
    (range fun n => besselJZero ν (n + 1)) = {x | 0 < x ∧ besselJ ν x = 0} :=
  range_positiveZero_add_one (finite_setOf_pos_and_le_and_besselJ_eq_zero ν)
    (infinite_setOf_besselJ_eq_zero ν)

/-- Every positive zero of `J_ν` is `j_{ν,m}` for some `m ≥ 1`. -/
theorem exists_eq_besselJZero {ν x : ℝ} (hx : 0 < x) (h : besselJ ν x = 0) :
    ∃ m, 1 ≤ m ∧ x = besselJZero ν m :=
  exists_eq_positiveZero (finite_setOf_pos_and_le_and_besselJ_eq_zero ν) hx h

/-- `j_{ν,m} → ∞` as `m → ∞`. -/
theorem tendsto_besselJZero_atTop (ν : ℝ) : Tendsto (besselJZero ν) atTop atTop :=
  tendsto_positiveZero_atTop (finite_setOf_pos_and_le_and_besselJ_eq_zero ν)
    (infinite_setOf_besselJ_eq_zero ν)

/-- The positive zeros of `J_ν`, for every real `ν`, are simple, increasing in `m`, and all
enumerated (DLMF §10.21(i)). -/
theorem besselJZero_spec (ν : ℝ) :
    (∀ m, 1 ≤ m → 0 < besselJZero ν m ∧ besselJ ν (besselJZero ν m) = 0 ∧
        deriv (besselJ ν) (besselJZero ν m) ≠ 0 ∧ besselJZero ν m < besselJZero ν (m + 1)) ∧
      ∀ x, 0 < x → besselJ ν x = 0 → ∃ m, 1 ≤ m ∧ x = besselJZero ν m :=
  ⟨fun m hm => ⟨besselJZero_pos ν m, besselJ_besselJZero ν m,
    deriv_besselJ_besselJZero_ne_zero ν m, besselJZero_lt_besselJZero_add_one ν hm⟩,
    fun _ => exists_eq_besselJZero⟩

/-! ### Special orders -/

/-- `j_{-n,m} = j_{n,m}` for an integer `n`, since `J_{-n} = (-1)ⁿ J_n`. -/
theorem besselJZero_neg_intCast (n : ℤ) : besselJZero (-n) = besselJZero n :=
  positiveZero_congr fun x _ => by simp [besselJ_neg_intCast]

/-- `j_{1/2,m} = m π` for `m ≥ 1`, since `J_{1/2}(x) = √(2 / (π x)) sin x`. -/
theorem besselJZero_one_half {m : ℕ} (hm : 1 ≤ m) : besselJZero (1 / 2) m = m * π := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.cast_add_one]
  refine positiveZero_add_one_eq (e := fun n : ℕ => ((n : ℝ) + 1) * π)
    (fun k l hkl => by simpa [pi_pos] using hkl) ?_ n
  have hzero {x : ℝ} (hx : 0 < x) : besselJ (1 / 2) x = 0 ↔ sin x = 0 := by
    rw [besselJ_one_half, mul_eq_zero, or_iff_right (by positivity)]
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    have hk : 0 < ((k : ℝ) + 1) * π := by positivity
    exact ⟨hk, (hzero hk).2 (by exact_mod_cast sin_nat_mul_pi (k + 1))⟩
  · rintro ⟨hx, hJ⟩
    obtain ⟨k, rfl⟩ := sin_eq_zero_iff.1 ((hzero hx).1 hJ)
    have hk : 0 < k := by exact_mod_cast pos_of_mul_pos_left hx pi_pos.le
    obtain ⟨j, rfl⟩ := Int.eq_succ_of_zero_lt hk
    exact ⟨j, by push_cast; rfl⟩

end Real
