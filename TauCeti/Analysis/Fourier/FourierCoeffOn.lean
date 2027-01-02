/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.HausdorffYoung.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Fourier coefficients on an interval

Mathlib's `fourierCoeffOn hab f n` is the `n`-th Fourier coefficient of `f` on `[a, b]`, that is,
of the `(b - a)`-periodic function agreeing with `f` on `(a, b]`. This file records that the
integrand of such a coefficient stays interval-integrable
(`IntervalIntegrable.fourier_smul`), the additivity of `fourierCoeffOn`
on interval-integrable functions (`TauCeti.fourierCoeffOn_add`, `TauCeti.fourierCoeffOn_sub`),
the interval counterparts of Mathlib's `AddCircle.fourierCoeff_add`, and their vanishing on a
function that is not interval-integrable
(`TauCeti.fourierCoeffOn_eq_zero_of_not_intervalIntegrable`), recovers the coefficients of the
lift of an absolutely convergent Fourier series (`TauCeti.fourierCoeffOn_tsum_fourier_smul`),
writes the coefficients with
the exponential `ĝ(n) = (b - a)⁻¹ ∫_a^b e^{-2πinx/(b-a)} g(x) dx`
(`TauCeti.fourierCoeffOn_eq_integral_exp`), writes those of `t ↦ exp (-μt) f t` as integrals
(`TauCeti.fourierCoeffOn_cexp_smul_eq_integral`, and
`TauCeti.fourierCoeffOn_cexp_mul_eq_integral` for complex-valued `f` on `[0, T]`), bounds them by
the mean of `‖g‖` on `[a, b]` (`TauCeti.norm_fourierCoeffOn_le_integral_norm`), hence by an almost
everywhere bound on `(a, b]` (`TauCeti.norm_fourierCoeffOn_le_of_ae_le`) and by a pointwise one
(`TauCeti.norm_fourierCoeffOn_le`), and computes the coefficients of the
Fourier monomials themselves (`TauCeti.fourierCoeffOn_fourier`), the interval counterpart of
Mathlib's `fourierCoeff_fourier`, in particular for a circle `c + w e^{2πimt/(b-a)}`
(`TauCeti.fourierCoeffOn_const_add_mul_fourier`). Conversely, a function continuous on `[a, b]`
with values in a complete normed complex space is determined there by its Fourier coefficients
(`TauCeti.eqOn_Icc_of_fourierCoeffOn_eq`); the endpoint `a`, which the coefficients do not see,
is recovered by continuity. In particular, a complex function is a circle `c + w e^{2πist/(b-a)}`
on `[a, b]` exactly when its coefficients vanish outside the frequencies `0` and `s`
(`TauCeti.exists_eqOn_const_add_mul_fourier_iff`). If the coefficients are absolutely summable,
such a function is the sum of its Fourier series at every point of `[a, b]`
(`TauCeti.hasSum_fourier_smul_fourierCoeffOn`), and a `(b - a)`-periodic one at every real point
(`Function.Periodic.hasSum_fourier_smul_fourierCoeffOn`). For a function `φ` whose values and
first derivatives at `T` are `e(ν) = exp(2πiν)` times those at `0`, pairing `φ''` with `e(-νx/T)`
over `[0, T]` gives `-(2πν/T)²` times the pairing of `φ`
(`TauCeti.integral_cexp_mul_eq_neg_sq_mul_integral_of_hasDerivAt`).

For a function on `AddCircle T`, the Fourier coefficients are those of its lift on any period
interval (`TauCeti.fourierCoeff_eq_fourierCoeffOn`). On such an interval, each derivative of a
`C^k` periodic function multiplies its coefficients by `2πin / T`
(`TauCeti.fourierCoeffOn_iteratedDeriv`), since periodicity kills the boundary term of the
integration by parts; for the period `2π` the factor is `i n`
(`TauCeti.fourierCoeffOn_iteratedDeriv_two_pi`). The rule holds also for a function on the circle
with values in any complete normed complex space and a continuous derivative
(`TauCeti.fourierCoeff_of_hasDerivAt`).

On the unit circle of `ℂ`, a function `φ : ℂ → E` with values in a complex normed space,
restricted to the circle and read on `AddCircle (2 * π)`, has the Fourier coefficients of
`θ ↦ φ(e^{iθ})` on `[0, 2π]` (`TauCeti.fourierCoeff_comp_toCircle`), and is continuous when
`θ ↦ φ(e^{iθ})` is (`TauCeti.continuous_comp_toCircle`). For a complex function `φ : ℂ → ℂ` whose
coefficients `c n` are summable, the Fourier series `∑ c n w ^ n` sums to `φ w` at every point `w`
of the unit circle (`TauCeti.hasSum_fourierCoeffOn_circleMap_mul_zpow`).
-/

public section

open MeasureTheory Set
open scoped Interval

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiplying an interval-integrable function by a Fourier monomial `t ↦ fourier n t` of any
period `T` keeps it interval-integrable; with `T = b - a` and frequency `-n` this is the integrand
of `fourierCoeffOn_eq_integral`. -/
theorem IntervalIntegrable.fourier_smul {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) (T : ℝ) (n : ℤ) :
    IntervalIntegrable (fun t : ℝ ↦ AddCircle.fourier n (t : AddCircle T) • f t) volume a b :=
  hf.continuousOn_smul ((AddCircle.fourier n).continuous.comp (AddCircle.continuous_mk'
      T)).continuousOn

namespace TauCeti

/-- Fourier coefficients on an interval are additive on interval-integrable functions. -/
theorem fourierCoeffOn_add (hab : a < b) {f g : ℝ → E} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (n : ℤ) :
    AddCircle.fourierCoeffOn hab (fun t ↦ f t + g t) n = AddCircle.fourierCoeffOn hab f n +
        AddCircle.fourierCoeffOn hab g n := by
  simp only [AddCircle.fourierCoeffOn_eq_integral, smul_add]
  rw [intervalIntegral.integral_add (hf.fourier_smul (b - a) (-n))
    (hg.fourier_smul (b - a) (-n)), smul_add]

/-- Fourier coefficients on an interval are subtractive on interval-integrable functions. -/
theorem fourierCoeffOn_sub (hab : a < b) {f g : ℝ → E} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (n : ℤ) :
    AddCircle.fourierCoeffOn hab (fun t ↦ f t - g t) n = AddCircle.fourierCoeffOn hab f n -
        AddCircle.fourierCoeffOn hab g n := by
  simp only [AddCircle.fourierCoeffOn_eq_integral, smul_sub]
  rw [intervalIntegral.integral_sub (hf.fourier_smul (b - a) (-n))
    (hg.fourier_smul (b - a) (-n)), smul_sub]

/-- The Fourier coefficients on `[a, b]` of a function that is not interval-integrable there all
vanish. -/
theorem fourierCoeffOn_eq_zero_of_not_intervalIntegrable (hab : a < b) {f : ℝ → E}
    (hf : ¬IntervalIntegrable f volume a b) : AddCircle.fourierCoeffOn hab f = 0 := by
  ext n
  rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_undef, smul_zero,
    Pi.zero_apply]
  refine fun h ↦ hf ((h.fourier_smul (b - a) n).congr fun t _ ↦ ?_)
  rw [smul_smul, ← AddCircle.fourier_add, add_neg_cancel, AddCircle.fourier_zero, one_smul]

/-- The Fourier coefficients on `[a, b]` of the lift of an absolutely convergent Fourier series
`∑ₙ cₙ eₙ` on the circle of length `b - a` are the `cₙ`. -/
theorem fourierCoeffOn_tsum_fourier_smul [CompleteSpace E] (hab : a < b) {c : ℤ → E}
    (hc : Summable (‖c ·‖)) :
    AddCircle.fourierCoeffOn hab
      (fun t : ℝ ↦ ∑' n, AddCircle.fourier n (t : AddCircle (b - a)) • c n) = c := by
  have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  ext n
  rw [← congrFun (AddCircle.fourierCoeff_tsum_fourier_smul (T := b - a) hc) n,
    AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeff_eq_intervalIntegral _ _ a,
    add_sub_cancel]

/-- The Fourier coefficient on `[a, b]` with the exponential written out:
`ĝ(n) = (b - a)⁻¹ ∫_a^b e^{-2πinx/(b-a)} g(x) dx`. -/
theorem fourierCoeffOn_eq_integral_exp (hab : a < b) (g : ℝ → E) (n : ℤ) :
    AddCircle.fourierCoeffOn hab g n =
      (b - a)⁻¹ •
        ∫ x in a..b, Complex.exp (-(2 * Real.pi * Complex.I * n * x / (b - a))) • g x := by
  rw [AddCircle.fourierCoeffOn_eq_integral, one_div]
  refine congrArg _ (intervalIntegral.integral_congr fun x _ ↦ ?_)
  rw [AddCircle.fourier_coe_apply, Int.cast_neg]
  push_cast
  ring_nf

/-- The Fourier coefficients on `[a, b]` of `t ↦ exp (-μt) • f t` as integrals: the `n`-th one is
`(b - a)⁻¹ ∫ t in a..b, exp (-(μ + 2πin/(b - a))t) • f t`. -/
theorem fourierCoeffOn_cexp_smul_eq_integral (hab : a < b) (μ : ℂ) (f : ℝ → E) (n : ℤ) :
    AddCircle.fourierCoeffOn hab (fun t : ℝ ↦ Complex.exp (-(μ * t)) • f t) n =
      (b - a)⁻¹ • ∫ t in a..b,
        Complex.exp (-((μ + n * (2 * Real.pi * Complex.I / (b - a))) * t)) • f t := by
  rw [fourierCoeffOn_eq_integral_exp]
  refine congrArg _ (intervalIntegral.integral_congr fun t _ ↦ ?_)
  simp only [smul_smul, ← Complex.exp_add]
  congr 2
  ring

/-- The Fourier coefficients on `[0, T]`, for `T > 0`, of `t ↦ exp (-μt) * f t` as integrals, for
complex-valued `f`: the `n`-th one is `T⁻¹ ∫ t in 0..T, exp (-(μ + 2πin/T)t) * f t`. This is
`TauCeti.fourierCoeffOn_cexp_smul_eq_integral` on `[0, T]`. -/
theorem fourierCoeffOn_cexp_mul_eq_integral {T : ℝ} (hT : 0 < T) (μ : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn hT (fun t : ℝ ↦ Complex.exp (-(μ * t)) * f t) n =
      (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
        Complex.exp (-((μ + n * (2 * Real.pi * Complex.I / T)) * t)) * f t := by
  simpa only [smul_eq_mul, sub_zero, Complex.ofReal_zero, Complex.real_smul, Complex.ofReal_inv]
    using fourierCoeffOn_cexp_smul_eq_integral hT μ f n

/-- **The `L¹` bound for Fourier coefficients on an interval**: the coefficients of `g` on
`[a, b]` are bounded by the mean `(b - a)⁻¹ ∫_a^b ‖g‖` of its norm. No integrability is needed:
if `g` is not interval integrable, the coefficient vanishes. -/
theorem norm_fourierCoeffOn_le_integral_norm (hab : a < b) (g : ℝ → E) (n : ℤ) :
    ‖AddCircle.fourierCoeffOn hab g n‖ ≤ (b - a)⁻¹ * ∫ x in a..b, ‖g x‖ := by
  rw [AddCircle.fourierCoeffOn_eq_integral, norm_smul, one_div, norm_inv,
    Real.norm_of_nonneg (sub_pos.2 hab).le]
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans_eq ?_
  simp only [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

/-- An almost everywhere bound `‖g‖ ≤ B` on `(a, b]` bounds the Fourier coefficients of `g` on
`[a, b]` by `B`. -/
theorem norm_fourierCoeffOn_le_of_ae_le (hab : a < b) {g : ℝ → E} {B : ℝ}
    (hB : ∀ᵐ x ∂volume.restrict (Ioc a b), ‖g x‖ ≤ B) (n : ℤ) :
    ‖AddCircle.fourierCoeffOn hab g n‖ ≤ B := by
  have hba := sub_pos.2 hab
  -- the mean of `‖g‖` is at most `B`
  have hB' : ∀ᵐ x, x ∈ Ι a b → ‖‖g x‖‖ ≤ B := by
    rw [uIoc_of_le hab.le]
    exact (ae_restrict_iff' measurableSet_Ioc).1 (hB.mono fun x hx ↦ by rwa [norm_norm])
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae hB'
  rw [Real.norm_eq_abs, abs_of_pos hba] at h
  calc _ ≤ (b - a)⁻¹ * ∫ x in a..b, ‖g x‖ := norm_fourierCoeffOn_le_integral_norm hab g n
    _ ≤ (b - a)⁻¹ * (B * (b - a)) := by gcongr; exact (le_abs_self _).trans h
    _ = B := by field_simp [hba.ne']

/-- A pointwise bound on a function over the interval `(a, b]` bounds its Fourier coefficients
on `[a, b]`. -/
theorem norm_fourierCoeffOn_le (hab : a < b) {g : ℝ → E} {M : ℝ}
    (hM : ∀ x ∈ Ioc a b, ‖g x‖ ≤ M) (n : ℤ) : ‖AddCircle.fourierCoeffOn hab g n‖ ≤ M :=
  norm_fourierCoeffOn_le_of_ae_le hab ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hM)) n

/-- On `[a, b]`, the `m`-th Fourier monomial of period `b - a` has Fourier coefficient one at
frequency `m` and zero at every other frequency. -/
theorem fourierCoeffOn_fourier (hab : a < b) (m n : ℤ) :
    AddCircle.fourierCoeffOn hab (fun t : ℝ ↦ AddCircle.fourier m (t : AddCircle (b - a))) n =
      (Pi.single m 1 : ℤ → ℂ) n := by
  have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  rw [← AddCircle.fourierCoeff_fourier (T := b - a) m, AddCircle.fourierCoeffOn_eq_integral,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ a, add_sub_cancel]

/-- The Fourier coefficients on `[a, b]` of the circle `c + w e^{2πimt/(b-a)}` are `c` at
frequency `0` and `w` at frequency `m`, added together when `m = 0`. -/
theorem fourierCoeffOn_const_add_mul_fourier (hab : a < b) (c w : ℂ) (m n : ℤ) :
    AddCircle.fourierCoeffOn hab (fun t : ℝ ↦ c + w * AddCircle.fourier m (t : AddCircle (b - a)))
        n =
      (Pi.single 0 c : ℤ → ℂ) n + (Pi.single m w : ℤ → ℂ) n := by
  have hcont (k : ℤ) :
      IntervalIntegrable (fun t : ℝ ↦ AddCircle.fourier k (t : AddCircle (b - a))) volume a b :=
    ((AddCircle.fourier k).continuous.comp (AddCircle.continuous_mk' (b - a))).intervalIntegrable a
        b
  have hc : (fun t : ℝ ↦ c + w * AddCircle.fourier m (t : AddCircle (b - a))) =
      fun t : ℝ ↦ c * AddCircle.fourier 0 (t : AddCircle (b - a)) +
        w * AddCircle.fourier m (t : AddCircle (b - a)) := by
    simp
  rw [hc, fourierCoeffOn_add hab ((hcont 0).const_mul c) ((hcont m).const_mul w),
    AddCircle.fourierCoeffOn_const_mul, AddCircle.fourierCoeffOn_const_mul, fourierCoeffOn_fourier,
    fourierCoeffOn_fourier]
  simp only [Pi.single_apply]
  split_ifs <;> ring

/-- **Uniqueness of Fourier coefficients on an interval.** Two functions continuous on `[a, b]`
with values in a complete normed complex space and with the same Fourier coefficients on
`[a, b]` agree on `[a, b]`. -/
theorem eqOn_Icc_of_fourierCoeffOn_eq [CompleteSpace E] (hab : a < b) {f g : ℝ → E}
    (hf : ContinuousOn f [[a, b]]) (hg : ContinuousOn g [[a, b]])
    (h : ∀ n, AddCircle.fourierCoeffOn hab f n = AddCircle.fourierCoeffOn hab g n) :
    EqOn f g (Icc a b) := by
  have hfg : ContinuousOn (fun t ↦ f t - g t) [[a, b]] := hf.sub hg
  have hae := hfg.intervalIntegrable.1.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero hab fun n ↦ by
    rw [fourierCoeffOn_sub hab hf.intervalIntegrable hg.intervalIntegrable, h, sub_self]
  rw [uIcc_of_le hab.le] at hfg
  intro t ht
  exact sub_eq_zero.1 (Measure.eqOn_Icc_of_ae_eq volume hab.ne
    (by rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae) hfg continuousOn_const ht)

/-- A complex function continuous on `[a, b]` agrees there with the circle
`c + w e^{2πist/(b-a)}` for some `c` and `w` exactly when its Fourier coefficients on `[a, b]`
vanish outside the frequencies `0` and `s`; `c` and `w` are then its coefficients at `0` and
`s` when `s ≠ 0`. -/
theorem exists_eqOn_const_add_mul_fourier_iff (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f [[a, b]]) {s : ℤ} :
    (∃ c w : ℂ, ∀ t ∈ Icc a b, f t = c + w * AddCircle.fourier s (t : AddCircle (b - a))) ↔
      ∀ n, n ≠ 0 → n ≠ s → AddCircle.fourierCoeffOn hab f n = 0 := by
  constructor
  · rintro ⟨c, w, hcw⟩ n h0 hs'
    rw [AddCircle.fourierCoeffOn_congr_ae hab ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht ↦ hcw t (Ioc_subset_Icc_self ht)), fourierCoeffOn_const_add_mul_fourier]
    simp [h0, hs']
  · intro h
    by_cases hs : s = 0
    · subst s
      refine ⟨AddCircle.fourierCoeffOn hab f 0, 0,
        eqOn_Icc_of_fourierCoeffOn_eq hab hf
          (continuous_const.add (continuous_const.mul
            ((AddCircle.fourier 0).continuous.comp (AddCircle.continuous_mk' _)))).continuousOn fun
                n ↦ ?_⟩
      rw [fourierCoeffOn_const_add_mul_fourier]
      by_cases h0 : n = 0
      · simp [h0]
      · simp [h n h0 h0, h0]
    refine ⟨AddCircle.fourierCoeffOn hab f 0, AddCircle.fourierCoeffOn hab f s,
      eqOn_Icc_of_fourierCoeffOn_eq hab hf (continuous_const.add (continuous_const.mul
        ((AddCircle.fourier s).continuous.comp (AddCircle.continuous_mk' _)))).continuousOn fun n ↦
            ?_⟩
    rw [fourierCoeffOn_const_add_mul_fourier]
    by_cases h0 : n = 0
    · simp [h0, hs]
    by_cases hs' : n = s
    · simp [hs', hs]
    · simp [h n h0 hs', h0, hs']


/-- **Fourier series on an interval.** A function continuous on `[a, b]`, with values in a
complete normed complex space and with absolutely summable Fourier coefficients on `[a, b]`, is
the sum of its Fourier series at every point of `[a, b]`, the endpoints included. No periodicity
is assumed: the summability forces `f a = f b`. -/
theorem hasSum_fourier_smul_fourierCoeffOn [CompleteSpace E] (hab : a < b) {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b))
    (hs : Summable fun n ↦ ‖AddCircle.fourierCoeffOn hab f n‖) {x : ℝ} (hx : x ∈ Icc a b) :
    HasSum (fun n ↦ AddCircle.fourier n (x : AddCircle (b - a)) •
      AddCircle.fourierCoeffOn hab f n) (f x) := by
  have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  set c := AddCircle.fourierCoeffOn hab f
  set G : AddCircle (b - a) → E := fun y ↦ ∑' n, AddCircle.fourier n y • c n
  have hbound (n : ℤ) (y : AddCircle (b - a)) : ‖AddCircle.fourier n y • c n‖ ≤ ‖c n‖ := by
    simp [norm_smul]
  have hGc : Continuous G := continuous_tsum
    (fun n ↦ (AddCircle.fourier n).continuous.smul continuous_const) hs hbound
  have hcoeff (n : ℤ) : AddCircle.fourierCoeffOn hab (fun t : ℝ ↦ G t) n = c n :=
    congrFun (fourierCoeffOn_tsum_fourier_smul hab hs) n
  have heq : EqOn f (fun t : ℝ ↦ G t) (Icc a b) :=
    eqOn_Icc_of_fourierCoeffOn_eq hab (by rwa [uIcc_of_le hab.le])
      (hGc.comp (AddCircle.continuous_mk' _)).continuousOn fun n ↦ (hcoeff n).symm
  rw [heq hx]
  exact (hs.of_norm_bounded (hbound · _)).hasSum

/-- **Fourier series of a periodic function.** A `(b - a)`-periodic function, continuous on
`[a, b]`, with values in a complete normed complex space and with absolutely summable Fourier
coefficients on `[a, b]`, is the sum of its Fourier series at every real point. -/
theorem _root_.Function.Periodic.hasSum_fourier_smul_fourierCoeffOn [CompleteSpace E]
    {f : ℝ → E} (hper : Function.Periodic f (b - a)) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hs : Summable fun n ↦ ‖AddCircle.fourierCoeffOn hab f n‖) (x : ℝ) :
    HasSum (fun n ↦ AddCircle.fourier n (x : AddCircle (b - a)) •
      AddCircle.fourierCoeffOn hab f n) (f x) := by
  have hp : 0 < b - a := sub_pos.2 hab
  have hmem := toIcoMod_mem_Ico hp a x
  rw [add_sub_cancel] at hmem
  have hx := toIcoMod_add_toIcoDiv_zsmul hp a x
  have h := TauCeti.hasSum_fourier_smul_fourierCoeffOn hab hf hs (Ico_subset_Icc_self hmem)
  rw [← hx, hper.zsmul]
  convert h using 4
  rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

section Multiplier

open Complex
open scoped Real

/-- **Integration by parts against a twisted exponential over a period.** Let `φ : ℝ → ℂ` have
derivative `φ'` and second derivative `φ''` on `[[0, T]]`, with `φ''` interval integrable, and let
`φ` and `φ'` take values at `T` that are `e(ν) = exp(2πiν)` times their values at `0`. Then pairing
`φ''` with `e(-νx/T)` over `[0, T]` gives `-(2πν/T)²` times the pairing of `φ`: the boundary terms
of the two integrations by parts cancel. -/
theorem integral_cexp_mul_eq_neg_sq_mul_integral_of_hasDerivAt {φ φ' φ'' : ℝ → ℂ} {T ν : ℝ}
    (hφ : ∀ x ∈ uIcc 0 T, HasDerivAt φ (φ' x) x) (hφ' : ∀ x ∈ uIcc 0 T, HasDerivAt φ' (φ'' x) x)
    (hφ'' : IntervalIntegrable φ'' volume 0 T) (hper : φ T = cexp (2 * π * I * ν) * φ 0)
    (hper' : φ' T = cexp (2 * π * I * ν) * φ' 0) :
    ∫ x in (0 : ℝ)..T, cexp (-(2 * π * I * ν * x / T)) * φ'' x =
      -(2 * π * ν / T) ^ 2 * ∫ x in (0 : ℝ)..T, cexp (-(2 * π * I * ν * x / T)) * φ x := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  set E : ℝ → ℂ := fun x ↦ cexp (-(2 * π * I * ν * x / T)) with hE
  set c : ℂ := 2 * π * I * ν / T with hc
  have hdE (x : ℝ) : HasDerivAt E (-c * E x) x := by
    have h := ((ofRealCLM.hasDerivAt (x := x)).const_mul (-c)).cexp
    convert h using 1
    · ext t
      simp only [E, c, ofRealCLM_apply]
      ring_nf
    · simp only [E, c, ofRealCLM_apply, ofReal_one, mul_one]
      rw [mul_comm]
      ring_nf
  have hET : E T * cexp (2 * π * I * ν) = 1 := by
    rw [hE, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  -- `ψ = E φ' + c E φ` has derivative `E φ'' - c² E φ`, and takes the same value at `0` and `T`
  set ψ : ℝ → ℂ := fun x ↦ E x * φ' x + c * (E x * φ x)
  have hψ (x : ℝ) (hx : x ∈ uIcc 0 T) : HasDerivAt ψ (E x * φ'' x - c ^ 2 * (E x * φ x)) x :=
    (((hdE x).mul (hφ' x hx)).add (((hdE x).mul (hφ x hx)).const_mul c)).congr_deriv (by ring)
  have hψT : ψ T = ψ 0 := by
    have hE0 : E 0 = 1 := by simp [hE]
    simp only [ψ, hper, hper', hE0]
    linear_combination (φ' 0 + c * φ 0) * hET
  have hcE : Continuous E := by fun_prop
  have hcφ : ContinuousOn φ (uIcc 0 T) := fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt
  have hint₁ : IntervalIntegrable (fun x ↦ E x * φ'' x) volume 0 T :=
    hφ''.continuousOn_mul hcE.continuousOn
  have hint₂ : IntervalIntegrable (fun x ↦ E x * φ x) volume 0 T :=
    (hcE.continuousOn.mul hcφ).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ
    (hint₁.sub (hint₂.const_mul _))
  rw [hψT, sub_self, intervalIntegral.integral_sub hint₁ (hint₂.const_mul _),
    intervalIntegral.integral_const_mul, sub_eq_zero] at hftc
  have hc2 : c ^ 2 = -(2 * π * ν / T) ^ 2 := by
    rw [hc]
    linear_combination (2 * π * ν / T) ^ 2 * I_sq
  rw [← hc2]
  exact hftc

end Multiplier

section Circle

open Complex
open scoped Real

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The Fourier coefficients of a function on `AddCircle T` are those of its lift to `ℝ` on any
period interval `(a, a + T]`. -/
theorem fourierCoeff_eq_fourierCoeffOn (a : ℝ) (f : AddCircle T → E) (n : ℤ) :
    AddCircle.fourierCoeff f n = AddCircle.fourierCoeffOn (lt_add_of_pos_right a hT.out) (fun x : ℝ
        ↦ f x) n := by
  rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeff_eq_intervalIntegral _ _ a,
      add_sub_cancel_left a T]

/-- A square-integrable function on `(a, b]` is the restriction of an `L²` class on the circle of
length `b - a` with the same Fourier coefficients. -/
theorem exists_Lp_fourierCoeff_eq_fourierCoeffOn [Fact (0 < b - a)] (hab : a < b) {g : ℝ → ℂ}
    (hgL2 : MemLp g 2 (volume.restrict (Ioc a b))) :
    ∃ G : Lp ℂ 2 (AddCircle.haarAddCircle (T := b - a)),
      ∀ n : ℤ, AddCircle.fourierCoeff G n = AddCircle.fourierCoeffOn hab g n := by
  have hG₀ : MemLp (AddCircle.liftIoc (b - a) a g) 2 AddCircle.haarAddCircle := by
    have hgL2' : MemLp g 2 (volume.restrict (Ioc a (a + (b - a)))) := by
      rwa [add_sub_cancel]
    exact hgL2'.memLp_liftIoc.haarAddCircle
  exact ⟨hG₀.toLp, fun n => by
    simp [AddCircle.fourierCoeff_congr_ae hG₀.coeFn_toLp, AddCircle.fourierCoeff_liftIoc_eq]⟩

/-- Riesz–Fischer on a bounded interval, with a representative defined by zero off the
interval. The requested sequence uses the `fourierCoeffOn` normalization. -/
theorem exists_memLp_fourierCoeffOn (hab : a < b) {d : ℤ → ℂ} (hd : Memℓp d 2) :
    ∃ G : ℝ → ℂ, MemLp G 2 ∧ (∀ x ∉ Icc a b, G x = 0) ∧
      AddCircle.fourierCoeffOn hab G = d := by
  let : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  obtain ⟨F, hF2, hF, -⟩ :=
    hd.exists_memLp_and_fourierCoeff_eq_and_eLpNorm_le (T := b - a) one_le_two le_rfl
  let g : ℝ → ℂ := fun x => F (x : AddCircle (b - a))
  have hg : MemLp g 2 (volume.restrict (Ioc a b)) := by
    have h := hF2.of_haarAddCircle.comp_measurePreserving
      (AddCircle.measurePreserving_mk (b - a) a)
    rw [add_sub_cancel] at h
    exact h
  refine ⟨(Ioc a b).indicator g,
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).2 hg,
    fun x hx => indicator_of_notMem (fun h => hx (Ioc_subset_Icc_self h)) _, ?_⟩
  have hae : (Ioc a b).indicator g =ᵐ[volume.restrict (Ioc a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact indicator_of_mem hx _
  rw [AddCircle.fourierCoeffOn_congr_ae hab hae]
  funext n
  rw [← congrFun hF n, AddCircle.fourierCoeffOn_eq_integral,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ a, add_sub_cancel]

/-- Each derivative of a `C^k` function of period `T` multiplies its Fourier coefficients on a
period interval by `2πin / T`. At frequency `0` this says that the derivatives have mean zero. -/
theorem fourierCoeffOn_iteratedDeriv {f : ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ k f)
    (hper : Function.Periodic f T) (a : ℝ) (n : ℤ) {j : ℕ} (hj : j ≤ k) :
    AddCircle.fourierCoeffOn (lt_add_of_pos_right a hT.out) (iteratedDeriv j f) n =
      (2 * π * I * n / T) ^ j * AddCircle.fourierCoeffOn (lt_add_of_pos_right a hT.out) f n := by
  rcases eq_or_ne n 0 with rfl | hn
  · cases j with
    | zero => simp
    | succ j =>
      have hd := hf.differentiable_iteratedDeriv j (by exact_mod_cast hj)
      simp only [AddCircle.fourierCoeffOn_eq_integral, neg_zero, AddCircle.fourier_zero, one_smul,
          iteratedDeriv_succ]
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (hd x))]
      · simp [hper.iteratedDeriv j a]
      · simpa [iteratedDeriv_succ] using
          (hf.continuous_iteratedDeriv (j + 1) (by exact_mod_cast hj)).intervalIntegrable a (a + T)
  induction j with
  | zero => simp
  | succ j ih =>
    have hd := hf.differentiable_iteratedDeriv j (by exact_mod_cast hj)
    have h := AddCircle.fourierCoeffOn_of_hasDerivAt (lt_add_of_pos_right a hT.out) hn
      (f := iteratedDeriv j f) (f' := iteratedDeriv (j + 1) f)
      (fun x _ ↦ by simpa [iteratedDeriv_succ] using (hd x).hasDerivAt)
      ((hf.continuous_iteratedDeriv (j + 1) (by exact_mod_cast hj)).intervalIntegrable _ _)
    rw [hper.iteratedDeriv j a, sub_self, mul_zero, zero_sub, ih (by omega)] at h
    have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.out.ne'
    rw [pow_succ, mul_comm _ (2 * π * I * n / T), mul_assoc, h]
    push_cast
    field_simp
    ring

/-- For a `2π`-periodic `f` of class `C^k`, the Fourier coefficients on `[0, 2π]` of the `k`-th
derivative are `(i n) ^ k` times those of `f`: the case `T = 2π`, `a = 0` of
`TauCeti.fourierCoeffOn_iteratedDeriv`. -/
theorem fourierCoeffOn_iteratedDeriv_two_pi {f : ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ k f)
    (hper : Function.Periodic f (2 * π)) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (iteratedDeriv k f) n =
      (I * n) ^ k * AddCircle.fourierCoeffOn Real.two_pi_pos f n := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have h := fourierCoeffOn_iteratedDeriv hf hper 0 n le_rfl
  simp only [zero_add] at h
  rw [h]
  congr 2
  push_cast
  field_simp

/-- Differentiating a function on `AddCircle T` multiplies its Fourier coefficients by
`2πin / T`, for functions with values in any complete normed complex space: if the lift of `f` to
`ℝ` has the continuous derivative `g`, then `ĝ(n) = 2πin / T • f̂(n)`. -/
theorem fourierCoeff_of_hasDerivAt [CompleteSpace E] {f g : AddCircle T → E}
    (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f y) (g x) x) (hg : Continuous g) (n : ℤ) :
    AddCircle.fourierCoeff g n = (2 * π * I * n / T : ℂ) • AddCircle.fourierCoeff f n := by
  have hu (x : ℝ) := AddCircle.hasDerivAt_fourier_neg T n x
  have hgc : Continuous fun y : ℝ ↦ g y := hg.comp (AddCircle.continuous_mk' T)
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := 0) (b := T)
    (u := fun y : ℝ ↦ AddCircle.fourier (-n) (y : AddCircle T)) (v := fun y : ℝ ↦ f y)
    (fun x _ ↦ hu x) (fun x _ ↦ hf x)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hgc.intervalIntegrable _ _)
  -- The boundary term vanishes because `T = 0` on the circle.
  have hT0 : ((T : ℝ) : AddCircle T) = ((0 : ℝ) : AddCircle T) := by simp
  simp only [hT0, sub_self, zero_sub, mul_smul, intervalIntegral.integral_smul] at hibp
  rw [AddCircle.fourierCoeff_eq_intervalIntegral g n 0,
      AddCircle.fourierCoeff_eq_intervalIntegral f n 0, zero_add,
    hibp, smul_comm, ← neg_smul]
  congr 2
  ring

end Circle

section UnitCircle

open AddCircle Complex Metric
open scoped Real

local instance fourierCoeffOnTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The Fourier coefficients of `θ ↦ g (cos θ)` on a full period are cosine integrals
over the half period `[0, π]`. -/
theorem _root_.IntervalIntegrable.fourierCoeffOn_comp_cos {g : ℝ → E}
    (hg : IntervalIntegrable (fun θ ↦ g (Real.cos θ)) volume 0 π) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ g (Real.cos θ)) n =
      π⁻¹ • ∫ θ in (0 : ℝ)..π, Real.cos (n * θ) • g (Real.cos θ) := by
  let G (θ : ℝ) := AddCircle.fourier (-n) (θ : AddCircle (2 * π)) • g (Real.cos θ)
  have hG : IntervalIntegrable G volume 0 π := hg.fourier_smul _ _
  have hπ : 2 * π - π = π := by ring
  have hreflect : IntervalIntegrable G volume π (2 * π) := by
    have h := (hg.comp_sub_left (2 * π)).symm
    simp only [Real.cos_two_pi_sub, sub_zero, hπ] at h
    exact h.fourier_smul _ _
  have hsub : ∫ θ in π..2 * π, G θ = ∫ θ in (0 : ℝ)..π, G (2 * π - θ) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero, hπ]
  have hpair (θ : ℝ) : G θ + G (2 * π - θ) =
      (2 : ℝ) • (Real.cos (n * θ) • g (Real.cos θ)) := by
    simp only [G, Real.cos_two_pi_sub, AddCircle.coe_sub, coe_period, zero_sub]
    have hneg : AddCircle.fourier (-n) (-(θ : AddCircle (2 * π))) =
        AddCircle.fourier n (θ : AddCircle (2 * π)) := by
      simp only [AddCircle.fourier_apply, neg_smul, smul_neg, neg_neg]
    rw [hneg, ← add_smul, add_comm, fourier_add_fourier_neg_two_pi, smul_smul, ← Complex.coe_smul]
    simp
  have hi : IntervalIntegrable (fun θ ↦ G (2 * π - θ)) volume 0 π := by
    simpa only [sub_self, hπ] using
      (hreflect.comp_sub_left (2 * π)).symm
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero,
    ← intervalIntegral.integral_add_adjacent_intervals hG hreflect, hsub,
    ← intervalIntegral.integral_add hG hi]
  simp only [hpair, intervalIntegral.integral_smul]
  rw [smul_smul]
  congr 1
  field_simp

/-- The Fourier coefficients of `φ` restricted to the unit circle, as a function on
`AddCircle (2 * π)`, are those of `θ ↦ φ(e^{iθ})` on `[0, 2π]`. -/
theorem fourierCoeff_comp_toCircle (φ : ℂ → E) (n : ℤ) :
    AddCircle.fourierCoeff (fun x : AddCircle (2 * π) ↦ φ (toCircle x)) n =
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ φ (circleMap 0 1 θ)) n := by
  rw [fourierCoeff_eq_fourierCoeffOn 0]
  simp only [coe_toCircle_coe_eq_circleMap, zero_add]

/-- The restriction of `φ` to the unit circle is continuous as a function on `AddCircle (2 * π)`
when `θ ↦ φ(e^{iθ})` is continuous. -/
theorem continuous_comp_toCircle {X : Type*} [TopologicalSpace X] {φ : ℂ → X}
    (hφ : Continuous fun θ ↦ φ (circleMap 0 1 θ)) :
    Continuous fun x : AddCircle (2 * π) ↦ φ (toCircle x) := by
  refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
  simpa [Function.comp_def, coe_toCircle_coe_eq_circleMap] using hφ

/-- **Fourier series on the unit circle.** If `θ ↦ φ(e^{iθ})` is continuous with summable Fourier
coefficients `c n` on `[0, 2π]`, then `∑ c n w ^ n = φ w` at every point `w` of the unit circle. -/
theorem hasSum_fourierCoeffOn_circleMap_mul_zpow {φ : ℂ → ℂ}
    (hφ : Continuous fun θ ↦ φ (circleMap 0 1 θ))
    (hs : Summable fun n : ℤ ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ φ (circleMap 0 1
        θ)) n)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    HasSum (fun n : ℤ ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ φ (circleMap 0 1 θ)) n *
        w ^ n)
      (φ w) := by
  have hs' : Summable (AddCircle.fourierCoeff fun x : AddCircle (2 * π) ↦ φ (toCircle x)) := by
    convert hs using 1
    exact funext (fourierCoeff_comp_toCircle φ)
  have := AddCircle.hasSum_fourier_series_apply_of_summable
    (f := ⟨fun x ↦ φ (toCircle x), continuous_comp_toCircle hφ⟩) hs'
    ((arg w : ℝ) : AddCircle (2 * π))
  simpa only [ContinuousMap.coe_mk, fourierCoeff_comp_toCircle,
    fourier_apply_eq_coe_toCircle_zpow, toCircle_arg_of_mem_sphere hw, smul_eq_mul] using this

end UnitCircle

end TauCeti
