/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Mean oscillation about the average

Measuring the mean oscillation of a function about its own average rather than about a constant
`c` costs at most a factor `2`: `⨍_s ‖f - f_s‖ ≤ 2 ⨍_s ‖f - c‖`. So a bound on the oscillation
about any convenient constant gives one about the average, the form used by the John–Nirenberg
inequality. The same factor-`2` comparison holds for the `Lᵖ` deviation on a set of finite measure
(`1 ≤ p ≤ ∞`), and for the `L^γ` (`1 ≤ γ`) Bochner and lower integrals:
`∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ` and `⨍_s ‖f - f_s‖^γ ≤ 2^γ ⨍_s ‖f - c‖^γ`.
In square mean this reads `∫_s ‖f - f_s‖² ≤ 4 ∫_s ‖f - c‖²` on a set of finite measure; in a real
inner product space the factor `4` drops to `1`
(`TauCeti.MeasureTheory.Integral.Average.InnerProduct`), and this also holds for the averaged square
deviation: `⨍_s ‖f - f_s‖² ≤ ⨍_s ‖f - c‖²`.

Taking for `c` the average `f'_s` of `f` under a larger measure `ν' ≥ μ`, and enlarging the
measure on the right, compares the mean oscillations under the two measures:
`∫⁻_s ‖f - f_s‖ₑ^γ dμ ≤ 2^γ ∫⁻_s ‖f - f'_s‖ₑ^γ dν'`, with no integrability assumption.

In a real inner product space, the square mean oscillation about the average on a subset `t ⊆ s`
is at most the `L²` mass on `s`: `∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²`. On balls of a finite-dimensional
space with an additive Haar measure, the averaged form is
`⨍_{B(c, t)} ‖g - g_{B(c, t)}‖² ≤ (R / t)^d ⨍_{B(c, R)} ‖g‖²` for `t ≤ R`, with `d` the dimension,
and in any normed space of values the `γ`-th powers satisfy the same bound up to the factor `2^γ`.
If `H = Hh + Hw` on `B(c, R)`, the `L^γ` mean oscillation of `H` on `B(c, t)` is controlled by
that of `Hh` and by `(R / t)^d ⨍_{B(c, R)} ‖Hw‖^γ`.

## Main results

* `TauCeti.setLAverage_enorm_sub_setAverage_le`: the mean oscillation of `f` about its
  average is at most twice its mean oscillation about any constant.
* `TauCeti.eLpNorm_sub_setAverage_le`: the same factor-`2` comparison for the `Lᵖ` deviation on a
  set of finite measure, `1 ≤ p ≤ ∞`.
* `TauCeti.eLpNorm_sub_setAverage_le_two_mul_eLpNorm`,
  `TauCeti.eLpNorm_add_sub_setAverage_le`: on any set, the `Lᵖ` deviation from the average is at
  most twice the `Lᵖ` norm, and it is subadditive.
* `TauCeti.eLpNorm_top_sub_setAverage_le_of_ae_dist_le`: if `f` varies by at most `K` almost
  everywhere on `Ω`, then `‖f - f_s‖_{L^∞(Ω)} ≤ K` for every `s ⊆ Ω` of positive finite measure.
* `TauCeti.setLAverage_enorm_sub_const_eq_top`, `TauCeti.setLAverage_enorm_add_const_sub` and
  `TauCeti.setLAverage_enorm_add_sub_le`: the mean oscillation is infinite off integrability on a
  set of finite measure, ignores constants and is subadditive.
  `TauCeti.setLAverage_enorm_sub_const_rpow_eq_top` is the infinite case for the `p`-th order
  oscillation, `1 ≤ p`.
* `TauCeti.setLAverage_enorm_sub_setAverage_le_add_two_mul`: the mean oscillation on a set is
  Lipschitz for the `L¹` distance on that set.
* `TauCeti.enorm_setAverage_sub_setAverage_le_of_subset`: for nested sets `s ⊆ t` with `μ t ≠ ∞`
  and `μ t ≤ C * μ s`, the averages of `f` over `t` and `s` differ by at most `C` times the mean
  oscillation of `f` on `t`.
* `TauCeti.setLAverage_enorm_sub_setAverage_le_of_subset`: for nested sets `s ⊆ t` with
  `μ t ≤ C * μ s`, the mean deviation of `f` on `t` from its average over `s` is at most
  `(1 + C)` times its mean oscillation on `t`.
* `TauCeti.setLAverage_enorm_sub_setAverage_congr_ae`,
  `TauCeti.setLAverage_enorm_const_smul_sub_setAverage`: the mean oscillation depends only on the
  a.e. class of `f` and is homogeneous.
* `TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero`: on a set of
  finite measure, a function with zero mean oscillation is a.e. equal to its average there.
* `TauCeti.setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage`,
  `TauCeti.setLAverage_setLAverage_enorm_sub_le`: the mean oscillation of `f` on `s` and the
  average of `‖f x - f y‖ₑ` over pairs of points of `s` agree up to a factor `2`.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le`: the square mean oscillation of `f` about its
  average is at most four times its square mean oscillation about any constant.
* `TauCeti.setLAverage_enorm_sub_setAverage_le_two_mul_iInf`:
  `⨍_s ‖f - f_s‖ ≤ 2 inf_c ⨍_s ‖f - c‖`, without integrability.
* `TauCeti.setIntegral_norm_sub_setAverage_le_two_mul`: `∫_s ‖f - f_s‖ ≤ 2 ∫_s ‖f - c‖`.
* `TauCeti.setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul`,
  `TauCeti.setLIntegral_enorm_sub_setAverage_le_two_mul`:
  `∫⁻_s ‖f - f_s‖^γ ≤ 2^γ ∫⁻_s ‖f - c‖^γ` for `1 ≤ γ`, and its case `γ = 1`, for measurable `f`.
* `TauCeti.lintegral_enorm_sub_integral_pow_le`: centering an a.e.-strongly measurable random vector
  multiplies its `n`-th moment by at most `2 ^ n`: `𝔼 ‖Z - 𝔼 Z‖ ^ n ≤ 2 ^ n 𝔼 ‖Z‖ ^ n`.
* `TauCeti.setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul`:
  `∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ` for `1 ≤ γ`.
* `TauCeti.setLIntegral_restrict_enorm_sub_setAverage_le_two_mul`: restricting the measure to any
  set `Ω` costs at most a factor `2`, `∫_{s ∩ Ω} ‖f - f_{s ∩ Ω}‖ ≤ 2 ∫_s ‖f - f_s‖`, with no
  integrability or finiteness assumption.
* `TauCeti.setLIntegral_enorm_sub_setAverage_rpow_le_of_le`: for `1 ≤ p` and measures `ν ≤ ν'`,
  `∫⁻_s ‖f - f_{s,ν}‖ₑ^p dν ≤ 2^p ∫⁻_s ‖f - f_{s,ν'}‖ₑ^p dν'`, with no integrability assumption.
* `TauCeti.rpow_setAverage_norm_le_setAverage_norm_rpow`: Jensen's inequality
  `(⨍_s ‖g‖) ^ γ ≤ ⨍_s ‖g‖ ^ γ` for `γ ≥ 1`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_of_eq_zero`:
  `⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ` for `γ ≥ 1`, with no completeness or measurability
  assumption when `c = 0` whenever the codomain is incomplete or `f` is not a.e. strongly
  measurable on `s`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le`: `⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ`
  for `γ ≥ 1` and a.e. strongly measurable `f` on `s`.
* `TauCeti.setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq`:
  `⨍_s ‖f - f_s‖² ≤ ⨍_s ‖f - c‖²` in a real inner product space.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sq_of_subset`:
  `∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²` for `t ⊆ s`.
* `TauCeti.setAverage_norm_sub_setAverage_sq_le_mul`:
  `⨍_{B(c, t)} ‖g - g_{B(c, t)}‖² ≤ (R / t)^d ⨍_{B(c, R)} ‖g‖²` for `‖g‖²` integrable on
  `B(c, R)` and `0 ≤ t ≤ R`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_mul`: for `1 ≤ γ`, `‖g‖^γ` integrable on
  `B(c, R)` and `0 ≤ t ≤ R`, `⨍_{B(c, t)} ‖g - g_{B(c, t)}‖^γ ≤ 2^γ (R / t)^d ⨍_{B(c, R)} ‖g‖^γ`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add`: the `L^γ` mean oscillation of a
  sum `H = Hh + Hw` on `B(c, t)` is at most `2^γ 2^(γ - 1)` times that of `Hh` plus
  `(R / t)^d ⨍_{B(c, R)} ‖Hw‖^γ`, for `0 ≤ t ≤ R`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {s : Set X}

/-- The mean oscillation of `f` on `s` about its own average is at most twice its mean oscillation
about any constant `c`: `⨍_s ‖f - f_s‖ ≤ 2 ⨍_s ‖f - c‖`. -/
theorem setLAverage_enorm_sub_setAverage_le (hf : IntegrableOn f s μ) (c : F) :
    ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ 2 * ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  have heq : (⨍ y in s, f y ∂μ) - c = ⨍ y in s, (f y - c) ∂μ := by
    rw [setAverage_fun_sub hf (integrableOn_const htop), setAverage_const h0 htop]
  calc ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ x in s, (‖f x - c‖ₑ + ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ) ∂μ := by
        refine setLAverage_mono_ae s (.of_forall fun x => ?_)
        calc ‖f x - ⨍ y in s, f y ∂μ‖ₑ = ‖(f x - c) - ((⨍ y in s, f y ∂μ) - c)‖ₑ := by
              congr 1; abel
          _ ≤ ‖f x - c‖ₑ + ‖(⨍ y in s, f y ∂μ) - c‖ₑ := eNorm_sub_le
          _ ≤ ‖f x - c‖ₑ + ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ := by
            rw [heq]
            gcongr
            exact enorm_setAverage_le_setLAverage μ _ s
    _ = 2 * ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
        rw [setLAverage_eq μ (fun x => ‖f x - c‖ₑ + ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ) s,
          lintegral_add_right _ measurable_const, setLIntegral_const,
          ENNReal.add_div, ENNReal.mul_div_cancel_right h0 htop, ← setLAverage_eq, two_mul]

/-- The `Lᵖ` deviation of `f` from its average over a set `s` of finite measure is at most twice
its `Lᵖ` deviation from any constant `c`: `‖f - f_s‖_{Lᵖ(s)} ≤ 2 ‖f - c‖_{Lᵖ(s)}` for
`1 ≤ p ≤ ∞`. -/
theorem eLpNorm_sub_setAverage_le (hs : μ s ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (c : F) :
    eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s) ≤
      2 * eLpNorm (fun x ↦ f x - c) p (μ.restrict s) := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  set N := eLpNorm (fun x ↦ f x - c) p (μ.restrict s)
  rcases eq_or_ne N ∞ with hN | hN
  · simp [hN]
  -- A finite `Lᵖ` deviation from `c` makes `f` integrable on `s`, so `f_s - c` is the average of
  -- `f - c`, which Hölder's inequality bounds by `N`.
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hg : MemLp (fun x ↦ f x - c) p (μ.restrict s) :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 (lt_top_iff_ne_top.2 hN)
  have hfi : IntegrableOn f s μ :=
    ((hg.integrable hp).add (integrable_const c)).congr (.of_forall fun x ↦ by simp)
  have heq : (⨍ y in s, f y ∂μ) - c = ⨍ y in s, (f y - c) ∂μ := by
    rw [setAverage_fun_sub hfi (integrableOn_const hs), setAverage_const h0 hs]
  have hcancel : μ s ^ (-(p.toReal)⁻¹) * μ s ^ (1 / p.toReal) = 1 := by
    rw [← ENNReal.rpow_add _ _ h0 hs, one_div, neg_add_cancel, ENNReal.rpow_zero]
  calc eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s)
      = eLpNorm ((fun x ↦ f x - c) - fun _ ↦ ⨍ y in s, (f y - c) ∂μ) p (μ.restrict s) := by
        congr 1
        ext x
        simp [← heq]
    _ ≤ N + eLpNorm (fun _ ↦ ⨍ y in s, (f y - c) ∂μ) p (μ.restrict s) := eLpNorm_sub_le hp
    _ = N + ‖⨍ y in s, (f y - c) ∂μ‖ₑ * μ s ^ (1 / p.toReal) := by
        rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (by simpa using h0),
          Measure.restrict_apply_univ]
    _ ≤ N + μ s ^ (-(p.toReal)⁻¹) * N * μ s ^ (1 / p.toReal) := by
        gcongr
        exact enorm_setAverage_le hp
    _ = 2 * N := by rw [mul_comm _ N, mul_assoc, hcancel, mul_one, two_mul]

omit [CompleteSpace F] in
/-- The `Lᵖ` deviation of `f` from its average over a set `s` is at most twice its `Lᵖ` norm on `s`:
`‖f - f_s‖_{Lᵖ(s)} ≤ 2 ‖f‖_{Lᵖ(s)}` for `1 ≤ p ≤ ∞`. No integrability of `f`, finiteness of `μ s` or
completeness of the codomain is needed. -/
theorem eLpNorm_sub_setAverage_le_two_mul_eLpNorm (μ : Measure X) (f : X → F) (s : Set X)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s) ≤
      2 * eLpNorm f p (μ.restrict s) := by
  by_cases h : CompleteSpace F ∧ μ s ≠ ∞
  · obtain ⟨_, hs⟩ := h
    simpa using eLpNorm_sub_setAverage_le (f := f) hs hp 0
  · -- Otherwise the average is zero by convention.
    have havg : ⨍ y in s, f y ∂μ = 0 := by
      rcases not_and_or.1 h with h | h
      · exact average_of_not_completeSpace h
      · simp [setAverage_eq, measureReal_def, not_ne_iff.1 h]
    simpa [havg] using le_mul_of_one_le_left' one_le_two

omit [CompleteSpace F] in
/-- The `Lᵖ` deviation from the average over a set `s` is subadditive: for `1 ≤ p ≤ ∞`, that of
`f + g` is at most the sum of those of `f` and `g`. No measurability or integrability is needed. -/
theorem eLpNorm_add_sub_setAverage_le (μ : Measure X) (f g : X → F) (s : Set X) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ (f + g) x - ⨍ y in s, (f + g) y ∂μ) p (μ.restrict s) ≤
      eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s) +
        eLpNorm (fun x ↦ g x - ⨍ y in s, g y ∂μ) p (μ.restrict s) := by
  -- Off integrability on a set of finite measure, a deviation on the right is already infinite.
  have hint (hs : μ s ≠ ∞) {h : X → F} (hh : ¬IntegrableOn h s μ) (c : F) :
      eLpNorm (fun x ↦ h x - c) p (μ.restrict s) = ∞ := by
    have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
    by_contra hN
    have hm : MemLp (fun x ↦ h x - c) p (μ.restrict s) :=
      memLp_iff_eLpNorm_of_isFiniteMeasure.2 (lt_top_iff_ne_top.2 hN)
    exact hh (((hm.integrable hp).add (integrable_const c)).congr (.of_forall fun x ↦ by simp))
  have hadd (havg : ⨍ y in s, (f + g) y ∂μ = ⨍ y in s, f y ∂μ + ⨍ y in s, g y ∂μ) :
      eLpNorm (fun x ↦ (f + g) x - ⨍ y in s, (f + g) y ∂μ) p (μ.restrict s) ≤
        eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s) +
          eLpNorm (fun x ↦ g x - ⨍ y in s, g y ∂μ) p (μ.restrict s) := by
    refine le_of_eq_of_le ?_ (eLpNorm_add_le hp)
    congr 1
    ext x
    rw [havg, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  rcases eq_or_ne (μ s) ∞ with hs | hs
  · exact hadd (by simp [setAverage_eq, measureReal_def, hs])
  by_cases hfs : IntegrableOn f s μ
  swap
  · simp [hint hs hfs]
  by_cases hgs : IntegrableOn g s μ
  swap
  · simp [hint hs hgs]
  exact hadd (average_add hfs hgs)

/-- **From oscillation to the `L^∞` deviation from a mean.** If `f` varies by at most `K` almost
everywhere on `Ω`, then it deviates from its average over any set `s ⊆ Ω` of positive finite
measure by at most `K`, almost everywhere on `Ω`: `‖f - f_s‖_{L^∞(Ω)} ≤ K`. -/
theorem eLpNorm_top_sub_setAverage_le_of_ae_dist_le {Ω : Set X} {K : ℝ}
    (hK : ∀ᵐ x ∂μ.restrict Ω, ∀ᵐ y ∂μ.restrict Ω, dist (f x) (f y) ≤ K)
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) (hsΩ : s ⊆ Ω) (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞) :
    eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) ∞ (μ.restrict Ω) ≤ ENNReal.ofReal K := by
  -- Some value `f x₀` is within `K` of `f` almost everywhere on `s`, so `f` is integrable there.
  have : (ae (μ.restrict Ω)).NeBot :=
    ae_restrict_neBot.2 fun h ↦ hs0 (measure_mono_null hsΩ h)
  obtain ⟨x₀, hx₀⟩ := hK.exists
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hfs : IntegrableOn f s μ :=
    Integrable.of_bound (hf.mono_measure (Measure.restrict_mono hsΩ le_rfl)) (‖f x₀‖ + K)
      ((ae_restrict_of_ae_restrict_of_subset hsΩ hx₀).mono fun y hy ↦
        norm_le_of_mem_closedBall (Metric.mem_closedBall'.2 hy))
  refine (eLpNorm_exponent_top (hf.sub aestronglyMeasurable_const)).trans_le
    (eLpNormEssSup_le_of_ae_bound (hK.mono fun x hx ↦ ?_))
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm, ← Metric.mem_closedBall]
  exact (convex_closedBall _ _).set_average_mem Metric.isClosed_closedBall hs0 hs
    ((ae_restrict_of_ae_restrict_of_subset hsΩ hx).mono fun y hy ↦
      Metric.mem_closedBall'.2 hy) hfs

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- On a set of finite measure, the average of `‖f - b‖ₑ` is infinite for an `f` that is a.e.
strongly measurable but not integrable there, whatever the constant `b`. -/
theorem setLAverage_enorm_sub_const_eq_top (hf : AEStronglyMeasurable f (μ.restrict s))
    (hs : μ s ≠ ∞)
    (hfs : ¬IntegrableOn f s μ) (b : F) :
    ⨍⁻ y in s, ‖f y - b‖ₑ ∂μ = ∞ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hint : ∫⁻ y in s, ‖f y - b‖ₑ ∂μ = ∞ := by
    by_contra h
    have hsub : IntegrableOn (fun y => f y - b) s μ :=
      ⟨hf.sub aestronglyMeasurable_const,
        hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 h)⟩
    simp_rw [sub_eq_add_neg] at hsub
    exact hfs (integrable_add_const_iff.1 hsub)
  rw [setLAverage_eq, hint, ENNReal.top_div_of_ne_top hs]

/-- The mean oscillation of an a.e. strongly measurable `f` on `s` about its own average is at most
twice the infimum over all constants `c` of its mean deviation from `c`. No integrability is
assumed: if `f` is not integrable on a set `s` of finite measure, the right-hand side is infinite.
-/
theorem setLAverage_enorm_sub_setAverage_le_two_mul_iInf
    (hf : AEStronglyMeasurable f (μ.restrict s)) :
    ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ 2 * ⨅ c : F, ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  rw [ENNReal.mul_iInf (by simp)]
  refine le_iInf fun c ↦ ?_
  by_cases hfs : IntegrableOn f s μ
  · exact setLAverage_enorm_sub_setAverage_le hfs c
  · simp [setLAverage_enorm_sub_const_eq_top hf htop hfs c]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- For `1 ≤ p`, on a set of finite measure, the average of `‖f - b‖ₑ ^ p` is infinite for an `f`
that is a.e. strongly measurable but not integrable there, whatever the constant `b`: by Jensen's
inequality it dominates the `p`-th power of the average of `‖f - b‖ₑ`, which is infinite. -/
theorem setLAverage_enorm_sub_const_rpow_eq_top {p : ℝ} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (hs : μ s ≠ ∞) (hfs : ¬IntegrableOn f s μ)
    (b : F) : ⨍⁻ y in s, ‖f y - b‖ₑ ^ p ∂μ = ∞ := by
  have h := rpow_laverage_le_laverage_rpow (μ := μ.restrict s) (u := fun y => ‖f y - b‖ₑ) hp
  rwa [setLAverage_enorm_sub_const_eq_top hf hs hfs, ENNReal.top_rpow_of_pos (by linarith),
    top_le_iff] at h

/-- The mean oscillation of `f + b` on a set is that of `f`, for a constant `b`. -/
theorem setLAverage_enorm_add_const_sub (hf : AEStronglyMeasurable f (μ.restrict s)) (b : F) :
    ⨍⁻ y in s, ‖f y + b - ⨍ z in s, (f z + b) ∂μ‖ₑ ∂μ =
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 htop
  by_cases hfs : IntegrableOn f s μ
  · have havg : ⨍ z in s, (f z + b) ∂μ = ⨍ z in s, f z ∂μ + b := by
      have h := average_add hfs (integrable_const b)
      simp only [Pi.add_apply] at h
      rw [h, setAverage_const h0 htop]
    simp_rw [havg, add_sub_add_right_eq_sub]
  · have hfbs : ¬IntegrableOn (fun y => f y + b) s μ := fun h =>
      hfs (integrable_add_const_iff.1 h)
    rw [setLAverage_enorm_sub_const_eq_top hf htop hfs,
      setLAverage_enorm_sub_const_eq_top (f := fun y => f y + b)
        (hf.add aestronglyMeasurable_const) htop hfbs]

omit [CompleteSpace F] in
/-- The mean oscillation of `f + g` on a set is at most the sum of those of `f` and `g`. -/
theorem setLAverage_enorm_add_sub_le {g : X → F} (hf : AEStronglyMeasurable f (μ.restrict s))
    (hg : AEStronglyMeasurable g (μ.restrict s)) :
    ⨍⁻ y in s, ‖f y + g y - ⨍ z in s, (f z + g z) ∂μ‖ₑ ∂μ ≤
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ + ⨍⁻ y in s, ‖g y - ⨍ z in s, g z ∂μ‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  -- Off integrability, one of the oscillations on the right is already infinite.
  by_cases hfs : IntegrableOn f s μ
  swap
  · simp [setLAverage_enorm_sub_const_eq_top hf htop hfs]
  by_cases hgs : IntegrableOn g s μ
  swap
  · simp [setLAverage_enorm_sub_const_eq_top hg htop hgs]
  have havg : ⨍ z in s, (f z + g z) ∂μ = ⨍ z in s, f z ∂μ + ⨍ z in s, g z ∂μ :=
    average_add hfs hgs
  rw [havg, setLAverage_eq, setLAverage_eq, setLAverage_eq, ← ENNReal.add_div]
  gcongr
  calc ∫⁻ y in s, ‖f y + g y - (⨍ z in s, f z ∂μ + ⨍ z in s, g z ∂μ)‖ₑ ∂μ
      ≤ ∫⁻ y in s, (‖f y - ⨍ z in s, f z ∂μ‖ₑ + ‖g y - ⨍ z in s, g z ∂μ‖ₑ) ∂μ :=
        lintegral_mono fun y => by
          rw [add_sub_add_comm]
          exact eNorm_add_le _ _
    _ = _ := lintegral_add_left' (hf.sub aestronglyMeasurable_const).eNorm _

/-- The mean oscillation of `g` on a set is at most that of `f` plus twice the mean of `‖g - f‖`:
the mean oscillation on a set is Lipschitz for the `L¹` distance on that set. -/
theorem setLAverage_enorm_sub_setAverage_le_add_two_mul {g : X → F} (hf : IntegrableOn f s μ)
    (hg : IntegrableOn g s μ) :
    ⨍⁻ y in s, ‖g y - ⨍ z in s, g z ∂μ‖ₑ ∂μ ≤
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ + 2 * ⨍⁻ y in s, ‖g y - f y‖ₑ ∂μ := by
  have h := setLAverage_enorm_add_sub_le (μ := μ) (s := s) hf.aestronglyMeasurable
    (hg.sub hf).aestronglyMeasurable
  simp only [Pi.sub_apply, add_sub_cancel] at h
  refine h.trans (add_le_add le_rfl ?_)
  simpa using setLAverage_enorm_sub_setAverage_le (hg.sub hf) 0

omit [CompleteSpace F] in
/-- If `s ⊆ t` with `μ t` finite and `μ t ≤ C * μ s`, the averages of `f` over `t` and `s` differ
by at most `C` times the mean oscillation of `f` on `t`. -/
theorem enorm_setAverage_sub_setAverage_le_of_subset {t : Set X} {C : ℝ≥0∞}
    (hst : s ⊆ t) (ht : μ t ≠ ∞) (hC : μ t ≤ C * μ s) :
    ‖(⨍ w in t, f w ∂μ) - ⨍ w in s, f w ∂μ‖ₑ ≤
      C * ⨍⁻ z in t, ‖f z - ⨍ w in t, f w ∂μ‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · have h'0 : μ t = 0 := nonpos_iff_eq_zero.1 (by simpa [h0] using hC)
    simp [Measure.restrict_eq_zero.2 h0, Measure.restrict_eq_zero.2 h'0]
  by_cases hF : CompleteSpace F
  · by_cases hfi : IntegrableOn f s μ
    · rw [eNorm_sub_rev]
      exact (enorm_setAverage_sub_le_of_subset hst h0 ht hfi.aestronglyMeasurable _).trans
        (mul_le_mul_left (ENNReal.div_le_of_le_mul hC) _)
    · have hfi' : ¬ IntegrableOn f t μ := fun h ↦ hfi (h.mono_set hst)
      simp [average_undef hfi, average_undef hfi']
  · simp [average_of_not_completeSpace hF]

omit [CompleteSpace F] in
/-- If `s ⊆ t` with `μ t ≤ C * μ s`, the mean deviation of `f` on `t` from its average over `s`
is at most `(1 + C)` times its mean oscillation on `t`. -/
theorem setLAverage_enorm_sub_setAverage_le_of_subset {t : Set X} {C : ℝ≥0∞}
    (hst : s ⊆ t) (hC : μ t ≤ C * μ s) :
    ⨍⁻ z in t, ‖f z - ⨍ w in s, f w ∂μ‖ₑ ∂μ ≤
      (1 + C) * ⨍⁻ z in t, ‖f z - ⨍ w in t, f w ∂μ‖ₑ ∂μ := by
  by_cases hμt : μ t = ∞
  · simp [setLAverage_eq, hμt]
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · have h'0 : μ t = 0 := nonpos_iff_eq_zero.1 (by simpa [h0] using hC)
    simp [Measure.restrict_eq_zero.2 h'0]
  have h'0 : μ t ≠ 0 := fun h ↦ h0 (measure_mono_null hst h)
  set osc := ⨍⁻ z in t, ‖f z - ⨍ w in t, f w ∂μ‖ₑ ∂μ
  calc ⨍⁻ z in t, ‖f z - ⨍ w in s, f w ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ z in t, (‖f z - ⨍ w in t, f w ∂μ‖ₑ +
          ‖(⨍ w in t, f w ∂μ) - ⨍ w in s, f w ∂μ‖ₑ) ∂μ :=
        laverage_mono_ae (.of_forall fun z ↦ eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _)
    _ = osc + ‖(⨍ w in t, f w ∂μ) - ⨍ w in s, f w ∂μ‖ₑ :=
        setLAverage_add_const h'0 hμt _ _
    _ ≤ osc + C * osc :=
        add_le_add le_rfl (enorm_setAverage_sub_setAverage_le_of_subset hst hμt hC)
    _ = (1 + C) * osc := by ring

omit [CompleteSpace F] in
/-- The mean oscillation of `f` on a set depends only on the a.e. class of `f`. -/
theorem setLAverage_enorm_sub_setAverage_congr_ae {g : X → F} (h : f =ᵐ[μ] g) (s : Set X) :
    ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ = ⨍⁻ y in s, ‖g y - ⨍ z in s, g z ∂μ‖ₑ ∂μ := by
  have hs : f =ᵐ[μ.restrict s] g := ae_restrict_of_ae h
  rw [average_congr hs]
  exact laverage_congr (hs.mono fun y hy => by simp only [hy])

omit [CompleteSpace F] in
/-- The mean oscillation of `k • f` on a set is `‖k‖ₑ` times that of `f`. -/
theorem setLAverage_enorm_const_smul_sub_setAverage {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 F] [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (k : 𝕜) (s : Set X) :
    ⨍⁻ y in s, ‖k • f y - ⨍ z in s, k • f z ∂μ‖ₑ ∂μ =
      ‖k‖ₑ * ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ := by
  have havg : ⨍ z in s, k • f z ∂μ = k • ⨍ z in s, f z ∂μ := integral_smul k f
  simp_rw [havg, ← smul_sub, eNorm_smul, setLAverage_eq,
    lintegral_const_mul' _ _ eNorm_ne_top, mul_div_assoc]

omit [CompleteSpace F] in
/-- On a set of finite measure, an a.e. strongly measurable `f` with zero mean oscillation agrees
a.e. on the set with its average. -/
theorem ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
    (hf : AEStronglyMeasurable f (μ.restrict s)) (hs : μ s ≠ ∞)
    (h : ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ = 0) :
    ∀ᵐ y ∂μ.restrict s, f y = ⨍ z in s, f z ∂μ := by
  rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at h
  refine h.elim (fun h => ?_) fun h => absurd h hs
  filter_upwards [(lintegral_eq_zero_iff' (hf.sub aestronglyMeasurable_const).eNorm).1 h] with y hy
  exact sub_eq_zero.1 (eNorm_eq_zero.1 hy)

/-- The mean oscillation of `f` on `s` is at most the average of `‖f x - f y‖ₑ` over pairs of
points of `s`. No integrability is assumed. -/
theorem setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage
    (hf : AEStronglyMeasurable f (μ.restrict s)) :
    ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ ⨍⁻ x in s, ⨍⁻ y in s, ‖f x - f y‖ₑ ∂μ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ⊤ with htop | htop
  · simp [setLAverage_eq, htop]
  refine setLAverage_mono_ae s (ae_of_all _ fun x => ?_)
  dsimp only
  rw [eNorm_sub_rev, laverage_congr (ae_of_all _ fun y => eNorm_sub_rev (f x) (f y))]
  exact enorm_setAverage_sub_le_setLAverage hf h0 htop (f x)

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The average of `‖f x - f y‖ₑ` over pairs of points of `s` is at most twice the mean
deviation of `f` from any constant `m` on `s`; for `m` the average of `f`, twice the mean
oscillation of `f` on `s`. -/
theorem setLAverage_setLAverage_enorm_sub_le (m : F) :
    ⨍⁻ x in s, ⨍⁻ y in s, ‖f x - f y‖ₑ ∂μ ∂μ ≤ 2 * ⨍⁻ x in s, ‖f x - m‖ₑ ∂μ := by
  set A := ⨍⁻ x in s, ‖f x - m‖ₑ ∂μ with hA
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ⊤ with htop | htop
  · simp [setLAverage_eq, htop]
  have hadd (c : ℝ≥0∞) : ⨍⁻ x in s, (c + ‖f x - m‖ₑ) ∂μ = c + A := by
    rw [setLAverage_eq, lintegral_add_left' aemeasurable_const, setLIntegral_const,
      ENNReal.add_div, ENNReal.mul_div_cancel_right h0 htop, hA, setLAverage_eq]
  calc ⨍⁻ x in s, ⨍⁻ y in s, ‖f x - f y‖ₑ ∂μ ∂μ
      ≤ ⨍⁻ x in s, (‖f x - m‖ₑ + A) ∂μ := by
        refine setLAverage_mono_ae s (ae_of_all _ fun x => ?_)
        dsimp only
        rw [← hadd]
        refine setLAverage_mono_ae s (ae_of_all _ fun y => ?_)
        dsimp only
        rw [← sub_sub_sub_cancel_right (f x) (f y) m]
        exact eNorm_sub_le
    _ = A + A := by simp_rw [add_comm _ A, hadd]
    _ = 2 * A := (two_mul A).symm

/-- The square mean oscillation of `f` on a set `s` of finite measure about its own average is at
most four times its square mean oscillation about any constant `c`:
`∫_s ‖f - f_s‖² ≤ 4 ∫_s ‖f - c‖²`. -/
theorem setIntegral_norm_sub_setAverage_sq_le (hs : μ s ≠ ⊤) (hf : IntegrableOn f s μ) {c : F}
    (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ 2) s μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ ≤ 4 * ∫ x in s, ‖f x - c‖ ^ 2 ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hm : 0 < μ.real s := ENNReal.toReal_pos h0 hs
  set a := ‖(⨍ y in s, f y ∂μ) - c‖
  set J := ∫ x in s, ‖f x - c‖ ^ 2 ∂μ
  -- The average lies within the mean of `‖f - c‖` of `c`, and Jensen's inequality bounds the
  -- square of that mean by the mean of `‖f - c‖²`, so `μ s * a² ≤ J`.
  have ha : a ≤ ⨍ x in s, ‖f x - c‖ ∂μ := by
    simpa [div_self hm.ne'] using norm_setAverage_sub_le_of_subset subset_rfl h0 hs hf c
  have hJ : (⨍ x in s, ‖f x - c‖ ∂μ) ^ 2 ≤ ⨍ x in s, ‖f x - c‖ ^ 2 ∂μ :=
    sq_setAverage_norm_le_setAverage_norm_sq hfc
  have haJ : μ.real s * a ^ 2 ≤ J := by
    calc μ.real s * a ^ 2 ≤ μ.real s * ⨍ x in s, ‖f x - c‖ ^ 2 ∂μ := by
          gcongr
          exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans hJ
      _ = J := by rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  -- Pointwise, `‖f x - f_s‖² ≤ 2 ‖f x - c‖² + 2 a²`.
  calc ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ
      ≤ ∫ x in s, (2 * ‖f x - c‖ ^ 2 + 2 * a ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
          ((hfc.const_mul 2).add (integrableOn_const hs)) (ae_of_all _ fun x ↦ ?_)
        have htri : ‖f x - ⨍ y in s, f y ∂μ‖ ≤ ‖f x - c‖ + a := by
          calc ‖f x - ⨍ y in s, f y ∂μ‖ = ‖(f x - c) - ((⨍ y in s, f y ∂μ) - c)‖ := by
                congr 1; abel
            _ ≤ ‖f x - c‖ + a := norm_sub_le _ _
        have h0' : 0 ≤ ‖f x - ⨍ y in s, f y ∂μ‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖f x - c‖ - a)]
    _ = 2 * J + 2 * (μ.real s * a ^ 2) := by
        rw [integral_add (hfc.const_mul 2) (integrableOn_const hs), integral_const_mul,
          setIntegral_const, smul_eq_mul]
        ring
    _ ≤ 4 * J := by linarith

/-- **The `L^γ` mean oscillation about the average.** On a set `s` of finite measure, for
`1 ≤ γ`, `∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ` for every constant `c` with `‖f - c‖^γ` integrable
on `s`, where `f_s` is the average of `f` over `s`. -/
theorem setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul (hs : μ s ≠ ⊤) {γ : ℝ} (hγ : 1 ≤ γ)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F)
    (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ γ) s μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ∫ x in s, ‖f x - c‖ ^ γ ∂μ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  -- `∫_s ‖g‖^γ` is the real part of `‖g‖_{L^γ(s)}^γ`, the `L¹` norm of `‖g‖^γ`.
  have hconv : ∀ g : X → F, AEStronglyMeasurable g (μ.restrict s) →
      eLpNorm (fun x ↦ ‖g x‖ ^ γ) 1 (μ.restrict s) =
          eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ ∧
        ∫ x in s, ‖g x‖ ^ γ ∂μ = (eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ).toReal :=
    fun g hg ↦ by
      have h := eLpNorm_norm_rpow (p := 1) g hg hγ0
      rw [one_mul] at h
      refine ⟨h, ?_⟩
      have hm := (hg.norm.aemeasurable.pow_const γ).aestronglyMeasurable
      rw [← h, eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ)]
  have ha := hconv (fun x ↦ f x - ⨍ y in s, f y ∂μ) (hf.sub aestronglyMeasurable_const)
  have hc := hconv (fun x ↦ f x - c) (hf.sub aestronglyMeasurable_const)
  -- The `Lᵖ` comparison at `p = γ`, raised to the power `γ`.
  have h := ENNReal.rpow_le_rpow (eLpNorm_sub_setAverage_le (μ := μ) (f := f) hs
    (p := ENNReal.ofReal γ) (by simpa using ENNReal.ofReal_le_ofReal hγ) c) hγ0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hγ0.le] at h
  have hfin : eLpNorm (fun x ↦ f x - c) (ENNReal.ofReal γ) (μ.restrict s) ^ γ ≠ ⊤ := by
    rw [← hc.1]
    exact (memLp_one_iff_integrable.2 hfc).eLpNorm_ne_top
  rw [ha.2, hc.2]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  simp

/-- **The `L^γ` mean oscillation about the average, in lower integrals.** On a set `s` of finite
measure, for `1 ≤ γ` and every constant `c`, `∫⁻_s ‖f - f_s‖^γ ≤ 2^γ ∫⁻_s ‖f - c‖^γ`, where `f_s`
is the average of `f` over `s`. Only measurability of `f` is needed: when `f` is not integrable
on `s`, the right side is infinite. -/
theorem setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul (hs : μ s ≠ ⊤) {γ : ℝ}
    (hγ : 1 ≤ γ) (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F) :
    ∫⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ^ γ ∂μ ≤ 2 ^ γ * ∫⁻ x in s, ‖f x - c‖ₑ ^ γ ∂μ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  -- `∫⁻_s ‖g‖^γ` is `‖g‖_{L^γ(s)}^γ`.
  have hconv : ∀ g : X → F, AEStronglyMeasurable g (μ.restrict s) →
      ∫⁻ x in s, ‖g x‖ₑ ^ γ ∂μ = eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ := fun g hg ↦ by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hγ0).ne' ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hγ0.le, lintegral_rpow_eNorm_eq_rpow_eLpNorm' hγ0]
  rw [hconv (fun x ↦ f x - ⨍ y in s, f y ∂μ) (hf.sub aestronglyMeasurable_const),
    hconv (fun x ↦ f x - c) (hf.sub aestronglyMeasurable_const),
    ← ENNReal.mul_rpow_of_nonneg _ _ hγ0.le]
  exact ENNReal.rpow_le_rpow (eLpNorm_sub_setAverage_le hs
    (by simpa using ENNReal.ofReal_le_ofReal hγ) c) hγ0.le

omit [CompleteSpace F] in
/-- Centering an a.e.-strongly measurable random vector multiplies its `n`-th moment by at most
`2 ^ n`: `∫⁻ a, ‖Z a - ∫ b, Z b ∂μ‖ₑ ^ n ∂μ ≤ 2 ^ n * ∫⁻ a, ‖Z a‖ₑ ^ n ∂μ`. -/
theorem lintegral_enorm_sub_integral_pow_le [IsProbabilityMeasure μ]
    {n : ℕ} {Z : X → F} (hZ : AEStronglyMeasurable Z μ) :
    ∫⁻ a, ‖Z a - ∫ b, Z b ∂μ‖ₑ ^ n ∂μ ≤ (2 : ℝ≥0∞) ^ n * ∫⁻ a, ‖Z a‖ₑ ^ n ∂μ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  by_cases hF : CompleteSpace F
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    have h := setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul
      (μ := μ) (s := Set.univ) (f := Z) (by simp) (γ := (n : ℝ))
      (by exact_mod_cast hn) (by simpa using hZ) 0
    simpa only [Measure.restrict_univ, average_eq_integral, ENNReal.rpow_natCast,
      sub_zero] using h
  · simp only [integral_of_not_completeSpace hF, sub_zero]
    exact le_mul_of_one_le_left' (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2))

omit [CompleteSpace F] in
/-- The integral of the deviation from the average is at most twice the integral of the
extended norm, even for a nonintegrable function or a set of infinite measure. -/
theorem setLIntegral_enorm_sub_setAverage_le_two_mul_setLIntegral (μ : Measure X) (f : X → F)
    (s : Set X) :
    ∫⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ 2 * ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
  refine (lintegral_mono fun _ ↦ eNorm_sub_le).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm _ (μ s), two_mul]
  exact add_le_add le_rfl (measure_mul_enorm_setAverage_le _ _ _)

/-- **The `L¹` mean oscillation about the average, in lower integrals.** On a set `s` of finite
measure, `∫⁻_s ‖f - f_s‖ ≤ 2 ∫⁻_s ‖f - c‖` for every constant `c`, where `f_s` is the average of
`f` over `s`. Only measurability of `f` is needed. -/
theorem setLIntegral_enorm_sub_setAverage_le_two_mul (hs : μ s ≠ ⊤)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F) :
    ∫⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ 2 * ∫⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  simpa using setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul hs le_rfl hf c

/-- **The `L¹` mean oscillation about the average.** On a set `s` of finite measure,
`∫_s ‖f - f_s‖ ≤ 2 ∫_s ‖f - c‖` for every constant `c`, where `f_s` is the average of `f` over
`s`. -/
theorem setIntegral_norm_sub_setAverage_le_two_mul (hs : μ s ≠ ⊤) (hf : IntegrableOn f s μ)
    (c : F) : ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ∂μ ≤ 2 * ∫ x in s, ‖f x - c‖ ∂μ := by
  simpa using setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul hs le_rfl hf.aestronglyMeasurable
    c (by simp_rw [Real.rpow_one]; exact (hf.sub (integrableOn_const hs)).norm)

omit [CompleteSpace F] in
/-- **Restricting the measure costs at most a factor `2` in the mean oscillation.** For any set
`Ω`, the oscillation of `f` on `s` for `μ.restrict Ω`, about its average for `μ.restrict Ω`, is at
most twice its oscillation on `s` for `μ`, about its average for `μ`:
`∫_{s ∩ Ω} ‖f - f_{s ∩ Ω}‖ ≤ 2 ∫_s ‖f - f_s‖`. -/
theorem setLIntegral_restrict_enorm_sub_setAverage_le_two_mul (Ω : Set X) :
    ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ.restrict Ω‖ₑ ∂μ.restrict Ω ≤
      2 * ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ := by
  by_cases hint : (CompleteSpace F ∧ IntegrableOn f s μ) ∧ μ.restrict Ω s ≠ ⊤
  · -- The average over `s` for `μ.restrict Ω` is at least as good a constant as the one for `μ`.
    obtain ⟨⟨_, hint⟩, hfin⟩ := hint
    have hle : (μ.restrict Ω).restrict s ≤ μ.restrict s :=
      Measure.restrict_mono subset_rfl Measure.restrict_le_self
    have hm : AEStronglyMeasurable f ((μ.restrict Ω).restrict s) :=
      hint.restrict.aestronglyMeasurable
    have h := eLpNorm_sub_setAverage_le (f := f) hfin le_rfl (⨍ z in s, f z ∂μ)
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ f y - _) (hm.sub aestronglyMeasurable_const),
      eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ f y - _)
        (hm.sub aestronglyMeasurable_const)] at h
    exact h.trans (by gcongr)
  · -- Otherwise the average over `s` for `μ` vanishes, and the one for `μ.restrict Ω` is at most
    -- the mean of `‖f‖` there.
    have hc : ⨍ z in s, f z ∂μ = 0 := by
      rcases not_and_or.1 hint with h | h
      · exact (not_and_or.1 h).elim average_of_not_completeSpace average_undef
      · have hs : μ s = ⊤ :=
          top_unique ((not_ne_iff.1 h).symm.trans_le (Measure.restrict_apply_le _ _))
        simp [setAverage_eq, measureReal_def, hs]
    rw [hc]
    simp only [sub_zero]
    refine (setLIntegral_enorm_sub_setAverage_le_two_mul_setLIntegral (μ.restrict Ω) f s).trans ?_
    gcongr
    exact Measure.restrict_le_self

/-- **The `p`-th power mean oscillation under a larger measure.** For `p ≥ 1` and measures
`ν ≤ ν'`, `∫⁻_s ‖f - f_{s,ν}‖ₑ^p dν ≤ 2^p ∫⁻_s ‖f - f_{s,ν'}‖ₑ^p dν'`, where `f_{s,ν}` is the
average of `f` over `s` with respect to `ν`: the average is within a factor `2^p` of the best
constant, and the deviation from a fixed constant only grows under the larger measure. No
measurability of `f` or `s` and no finiteness of the measures is needed. -/
theorem setLIntegral_enorm_sub_setAverage_rpow_le_of_le {ν ν' : Measure X} (hν : ν ≤ ν') {p : ℝ}
    (hp : 1 ≤ p) (s : Set X) :
    ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν‖ₑ ^ p ∂ν ≤
      2 ^ p * ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν'‖ₑ ^ p ∂ν' := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmono : ν.restrict s ≤ ν'.restrict s := Measure.restrict_mono subset_rfl hν
  set c := ⨍ z in s, f z ∂ν'
  -- The deviation from the constant `c` only grows under the larger measure.
  refine le_trans ?_ (by gcongr : 2 ^ p * ∫⁻ y in s, ‖f y - c‖ₑ ^ p ∂ν ≤ _)
  -- If both averages vanish, the factor `2 ^ p ≥ 1` suffices.
  have hzero (h0 : ⨍ z in s, f z ∂ν = 0) (hc0 : c = 0) :
      ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν‖ₑ ^ p ∂ν ≤ 2 ^ p * ∫⁻ y in s, ‖f y - c‖ₑ ^ p ∂ν := by
    rw [h0, hc0]
    exact le_mul_of_one_le_left' (ENNReal.one_le_rpow one_le_two hp0)
  by_cases hm : AEStronglyMeasurable f (ν.restrict s)
  swap
  · -- `f` is integrable on `s` for neither measure, so both averages vanish.
    exact hzero (average_undef fun h ↦ hm h.aestronglyMeasurable)
      (average_undef fun h ↦ hm (h.aestronglyMeasurable.mono_measure hmono))
  by_cases hfin : ν s = ⊤
  · -- Averages over sets of infinite measure vanish.
    have hfin' : ν' s = ⊤ := top_unique (hfin ▸ Measure.le_iff'.1 hν _)
    exact hzero (by simp [setAverage_eq, measureReal_def, hfin])
      (by simp [c, setAverage_eq, measureReal_def, hfin'])
  -- The `Lᵖ` comparison with the constant `c`, raised to the power `p`.
  have hpow (g : X → F) (hg : AEStronglyMeasurable g (ν.restrict s)) :
      eLpNorm g (.ofReal p) (ν.restrict s) ^ p = ∫⁻ y in s, ‖g y‖ₑ ^ p ∂ν := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := p.toNNReal) (by simpa using hp0) hg
    rwa [Real.coe_toNNReal _ hp0.le] at h
  rw [← hpow (fun y ↦ f y - ⨍ z in s, f z ∂ν) (hm.sub aestronglyMeasurable_const),
    ← hpow (fun y ↦ f y - c) (hm.sub aestronglyMeasurable_const),
    ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  gcongr
  exact eLpNorm_sub_setAverage_le hfin (ENNReal.one_le_ofReal.2 hp) c

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- **Jensen's inequality for a power of a mean.** For `γ ≥ 1`, if `‖g‖ ^ γ` is integrable on
`s`, then `(⨍_s ‖g‖) ^ γ ≤ ⨍_s ‖g‖ ^ γ`. If `μ s` is `0` or `∞`, both averages are `0`. -/
theorem rpow_setAverage_norm_le_setAverage_norm_rpow {g : X → F} {γ : ℝ} (hγ : 1 ≤ γ)
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ γ) s μ) :
    (⨍ x in s, ‖g x‖ ∂μ) ^ γ ≤ ⨍ x in s, ‖g x‖ ^ γ ∂μ := by
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have ha : 0 ≤ ⨍ x in s, ‖g x‖ ∂μ := average_nonneg fun _ ↦ norm_nonneg _
  have h1 := ENNReal.rpow_le_rpow (enorm_setAverage_le_setLAverage μ (fun x ↦ ‖g x‖) s) hγ0
  simp only [eNorm_norm, Real.eNorm_of_nonneg ha] at h1
  have h := h1.trans ((rpow_laverage_le_laverage_rpow (μ := μ.restrict s)
    (u := fun x ↦ ‖g x‖ₑ) hγ).trans_eq (ofReal_setAverage_norm_rpow hγ0 hg).symm)
  rw [ENNReal.ofReal_rpow_of_nonneg ha hγ0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (average_nonneg fun _ ↦ by positivity)).1 h

omit [CompleteSpace F] in
/-- **The `L^γ` mean oscillation about the average, without completeness or measurability.** For
`1 ≤ γ` and any constant `c` that vanishes whenever the codomain is incomplete or `f` is not a.e.
strongly measurable on `s`, `⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ`. -/
theorem setAverage_norm_sub_setAverage_rpow_le_of_eq_zero {γ : ℝ} (hγ : 1 ≤ γ) (c : F)
    (h0 : ¬ (CompleteSpace F ∧ AEStronglyMeasurable f (μ.restrict s)) → c = 0) :
    ⨍ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ⨍ x in s, ‖f x - c‖ ^ γ ∂μ := by
  by_cases h : CompleteSpace F ∧ AEStronglyMeasurable f (μ.restrict s)
  · obtain ⟨_, hf⟩ := h
    rcases eq_or_ne (μ s) ⊤ with hs | hs
    · simp [setAverage_eq, measureReal_def, hs]
    by_cases hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ γ) s μ
    · rw [setAverage_eq (f := fun x ↦ ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ),
        setAverage_eq (f := fun x ↦ ‖f x - c‖ ^ γ), smul_eq_mul, smul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul hs hγ
        hf c hfc) (inv_nonneg.2 measureReal_nonneg)
    -- Since `f - c = (f - f_s) + (f_s - c)` on a finite-measure set, `‖f - f_s‖ ^ γ` is not
    -- integrable either, so the left-hand average vanishes.
    have hfa : ¬ IntegrableOn (fun x ↦ ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ) s μ := fun hfa ↦ hfc <|
      Integrable.mono'
        ((hfa.add (integrableOn_const (C := ‖(⨍ y in s, f y ∂μ) - c‖ ^ γ) hs)).const_mul
          (2 ^ (γ - 1)))
        ((hf.sub aestronglyMeasurable_const).norm.aemeasurable.pow_const
          γ).aestronglyMeasurable (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact (Real.rpow_le_rpow (norm_nonneg _)
              (by simpa only [sub_add_sub_cancel] using
                norm_add_le (f x - ⨍ y in s, f y ∂μ) ((⨍ y in s, f y ∂μ) - c))
              (zero_le_one.trans hγ)).trans
              (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ))
    rw [average_undef hfa]
    exact mul_nonneg (by positivity) (average_nonneg fun _ ↦ by positivity)
  · rw [(not_and_or.1 h).elim average_of_not_completeSpace
        (fun hm ↦ average_undef fun hi ↦ hm hi.aestronglyMeasurable), h0 h]
    exact le_mul_of_one_le_left (average_nonneg fun _ ↦ by positivity)
      (Real.one_le_rpow one_le_two (zero_le_one.trans hγ))

/-- **The `L^γ` mean oscillation about the average.** For `γ ≥ 1`, an a.e. strongly measurable
function `f` on `s`, and every constant `c`, `⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ`, where
`f_s` is the average of `f` over `s`. -/
theorem setAverage_norm_sub_setAverage_rpow_le (hf : AEStronglyMeasurable f (μ.restrict s))
    {γ : ℝ} (hγ : 1 ≤ γ) (c : F) :
    ⨍ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ⨍ x in s, ‖f x - c‖ ^ γ ∂μ :=
  setAverage_norm_sub_setAverage_rpow_le_of_eq_zero hγ c fun h ↦ absurd ⟨‹_›, hf⟩ h

/-- In a real inner product space, the average of `g` over a set `s` of finite measure minimizes
the averaged square deviation: `⨍_s ‖g - g_s‖² ≤ ⨍_s ‖g - c‖²` for every constant `c`. -/
theorem setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : X → E} (hs : μ s ≠ ⊤)
    (hg : IntegrableOn g s μ) {c : E} (hgc : IntegrableOn (fun x ↦ ‖g x - c‖ ^ 2) s μ) :
    ⨍ x in s, ‖g x - ⨍ y in s, g y ∂μ‖ ^ 2 ∂μ ≤ ⨍ x in s, ‖g x - c‖ ^ 2 ∂μ := by
  rw [setAverage_eq (f := fun x ↦ ‖g x - ⨍ y in s, g y ∂μ‖ ^ 2),
    setAverage_eq (f := fun x ↦ ‖g x - c‖ ^ 2), smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq hs hg hgc) (by positivity)

/-- **The square mean oscillation on a subset is at most the `L²` mass.** In a real inner product
space, for `f` square integrable on a set `s` and `t ⊆ s` of finite measure, the square mean
oscillation of `f` about its average over `t` is at most the `L²` mass of `f` over `s`:
`∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²`. -/
theorem setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sq_of_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : X → E} {t : Set X}
    (hg : MemLp g 2 (μ.restrict s)) (hts : t ⊆ s) (ht : μ t ≠ ⊤) :
    ∫ x in t, ‖g x - ⨍ y in t, g y ∂μ‖ ^ 2 ∂μ ≤ ∫ x in s, ‖g x‖ ^ 2 ∂μ := by
  have h := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq ht
    (hg.integrableOn_of_subset one_le_two hts ht) (hg.integrableOn_norm_sub_sq_of_subset hts ht 0)
  simp only [sub_zero] at h
  exact h.trans (setIntegral_mono_set (hg.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hts))

open Metric Module in
/-- **The trivial bound for the mean oscillation on a smaller ball.** In a finite-dimensional real
normed space with an additive Haar measure `μ`, the square mean oscillation of a function `g` with
values in a real inner product space, with `‖g‖²` integrable on `B(c, R)`, on `B(c, t)` is at most
`(R / t)^d` times the average of `‖g‖²` over `B(c, R)`, for `0 ≤ t ≤ R` and `d` the dimension. -/
theorem setAverage_norm_sub_setAverage_sq_le_mul {Y E : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Y → E} {c : Y} {t R : ℝ} (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (ball c R) μ)
    (ht : 0 ≤ t) (htR : t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ 2 ∂μ ≤
      (R / t) ^ finrank ℝ Y * ⨍ x in ball c R, ‖g x‖ ^ 2 ∂μ := by
  have hsub : ball c t ⊆ ball c R := ball_subset_ball htR
  have hle : ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ 2 ∂μ ≤
      ⨍ x in ball c t, ‖g x‖ ^ 2 ∂μ := by
    by_cases h : CompleteSpace E ∧ IntegrableOn g (ball c t) μ
    · obtain ⟨_, hgt⟩ := h
      simpa only [sub_zero] using
        setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq measure_ball_lt_top.ne hgt
          (c := 0) (by simpa only [sub_zero] using hg.mono_set hsub)
    · simp [(not_and_or.1 h).elim average_of_not_completeSpace average_undef]
  exact hle.trans (μ.setAverage_ball_le_div_pow_mul_setAverage_ball
    (.of_forall fun _ ↦ by positivity) ht hsub hg)

omit [CompleteSpace F] in
open Metric Module in
/-- **The trivial bound for the `L^γ` mean oscillation on a smaller ball.** In a finite-dimensional
real normed space with an additive Haar measure `μ`, for `1 ≤ γ` and `‖g‖^γ` integrable on
`B(c, R)`, the `L^γ` mean oscillation of `g` on `B(c, t)` is at most `2^γ (R / t)^d` times the
average of `‖g‖^γ` over `B(c, R)`, for `0 ≤ t ≤ R` and `d` the dimension. -/
theorem setAverage_norm_sub_setAverage_rpow_le_mul {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {g : Y → F} {γ : ℝ} (hγ : 1 ≤ γ) {c : Y} {t R : ℝ}
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ γ) (ball c R) μ) (ht : 0 ≤ t) (htR : t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ γ ∂μ ≤
      2 ^ γ * (R / t) ^ finrank ℝ Y * ⨍ x in ball c R, ‖g x‖ ^ γ ∂μ := by
  have hle : ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ γ ∂μ ≤
      2 ^ γ * ⨍ x in ball c t, ‖g x‖ ^ γ ∂μ := by
    simpa only [sub_zero] using
      setAverage_norm_sub_setAverage_rpow_le_of_eq_zero hγ 0 fun _ ↦ rfl
  refine hle.trans ?_
  rw [mul_assoc]
  gcongr
  exact μ.setAverage_ball_le_div_pow_mul_setAverage_ball (.of_forall fun _ ↦ by positivity) ht
    (ball_subset_ball htR) hg

omit [CompleteSpace F] in
open Metric Module in
/-- **Comparison of mean oscillations in `L^γ` for a sum.** In a finite-dimensional real normed
space with an additive Haar measure `μ`, let `H = Hh + Hw` almost everywhere on `B(c, r)`, with
`Hh` and `Hw` in `L^γ(B(c, r))` and `γ ≥ 1`. Then for `0 ≤ ρ ≤ r` the mean oscillation of `H` in
`L^γ` on `B(c, ρ)` is at most `2^γ 2^(γ - 1)` times the sum of that of `Hh` and of
`(r / ρ)^d ⨍_{B(c, r)} ‖Hw‖^γ`, with `d` the dimension, and
`⨍_{B(c, r)} ‖Hh‖^γ ≤ 2^(γ - 1) (⨍_{B(c, r)} ‖H‖^γ + ⨍_{B(c, r)} ‖Hw‖^γ)`. -/
theorem setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {γ : ℝ} (hγ : 1 ≤ γ) {c : Y} {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r)
    {H Hh Hw : Y → F} (hHh : MemLp Hh (ENNReal.ofReal γ) (μ.restrict (ball c r)))
    (hHw : MemLp Hw (ENNReal.ofReal γ) (μ.restrict (ball c r)))
    (hsplit : ∀ᵐ x ∂μ.restrict (ball c r), H x = Hh x + Hw x) :
    ⨍ y in ball c ρ, ‖H y - ⨍ z in ball c ρ, H z ∂μ‖ ^ γ ∂μ ≤
        2 ^ γ * (2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - ⨍ z in ball c ρ, Hh z ∂μ‖ ^ γ ∂μ) +
          (r / ρ) ^ finrank ℝ Y * ⨍ y in ball c r, ‖Hw y‖ ^ γ ∂μ)) ∧
      ⨍ y in ball c r, ‖Hh y‖ ^ γ ∂μ ≤
        2 ^ (γ - 1) * ((⨍ y in ball c r, ‖H y‖ ^ γ ∂μ) + ⨍ y in ball c r, ‖Hw y‖ ^ γ ∂μ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hH : MemLp H (ENNReal.ofReal γ) (μ.restrict (ball c r)) :=
    (hHh.add hHw).ae_eq (hsplit.mono fun _ h ↦ h.symm)
  have : IsFiniteMeasure (μ.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hrp : ∀ {g : Y → F}, MemLp g (ENNReal.ofReal γ) (μ.restrict (ball c r)) →
      IntegrableOn (fun x => ‖g x‖ ^ γ) (ball c r) μ := fun hg =>
    (memLp_ofReal_iff_integrable_norm_rpow hγ0 hg.aestronglyMeasurable).1 hg
  have hρsub : ball c ρ ⊆ ball c r := ball_subset_ball hρr
  set m := ⨍ y in ball c ρ, Hh y ∂μ
  -- Compare with the constant `m`, then split `H - m = (Hh - m) + Hw`.
  have hA1 := setAverage_norm_sub_setAverage_rpow_le_of_eq_zero (μ := μ) (s := ball c ρ) (f := H)
    hγ m fun h ↦ average_of_not_completeSpace fun hC ↦
      h ⟨hC, hH.aestronglyMeasurable.mono_measure (Measure.restrict_mono hρsub le_rfl)⟩
  have hB1 : ⨍ y in ball c ρ, ‖H y - m‖ ^ γ ∂μ ≤
      2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - m‖ ^ γ ∂μ) + ⨍ y in ball c ρ, ‖Hw y‖ ^ γ ∂μ) :=
    setAverage_le_mul_add_of_ae_le ((hrp (hHh.sub (memLp_const m))).mono_set hρsub)
      ((hrp hHw).mono_set hρsub) (ae_of_all _ fun x => by positivity) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hρsub hsplit] with x hx
        have htri : ‖H x - m‖ ≤ ‖Hh x - m‖ + ‖Hw x‖ := by
          rw [hx]
          calc ‖Hh x + Hw x - m‖ = ‖(Hh x - m) + Hw x‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
          (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ))
  have hC1 := μ.setAverage_ball_le_div_pow_mul_setAverage_ball (.of_forall fun x => by positivity)
    hρ hρsub (hrp hHw)
  refine ⟨hA1.trans (by gcongr; exact hB1.trans (by gcongr)),
    setAverage_le_mul_add_of_ae_le (hrp hH) (hrp hHw) (ae_of_all _ fun x => by positivity) ?_⟩
  filter_upwards [hsplit] with x hx
  have htri : ‖Hh x‖ ≤ ‖H x‖ + ‖Hw x‖ := by
    rw [hx]
    calc ‖Hh x‖ = ‖(Hh x + Hw x) - Hw x‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
    (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ)

end TauCeti
