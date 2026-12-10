/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.LargeDeviations.RateFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.SqSubSq

/-!
# The rate function of the largest eigenvalue of the Gaussian beta ensemble

For `β > 0` and the Gaussian beta ensemble, normalized so that its spectral measures converge to
the standard semicircle law on `[-2, 2]`, the largest eigenvalue satisfies a large deviation
principle at speed `n` with rate `J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt` for `x ≥ 2` and
`J_β(x) = +∞` for `x < 2` (Anderson, Guionnet and Zeitouni, Theorem 2.6.6). This file develops
the rate function `TauCeti.Probability.gaussianLargestEigenvalueRate` and what a large deviation
principle with this rate says about the largest eigenvalue. The definition accepts every real
`β` and takes `ENNReal.ofReal` of the finite branch, so for `β < 0` it is `0` on `[2, ∞)`; the
real formulas below are stated for `β ≥ 0`.

The rate vanishes at the edge `2` and is infinite below it. For `β ≥ 0` it has the closed form
`J_β(x) = (β / 4) (x √(x² - 4) - 4 arcosh (x / 2))` on `[2, ∞)` and grows like
`(2β / 3) (x - 2)^(3/2)` as `x ↓ 2`, since `√(t² - 4) ≈ 2 √(t - 2)` near `2`. For `β > 0` it is
strictly increasing on `[2, ∞)`, it is at least `(β / 4) (x - 2)²` there, and it is a good rate
function whose only zero is `2`.

Consequently, if the laws of the largest eigenvalue satisfy the principle with rate `J_β`, then
for `x ≥ 2` the probability of `{λ_max ≥ x}` is `exp (-n J_β(x) + o(n))`; for `x < 2` the
probability of `{λ_max ≤ x}` decays faster than every exponential at speed `n`; and, for `β > 0`,
the largest eigenvalue converges to the edge `2`: the probability that it lies outside any open
set containing `2` tends to `0`.

## Main declarations

* `TauCeti.Probability.gaussianLargestEigenvalueRate`: the rate `J_β`, with its defining equation
  `TauCeti.Probability.gaussianLargestEigenvalueRate_def`.
* `TauCeti.Probability.gaussianLargestEigenvalueRate_eq_arcosh`: the closed form of `J_β` on
  `[2, ∞)`, inside `ENNReal.ofReal`.
* `TauCeti.Probability.gaussianLargestEigenvalueRate_eq_zero_iff`: for `β > 0`,
  `J_β(x) = 0 ↔ x = 2`.
* `TauCeti.Probability.isEquivalent_gaussianLargestEigenvalueRate`: for `β ≥ 0`,
  `J_β(x) ~ (2β / 3) (x - 2)^(3/2)` as `x ↓ 2`.
* `TauCeti.Probability.isGoodRateFunction_gaussianLargestEigenvalueRate`: for `β > 0`, `J_β` is a
  good rate function.
* `TauCeti.Probability.HasLDP.tendsto_log_measure_Ici_of_gaussianLargestEigenvalueRate`,
  `TauCeti.Probability.HasLDP.tendsto_log_measure_Iic_of_gaussianLargestEigenvalueRate` and
  `TauCeti.Probability.HasLDP.tendsto_measure_compl_of_gaussianLargestEigenvalueRate`: the upper
  tail, the lower tail and, for `β > 0`, the concentration at `2` under a principle with rate
  `J_β`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.2, Theorem 2.6.6.
-/

public section

open Filter Topology MeasureTheory Set Asymptotics Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- **The rate function of the largest eigenvalue of the Gaussian beta ensemble** (Anderson,
Guionnet and Zeitouni, Theorem 2.6.6): `J_β(x) = ENNReal.ofReal ((β / 2) ∫₂ˣ √(t² - 4) dt)` for
`x ≥ 2`, and `J_β(x) = +∞` for `x < 2`. For `β ≥ 0` the finite branch is the real number
`(β / 2) ∫₂ˣ √(t² - 4) dt`; for `β < 0`, outside the range `β > 0` of the theorem, `ofReal`
truncates it to `0`. -/
noncomputable def gaussianLargestEigenvalueRate (β x : ℝ) : ℝ≥0∞ :=
  if 2 ≤ x then ENNReal.ofReal (β / 2 * ∫ t in (2 : ℝ)..x, √(t ^ 2 - 4)) else ∞

variable {β x : ℝ}

/-- The defining equation of `J_β`: `J_β(x) = ENNReal.ofReal ((β / 2) ∫₂ˣ √(t² - 4) dt)` if
`x ≥ 2`, and `J_β(x) = +∞` otherwise. -/
theorem gaussianLargestEigenvalueRate_def (β x : ℝ) :
    gaussianLargestEigenvalueRate β x =
      if 2 ≤ x then ENNReal.ofReal (β / 2 * ∫ t in (2 : ℝ)..x, √(t ^ 2 - 4)) else ∞ := by
  rw [gaussianLargestEigenvalueRate]

/-- The defining formula of `J_β` on `[2, ∞)`. -/
@[simp] theorem gaussianLargestEigenvalueRate_of_two_le (hx : 2 ≤ x) :
    gaussianLargestEigenvalueRate β x =
      ENNReal.ofReal (β / 2 * ∫ t in (2 : ℝ)..x, √(t ^ 2 - 4)) := by
  simp [gaussianLargestEigenvalueRate, hx]

/-- Below the edge of the bulk the rate is infinite: `J_β(x) = +∞` for `x < 2`. -/
@[simp] theorem gaussianLargestEigenvalueRate_of_lt (hx : x < 2) :
    gaussianLargestEigenvalueRate β x = ∞ := by
  simp [gaussianLargestEigenvalueRate, hx.not_ge]

/-- The integral `∫₂ˣ √(t² - 4) dt` in the form of the general lemmas on `√(t² - a²)`. -/
private theorem integral_sqrt_sq_sub_four (x : ℝ) :
    ∫ t in (2 : ℝ)..x, √(t ^ 2 - 4) = ∫ t in (2 : ℝ)..x, √(t ^ 2 - 2 ^ 2) := by
  norm_num

/-- `0 ≤ ∫₂ˣ √(t² - 4) dt` for `x ≥ 2`. -/
private theorem integral_sqrt_sq_sub_four_nonneg (hx : 2 ≤ x) :
    0 ≤ ∫ t in (2 : ℝ)..x, √(t ^ 2 - 4) :=
  intervalIntegral.integral_nonneg hx fun _ _ ↦ sqrt_nonneg _

/-- At the edge of the bulk the rate vanishes: `J_β(2) = 0`. It has high simp priority, so `simp`
rewrites `J_β(2)` to `0` before unfolding it by `gaussianLargestEigenvalueRate_of_two_le`. -/
@[simp high] theorem gaussianLargestEigenvalueRate_two : gaussianLargestEigenvalueRate β 2 = 0 := by
  simp

/-- For `β ≤ 0` the rate vanishes on `[2, ∞)`. It has high simp priority, so `simp` rewrites
`J_β(x)` to `0` before unfolding it by `gaussianLargestEigenvalueRate_of_two_le`. -/
@[simp high] theorem gaussianLargestEigenvalueRate_of_nonpos (hβ : β ≤ 0) (hx : 2 ≤ x) :
    gaussianLargestEigenvalueRate β x = 0 := by
  rw [gaussianLargestEigenvalueRate_of_two_le hx, ENNReal.ofReal_eq_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (integral_sqrt_sq_sub_four_nonneg hx)

/-- **The closed form of `J_β`.** For `x ≥ 2`,
`J_β(x) = ENNReal.ofReal ((β / 4) (x √(x² - 4) - 4 arcosh (x / 2)))`, which for `β ≥ 0` is the
real number `(β / 4) (x √(x² - 4) - 4 arcosh (x / 2))`. -/
theorem gaussianLargestEigenvalueRate_eq_arcosh (hx : 2 ≤ x) :
    gaussianLargestEigenvalueRate β x =
      ENNReal.ofReal (β / 4 * (x * √(x ^ 2 - 4) - 4 * arcosh (x / 2))) := by
  rw [gaussianLargestEigenvalueRate_of_two_le hx, integral_sqrt_sq_sub_four,
    integral_sqrt_sq_sub_sq zero_le_two hx]
  ring_nf

/-- The real value of `J_β(x)` for `x ≥ 2` and `β ≥ 0`. -/
theorem toReal_gaussianLargestEigenvalueRate (hβ : 0 ≤ β) (hx : 2 ≤ x) :
    (gaussianLargestEigenvalueRate β x).toReal = β / 2 * ∫ t in (2 : ℝ)..x, √(t ^ 2 - 4) := by
  rw [gaussianLargestEigenvalueRate_of_two_le hx,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_sqrt_sq_sub_four_nonneg hx))]

/-- `J_β` is finite exactly on `[2, ∞)`. -/
@[simp] theorem gaussianLargestEigenvalueRate_eq_top_iff :
    gaussianLargestEigenvalueRate β x = ∞ ↔ x < 2 := by
  refine ⟨fun h ↦ not_le.1 fun hx ↦ ?_, gaussianLargestEigenvalueRate_of_lt⟩
  simp [gaussianLargestEigenvalueRate_of_two_le hx] at h

/-- **A quadratic lower bound for `J_β`:** `(β / 4) (x - 2)² ≤ J_β(x)`. -/
theorem ofReal_mul_sq_sub_two_le_gaussianLargestEigenvalueRate (β x : ℝ) :
    ENNReal.ofReal (β / 4 * (x - 2) ^ 2) ≤ gaussianLargestEigenvalueRate β x := by
  rcases lt_or_ge x 2 with hx | hx
  · simp [hx]
  rcases le_total β 0 with hβ | hβ
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))]
    exact bot_le
  rw [gaussianLargestEigenvalueRate_of_two_le hx, integral_sqrt_sq_sub_four]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := sq_sub_div_two_le_integral_sqrt_sq_sub_sq zero_le_two hx
  nlinarith

/-- `J_β` is monotone on `[2, ∞)`. For `β > 0` it is strictly monotone there, see
`TauCeti.Probability.strictMonoOn_gaussianLargestEigenvalueRate`. -/
theorem monotoneOn_gaussianLargestEigenvalueRate (β : ℝ) :
    MonotoneOn (gaussianLargestEigenvalueRate β) (Ici 2) := by
  intro x hx y hy hxy
  rcases le_total β 0 with hβ | hβ
  · rw [gaussianLargestEigenvalueRate_of_nonpos hβ hx,
      gaussianLargestEigenvalueRate_of_nonpos hβ hy]
  have h := (strictMonoOn_integral_sqrt_sq_sub_sq zero_le_two).monotoneOn hx hy hxy
  simp only [gaussianLargestEigenvalueRate_of_two_le hx, gaussianLargestEigenvalueRate_of_two_le hy,
    integral_sqrt_sq_sub_four]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by positivity))

/-- For `β > 0`, `J_β` is strictly increasing on `[2, ∞)`. -/
theorem strictMonoOn_gaussianLargestEigenvalueRate (hβ : 0 < β) :
    StrictMonoOn (gaussianLargestEigenvalueRate β) (Ici 2) := by
  intro x hx y hy hxy
  have h := strictMonoOn_integral_sqrt_sq_sub_sq zero_le_two hx hy hxy
  rw [gaussianLargestEigenvalueRate_of_two_le hx, gaussianLargestEigenvalueRate_of_two_le hy,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg (by positivity) (integral_sqrt_sq_sub_four_nonneg hx))]
  simp only [integral_sqrt_sq_sub_four]
  exact mul_lt_mul_of_pos_left h (by positivity)

/-- **The only zero of `J_β` is the edge `2`**, for `β > 0`. -/
@[simp] theorem gaussianLargestEigenvalueRate_eq_zero_iff (hβ : 0 < β) :
    gaussianLargestEigenvalueRate β x = 0 ↔ x = 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gaussianLargestEigenvalueRate_two⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [gaussianLargestEigenvalueRate_of_lt hlt] at h
  · have := strictMonoOn_gaussianLargestEigenvalueRate hβ self_mem_Ici hgt.le hgt
    simp [h] at this

/-- **The edge behaviour of `J_β`.** For `β ≥ 0`, as `x ↓ 2`,
`J_β(x) / (x - 2)^(3/2) → 2β / 3`. -/
theorem tendsto_toReal_gaussianLargestEigenvalueRate_div_rpow (hβ : 0 ≤ β) :
    Tendsto (fun x ↦ (gaussianLargestEigenvalueRate β x).toReal / (x - 2) ^ (3 / 2 : ℝ))
      (𝓝[>] 2) (𝓝 (2 * β / 3)) := by
  have h := (tendsto_integral_sqrt_sq_sub_sq_div_rpow 2).const_mul (β / 2)
  have hcoef : β / 2 * (2 / 3 * 2) = 2 * β / 3 := by ring
  rw [sqrt_mul_self zero_le_two, hcoef] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 2 < x)
  rw [toReal_gaussianLargestEigenvalueRate hβ hx.le, integral_sqrt_sq_sub_four, mul_div_assoc]

/-- **The edge behaviour of `J_β`** (Anderson, Guionnet and Zeitouni, after Theorem 2.6.6).
For `β ≥ 0`, `J_β(x) ~ (2β / 3) (x - 2)^(3/2)` as `x ↓ 2`. -/
theorem isEquivalent_gaussianLargestEigenvalueRate (hβ : 0 ≤ β) :
    (fun x ↦ (gaussianLargestEigenvalueRate β x).toReal) ~[𝓝[>] 2]
      fun x ↦ 2 * β / 3 * (x - 2) ^ (3 / 2 : ℝ) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · -- For `β = 0` both sides vanish identically.
    have h0 : (fun x ↦ (gaussianLargestEigenvalueRate 0 x).toReal) =
        fun x ↦ 2 * 0 / 3 * (x - 2) ^ (3 / 2 : ℝ) := by
      funext x
      rcases lt_or_ge x 2 with hx | hx
      · simp [gaussianLargestEigenvalueRate_of_lt hx]
      · simp [gaussianLargestEigenvalueRate_of_nonpos le_rfl hx]
    rw [h0]
  refine isEquivalent_of_tendsto_one ?_
  have h := (tendsto_toReal_gaussianLargestEigenvalueRate_div_rpow hβ.le).div_const
    (2 * β / 3)
  rw [div_self (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 2 < x)
  have hpow : (x - 2) ^ (3 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos (sub_pos.2 hx) _).ne'
  simp only [Pi.div_apply]
  field_simp

/-- The function `x ↦ ofReal ((β / 2) ∫₂ˣ √(t² - 4) dt)`, which agrees with `J_β` on `[2, ∞)`, is
continuous. -/
private theorem continuous_ofReal_mul_integral_sqrt_sq_sub_four (β : ℝ) :
    Continuous fun x ↦ ENNReal.ofReal (β / 2 * ∫ t in (2 : ℝ)..x, √(t ^ 2 - 4)) := by
  have hi : Continuous fun t : ℝ ↦ √(t ^ 2 - 4) := by fun_prop
  exact ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_iff_continuousAt.2
    fun y ↦ (hi.integral_hasStrictDerivAt 2 y).hasDerivAt.continuousAt))

/-- `J_β` is continuous on `[2, ∞)`, where it is finite. -/
theorem continuousOn_gaussianLargestEigenvalueRate (β : ℝ) :
    ContinuousOn (gaussianLargestEigenvalueRate β) (Ici 2) :=
  (continuous_ofReal_mul_integral_sqrt_sq_sub_four β).continuousOn.congr fun _ hx ↦
    gaussianLargestEigenvalueRate_of_two_le hx

/-- `J_β` is lower semicontinuous: it is continuous on `[2, ∞)` and identically `+∞` on the open
half-line `(-∞, 2)`. -/
theorem lowerSemicontinuous_gaussianLargestEigenvalueRate (β : ℝ) :
    LowerSemicontinuous (gaussianLargestEigenvalueRate β) := by
  have heq : gaussianLargestEigenvalueRate β = fun x ↦
      ENNReal.ofReal (β / 2 * ∫ t in (2 : ℝ)..x, √(t ^ 2 - 4)) ⊔
        (Iio (2 : ℝ)).indicator (fun _ ↦ ∞) x := by
    funext x
    rcases lt_or_ge x 2 with hx | hx
    · simp [hx]
    · simp [gaussianLargestEigenvalueRate_of_two_le hx, hx.not_gt]
  rw [heq]
  exact (continuous_ofReal_mul_integral_sqrt_sq_sub_four β).lowerSemicontinuous.sup
    (isOpen_Iio.lowerSemicontinuous_indicator bot_le)

/-- **`J_β` is a good rate function** for `β > 0`: it is lower semicontinuous, and its sublevel
set at a finite level `α` is closed and contained in `[2, 2 + √(4 α / β)]` by the quadratic lower
bound. -/
theorem isGoodRateFunction_gaussianLargestEigenvalueRate (hβ : 0 < β) :
    IsGoodRateFunction (gaussianLargestEigenvalueRate β) := by
  have hlsc := lowerSemicontinuous_gaussianLargestEigenvalueRate β
  refine ⟨hlsc, fun α hα ↦ ?_⟩
  refine (isCompact_Icc (a := (2 : ℝ)) (b := 2 + √(4 * α.toReal / β))).of_isClosed_subset
    (hlsc.isClosed_preimage α) fun x (hx : gaussianLargestEigenvalueRate β x ≤ α) ↦ ?_
  have h2 : 2 ≤ x := not_lt.1 fun hlt ↦ hα (top_le_iff.1 (by simpa [hlt] using hx))
  refine ⟨h2, ?_⟩
  have hle := (ofReal_mul_sq_sub_two_le_gaussianLargestEigenvalueRate β x).trans hx
  rw [ENNReal.ofReal_le_iff_le_toReal hα] at hle
  have hsq : (x - 2) ^ 2 ≤ 4 * α.toReal / β := by
    rw [le_div_iff₀ hβ]
    nlinarith
  have := (le_sqrt (sub_nonneg.2 h2) (by positivity)).2 hsq
  linarith

/-- **The infimum of `J_β` over `[x, ∞)`** is `J_β(x)` for `x ≥ 2`. -/
theorem biInf_Ici_gaussianLargestEigenvalueRate (hx : 2 ≤ x) :
    ⨅ y ∈ Ici x, gaussianLargestEigenvalueRate β y = gaussianLargestEigenvalueRate β x :=
  le_antisymm (biInf_le _ self_mem_Ici) <| le_iInf₂ fun _ hy ↦
    monotoneOn_gaussianLargestEigenvalueRate β hx (le_trans hx hy) hy

/-- **The infimum of `J_β` over `(x, ∞)`** is `J_β(x)` for `x ≥ 2`, by continuity from the right. -/
theorem biInf_Ioi_gaussianLargestEigenvalueRate (hx : 2 ≤ x) :
    ⨅ y ∈ Ioi x, gaussianLargestEigenvalueRate β y = gaussianLargestEigenvalueRate β x := by
  refine le_antisymm ?_ <| (biInf_Ici_gaussianLargestEigenvalueRate hx).ge.trans
    (biInf_mono fun _ hy ↦ le_of_lt hy)
  have ht : Tendsto (gaussianLargestEigenvalueRate β) (𝓝[>] x)
      (𝓝 (gaussianLargestEigenvalueRate β x)) :=
    (continuousOn_gaussianLargestEigenvalueRate β x hx).tendsto.mono_left
      (nhdsWithin_mono _ (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 hx)))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact biInf_le _ hy

/-- **The infimum of `J_β` over `(-∞, x]`** is `+∞` for `x < 2`. -/
theorem biInf_Iic_gaussianLargestEigenvalueRate (hx : x < 2) :
    ⨅ y ∈ Iic x, gaussianLargestEigenvalueRate β y = ∞ :=
  iInf₂_eq_top.2 fun _ hy ↦ gaussianLargestEigenvalueRate_of_lt (lt_of_le_of_lt hy hx)

/-- **The infimum of `J_β` over `(-∞, x]`** is `0` for `x ≥ 2`, attained at the edge `2`. -/
theorem biInf_Iic_gaussianLargestEigenvalueRate_of_two_le (hx : 2 ≤ x) :
    ⨅ y ∈ Iic x, gaussianLargestEigenvalueRate β y = 0 :=
  le_antisymm ((biInf_le _ (mem_Iic.2 hx)).trans gaussianLargestEigenvalueRate_two.le) bot_le

/-- **The infimum of `J_β` over `(-∞, x)`** is `+∞` for `x ≤ 2`. -/
theorem biInf_Iio_gaussianLargestEigenvalueRate (hx : x ≤ 2) :
    ⨅ y ∈ Iio x, gaussianLargestEigenvalueRate β y = ∞ :=
  iInf₂_eq_top.2 fun _ hy ↦ gaussianLargestEigenvalueRate_of_lt (lt_of_lt_of_le hy hx)

/-- **The infimum of `J_β` over `(-∞, x)`** is `0` for `x > 2`, attained at the edge `2`. -/
theorem biInf_Iio_gaussianLargestEigenvalueRate_of_two_lt (hx : 2 < x) :
    ⨅ y ∈ Iio x, gaussianLargestEigenvalueRate β y = 0 :=
  le_antisymm ((biInf_le _ (mem_Iio.2 hx)).trans gaussianLargestEigenvalueRate_two.le) bot_le

section LDP

variable {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure ℝ}

/-- **The upper tail under a principle with rate `J_β`.** If measures `μ i` on `ℝ` satisfy a large
deviation principle with rate `J_β`, then for `x ≥ 2` the normalized logarithms
`ε i * log (μ i [x, ∞))` tend to `-J_β(x)`. -/
theorem HasLDP.tendsto_log_measure_Ici_of_gaussianLargestEigenvalueRate
    (h : HasLDP l ε μ (gaussianLargestEigenvalueRate β)) (hx : 2 ≤ x) :
    Tendsto (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Ici x))) l
      (𝓝 (-(gaussianLargestEigenvalueRate β x : EReal))) := by
  have h' := h.tendsto_log_measure (s := Ici x) (by
    rw [interior_Ici, closure_Ici, biInf_Ioi_gaussianLargestEigenvalueRate hx,
      biInf_Ici_gaussianLargestEigenvalueRate hx])
  rwa [biInf_Ici_gaussianLargestEigenvalueRate hx] at h'

/-- **The lower tail under a principle with rate `J_β`.** If measures `μ i` on `ℝ` satisfy a large
deviation principle with rate `J_β`, then for `x < 2` the normalized logarithms
`ε i * log (μ i (-∞, x])` tend to `-∞`: these probabilities decay faster than every exponential at
the speed of the principle. -/
theorem HasLDP.tendsto_log_measure_Iic_of_gaussianLargestEigenvalueRate
    (h : HasLDP l ε μ (gaussianLargestEigenvalueRate β)) (hx : x < 2) :
    Tendsto (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Iic x))) l (𝓝 ⊥) := by
  have h' := h.tendsto_log_measure (s := Iic x) (by
    rw [interior_Iic, closure_Iic, biInf_Iio_gaussianLargestEigenvalueRate hx.le,
      biInf_Iic_gaussianLargestEigenvalueRate hx])
  rwa [biInf_Iic_gaussianLargestEigenvalueRate hx, EReal.coe_ennreal_top, EReal.neg_top] at h'

/-- **Concentration at the edge under a principle with rate `J_β`.** If measures `μ i` on `ℝ`
satisfy a large deviation principle with rate `J_β`, `β > 0`, at an inverse speed tending to `0`,
then the mass outside any open set containing `2` tends to `0`. -/
theorem HasLDP.tendsto_measure_compl_of_gaussianLargestEigenvalueRate
    (h : HasLDP l ε μ (gaussianLargestEigenvalueRate β)) (hβ : 0 < β) (hε : Tendsto ε l (𝓝 0))
    {U : Set ℝ} (hU : IsOpen U) (h2 : (2 : ℝ) ∈ U) :
    Tendsto (fun i ↦ μ i Uᶜ) l (𝓝 0) :=
  h.tendsto_measure_compl (isGoodRateFunction_gaussianLargestEigenvalueRate hβ) hε hU
    fun _ hx ↦ (gaussianLargestEigenvalueRate_eq_zero_iff hβ).1 hx ▸ h2

end LDP

end TauCeti.Probability
