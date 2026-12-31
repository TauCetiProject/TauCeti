/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Constants and almost-everywhere bounds in the `Lᵖ` seminorm

In the averaging bounds of this file, let `p ≠ 0`. If a real number `t` satisfies
`t ≤ ‖u y‖` for almost every `y`
with respect to a nonzero measure `μ` and `u` has finite `Lᵖ(μ)` seminorm, then taking `Lᵖ(μ)`
seminorms of both sides gives `t ≤ μ(X)^{-1/p} ‖u‖_{Lᵖ(μ)}`
(`MeasureTheory.le_toReal_eLpNorm_div_of_ae_le`).

Under a probability measure the factor `μ(X)^{1/p}` is `1`, so a constant `c` has `Lᵖ(μ)`
seminorm `‖c‖` (`MeasureTheory.eLpNorm_const_of_isProbabilityMeasure`), and an almost everywhere
strongly measurable function bounded in norm by `C` almost everywhere has `Lᵖ(μ)` seminorm at most
`C` (`MeasureTheory.eLpNorm_le_ofReal_of_ae_norm_le`). For the exponent `∞` and an arbitrary
measure, the seminorm of a constant `c` is at most `‖c‖`
(`MeasureTheory.eLpNorm_exponent_top_const_le`).

Applied to `‖c‖ - A`, this is the averaging step that turns an almost-everywhere oscillation bound
`dist c (u y) ≤ A` with respect to a nonzero measure `μ` into a bound on `‖c‖`: if `u` has finite
`Lᵖ(μ)` seminorm, then `‖c‖ ≤ A + ‖u‖_{Lᵖ(μ)} / μ(X)^{1/p}`
(`MeasureTheory.norm_le_add_toReal_eLpNorm_div_of_ae_dist_le`).

Restricting to a singleton `{y}`, on which `u` is the constant `u y`, gives the pointwise bound
`‖u y‖ μ({y})^{1/p} ≤ ‖u‖_{Lᵖ(μ)}` for `p ≠ 0, ∞`
(`MeasureTheory.enorm_mul_measure_singleton_rpow_le_eLpNorm`). It controls the values of `u` at
the atoms of `μ`, such as the points of a finite discrete space.

For a planar disc `B(x, r) ⊆ ℂ` of radius `r > 0`, whose area `π r²` is at least `r²`, if `u` has
finite `Lᵖ(B(x, r))` seminorm and `t ≤ ‖u y‖` almost everywhere on `B(x, r)`, then
`t ≤ r^{-2/p} ‖u‖_{Lᵖ(B(x, r))}` (`Complex.le_rpow_neg_mul_toReal_eLpNorm_restrict_ball_of_ae_le`).

The constant `μ(X)⁻¹` (`0` if `μ(X)` is `0` or `∞`) has `Lᵖ(μ)` seminorm at most `μ(X)^{1/p - 1}`,
for every measure `μ` and every exponent `p`
(`MeasureTheory.eLpNorm_const_inv_measure_univ_le`). This is the size bound of a ball atom with `X`
in place of the ball, so it bounds the constant atom of a Hardy space.
-/

public section

open Metric
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [SeminormedAddCommGroup F] {p : ℝ≥0∞}

/-- **A constant under a probability measure.** For `p ≠ 0`, a constant function has `Lᵖ(μ)`
seminorm equal to the norm of its value when `μ` is a probability measure. -/
@[simp]
theorem eLpNorm_const_of_isProbabilityMeasure {E : Type*} [TopologicalSpace E] [ENorm E]
    [IsProbabilityMeasure μ] (c : E) (hp : p ≠ 0) : eLpNorm (fun _ : X ↦ c) p μ = ‖c‖ₑ := by
  rw [eLpNorm_const c hp (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one]

/-- The `L^∞(μ)` seminorm of a constant function is at most the norm of its value, for every measure
`μ`. For `μ ≠ 0` there is equality, see `MeasureTheory.eLpNorm_const`, and for `μ = 0` the seminorm
is zero. -/
theorem eLpNorm_exponent_top_const_le {E : Type*} [TopologicalSpace E] [ENorm E] (c : E) :
    eLpNorm (fun _ : X ↦ c) ∞ μ ≤ ‖c‖ₑ := by
  simpa using eLpNorm_le_of_ae_eNorm_bound (p := ∞) (μ := μ) aestronglyMeasurable_const
    (.of_forall fun _ ↦ le_refl ‖c‖ₑ)

/-- **A bounded function under a probability measure.** An almost everywhere strongly measurable
function that is bounded in norm by `C` almost everywhere has `Lᵖ(μ)` seminorm at most `C` when `μ`
is a probability measure, for every exponent `p`. -/
theorem eLpNorm_le_ofReal_of_ae_norm_le [IsProbabilityMeasure μ] {u : X → F}
    (hu : AEStronglyMeasurable u μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖u x‖ ≤ C) (p : ℝ≥0∞) :
    eLpNorm u p μ ≤ ENNReal.ofReal C := by
  have h : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ ENNReal.ofReal C := hC.mono fun x hx ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  simpa using eLpNorm_le_of_ae_eNorm_bound (p := p) hu h

/-- **A constant bounded by `‖u‖` almost everywhere.** Let `p ≠ 0`, let `μ` be a nonzero
measure and let `u` have finite `Lᵖ(μ)` seminorm. If `t ≤ ‖u y‖` for almost every `y`, then
`t ≤ ‖u‖_{Lᵖ(μ)} / μ(X)^{1/p}`. -/
theorem le_toReal_eLpNorm_div_of_ae_le (hp : p ≠ 0) (h0 : μ ≠ 0)
    {u : X → F} (hu : eLpNorm u p μ ≠ ∞) {t : ℝ} (h : ∀ᵐ y ∂μ, t ≤ ‖u y‖) :
    t ≤ (eLpNorm u p μ).toReal / (μ Set.univ).toReal ^ (1 / p.toReal) := by
  rcases le_or_gt t 0 with ht | ht
  · exact ht.trans (by positivity)
  have hle : eLpNorm (fun _ : X => t) p μ ≤ eLpNorm u p μ :=
    eLpNorm_mono_eNorm_ae aestronglyMeasurable_const
      (h.mono fun y hy => by
        rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg ht.le]
        exact hy)
  rw [eLpNorm_const _ hp h0] at hle
  have hpow : μ Set.univ ^ (1 / p.toReal) ≠ ∞ := fun htop => by
    rw [htop, ENNReal.mul_top (eNorm_ne_zero.2 ht.ne')] at hle
    exact hu (top_le_iff.1 hle)
  have hpos : 0 < (μ Set.univ ^ (1 / p.toReal)).toReal :=
    ENNReal.toReal_pos
      (ENNReal.rpow_pos_of_nonneg (Measure.measure_univ_pos.2 h0) (by positivity)).ne' hpow
  have hreal := ENNReal.toReal_mono hu hle
  rw [ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg ht.le] at hreal
  rw [ENNReal.toReal_rpow, le_div_iff₀ hpos]
  exact hreal

/-- **Norm bound from an almost-everywhere oscillation bound.** Let `p ≠ 0`, let `μ` be a nonzero
measure, and let `u` have finite `Lᵖ(μ)` seminorm. If `dist c (u y) ≤ A` for almost every `y`,
then `‖c‖ ≤ A + ‖u‖_{Lᵖ(μ)} / μ(X)^{1/p}`. -/
theorem norm_le_add_toReal_eLpNorm_div_of_ae_dist_le (hp : p ≠ 0) (h0 : μ ≠ 0)
    {u : X → F} (hu : eLpNorm u p μ ≠ ∞) {c : F} {A : ℝ} (h : ∀ᵐ y ∂μ, dist c (u y) ≤ A) :
    ‖c‖ ≤ A + (eLpNorm u p μ).toReal / (μ Set.univ).toReal ^ (1 / p.toReal) := by
  have hbound : ∀ᵐ y ∂μ, ‖c‖ - A ≤ ‖u y‖ :=
    h.mono fun y hy => by
      rw [dist_eq_norm] at hy
      linarith [norm_sub_norm_le c (u y)]
  linarith [le_toReal_eLpNorm_div_of_ae_le hp h0 hu hbound]

/-- **The value at a point is bounded by the `Lᵖ` seminorm.** For `p ≠ 0, ∞` and a point `y` of a
space with measurable singletons, `‖u y‖ μ({y})^{1/p} ≤ ‖u‖_{Lᵖ(μ)}`. -/
theorem enorm_mul_measure_singleton_rpow_le_eLpNorm [MeasurableSingletonClass X] (hp : p ≠ 0)
    (hp_top : p ≠ ∞) (u : X → F) (y : X) :
    ‖u y‖ₑ * μ {y} ^ (1 / p.toReal) ≤ eLpNorm u p μ :=
  calc ‖u y‖ₑ * μ {y} ^ (1 / p.toReal) = eLpNorm (fun _ ↦ u y) p (μ.restrict {y}) := by
        rw [eLpNorm_const' _ hp hp_top, Measure.restrict_apply_univ]
    _ = eLpNorm u p (μ.restrict {y}) := eLpNorm_congr_ae <| by
        filter_upwards [ae_restrict_mem (measurableSet_singleton y)] with z hz
        rw [Set.mem_singleton_iff.1 hz]
    _ ≤ eLpNorm u p μ := eLpNorm_mono_measure _ Measure.restrict_le_self

variable {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞}

/-- The constant function `(μ univ)⁻¹` (`0` if `μ univ` is `0` or `∞`) satisfies the size bound of a
ball atom with `univ` in place of the ball: its `eLpNorm` for `q` and `μ` is at most
`(μ univ) ^ (1 / q.toReal - 1)`, for every measure `μ` and every exponent `q`. -/
theorem eLpNorm_const_inv_measure_univ_le :
    eLpNorm (fun _ : X ↦ (RCLike.ofReal (μ Set.univ).toReal⁻¹ : 𝕜)) q μ ≤
      μ Set.univ ^ (1 / q.toReal - 1) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [aestronglyMeasurable_const]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  calc eLpNorm (fun _ : X ↦ (RCLike.ofReal (μ Set.univ).toReal⁻¹ : 𝕜)) q μ
      = ‖(RCLike.ofReal (μ Set.univ).toReal⁻¹ : 𝕜)‖ₑ * μ Set.univ ^ (1 / q.toReal) :=
        eLpNorm_const _ hq hμ
    _ = μ Set.univ ^ (-1 : ℝ) * μ Set.univ ^ (1 / q.toReal) := by
        rw [RCLike.eNorm_ofReal_inv_toReal (Measure.measure_univ_ne_zero.2 hμ),
          ENNReal.rpow_neg_one]
    _ ≤ μ Set.univ ^ (1 / q.toReal - 1) :=
        (ENNReal.le_rpow_add _ _ _).trans_eq (by rw [neg_add_eq_sub])

end MeasureTheory

namespace Complex

open MeasureTheory

/-- **Averaging over a planar disc.** If `p ≠ 0`, `u` has finite `Lᵖ(B(x, r))` seminorm and
`t ≤ ‖u y‖` for almost every `y ∈ B(x, r)`, then `t ≤ r^{-2/p} ‖u‖_{Lᵖ(B(x, r))}`, as the
area of `B(x, r)` is at least `r ^ 2`. -/
theorem le_rpow_neg_mul_toReal_eLpNorm_restrict_ball_of_ae_le {F : Type*} [SeminormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : p ≠ 0) {u : ℂ → F} {x : ℂ} {r t : ℝ} (hr : 0 < r)
    (hu : eLpNorm u p (volume.restrict (ball x r)) ≠ ∞)
    (h : ∀ᵐ y ∂volume.restrict (ball x r), t ≤ ‖u y‖) :
    t ≤ r ^ (-(2 / p.toReal)) * (eLpNorm u p (volume.restrict (ball x r))).toReal := by
  have havg := le_toReal_eLpNorm_div_of_ae_le hp
    (fun h => (measure_ball_pos volume x hr).ne' (Measure.restrict_eq_zero.1 h)) hu h
  rw [Measure.restrict_apply_univ] at havg
  set s : ℝ := 1 / p.toReal
  have hVs : r ^ (2 * s) ≤ (volume (ball x r)).toReal ^ s := by
    rw [Real.rpow_mul hr.le, Complex.volume_ball]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.coe_toReal, NNReal.coe_real_pi, Real.rpow_two]
    nlinarith [Real.two_le_pi, sq_nonneg r]
  have hexp : r ^ (-(2 / p.toReal)) = (r ^ (2 * s))⁻¹ := by
    rw [← Real.rpow_neg hr.le]
    congr 1
    simp only [s]
    ring
  calc t ≤ (eLpNorm u p (volume.restrict (ball x r))).toReal / (volume (ball x r)).toReal ^ s :=
        havg
    _ ≤ (eLpNorm u p (volume.restrict (ball x r))).toReal / r ^ (2 * s) := by gcongr
    _ = _ := by rw [hexp, div_eq_mul_inv, mul_comm]

end Complex
