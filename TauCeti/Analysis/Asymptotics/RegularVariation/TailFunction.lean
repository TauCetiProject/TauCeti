/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Asymptotics.RegularVariation.Laplace
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming

/-!
# The Abelian estimate for a regularly varying tail

Let `F` be a probability measure on `ℝ≥0` whose tail `tailFn F x = F((x, ∞))` is regularly
varying with index `-α`, `α < 1`. Writing the Laplace transform through the tail,
`1 - F̂(s) = s ∫₀^∞ F((v, ∞)) e^{-sv} dv`, the Abelian theorem for regularly varying functions
gives `1 - F̂(s) ∼ Γ(1 - α) F((1/s, ∞))` as `s ↓ 0`. This is the estimate behind the asymptotics
of the renewal function of a law with infinite mean, and behind the stable limit of sums of such
laws.

## Main results

* `TauCeti.tendsto_one_sub_laplaceTransform_div_tailFn`: **the Abelian estimate**
  `(1 - F̂(s)) / F((1/s, ∞)) → Γ(1 - α)` as `s ↓ 0`, for a regularly varying tail of index `-α`
  with `α < 1`.
* `TauCeti.tendsto_laplaceTransform_div_pow`: if moreover `n F((a n, ∞)) → 1`, then
  `F̂(l / a n) ^ n → exp (-Γ(1 - α) l ^ α)` for `l > 0`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §8.1.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, volume II,
  second edition, Wiley, 1971, §XIII.5.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace TauCeti

/-- Potter's bound for the squared inverse of a regularly varying tail, uniform over
thresholds `1 ≤ y ≤ z` for every exponent strictly above `2 * α`. -/
theorem exists_inv_tailFn_sq_le_mul_rpow {F : Measure ℝ≥0} [IsFiniteMeasure F] {α : ℝ}
    (hF : IsRegularlyVarying (-α) (tailFn F)) {β : ℝ} (hβ : 2 * α < β) :
    ∃ C > 0, ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      (tailFn F z)⁻¹ ^ 2 ≤ C * (z / y) ^ β * (tailFn F y)⁻¹ ^ 2 := by
  let U := fun y ↦ (tailFn F y)⁻¹ ^ 2
  have hT := hF.pos_of_antitone (antitone_tailFn F)
  have hU : IsRegularlyVarying (2 * α) U := by
    simpa only [U, neg_neg, Real.rpow_two, mul_comm α] using hF.inv.rpow 2
  have hpos (y : ℝ) : 0 < U y := pow_pos (inv_pos.mpr (hT y)) _
  have hb (M : ℝ) : ∃ B, ∀ y ∈ Icc 1 M, |Real.log (U y)| ≤ B := by
    refine ⟨max (-Real.log (U 1)) (Real.log (U M)), fun y hy ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [neg_le]
      exact (neg_le_neg (Real.log_le_log (hpos 1) (inv_tailFn_sq_le (hT _) hy.1))).trans
        (le_max_left _ _)
    · exact (Real.log_le_log (hpos y) (inv_tailFn_sq_le (hT _) hy.2)).trans (le_max_right _ _)
  obtain ⟨C, hC, h⟩ := hU.potter_bound_of_abs_log_le (by unfold U; fun_prop)
    zero_lt_one hb (sub_pos.mpr hβ)
  refine ⟨C, hC, fun y z hy hz ↦ (div_le_iff₀ (hpos y)).mp ?_⟩
  have hzy := (one_le_div (zero_lt_one.trans_le hy)).mpr hz
  have hh := (le_abs_self _).trans (h y z hy (hy.trans hz))
  rwa [max_eq_left (Real.rpow_le_rpow_of_exponent_le hzy (by linarith)), add_sub_cancel] at hh

/-- **The Abelian estimate.** If the tail of a probability measure `F` on `ℝ≥0` is regularly
varying with index `-α`, `α < 1`, then `(1 - F̂(s)) / F((1/s, ∞)) → Γ(1 - α)` as `s ↓ 0`. -/
theorem tendsto_one_sub_laplaceTransform_div_tailFn (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) :
    Tendsto (fun s ↦ (1 - laplaceTransform F s) / tailFn F s⁻¹) (𝓝[>] 0)
      (𝓝 (Real.Gamma (1 - α))) := by
  have hint (x : ℝ) : IntegrableOn (tailFn F) (Ioc 0 x) :=
    ((locallyIntegrable_tailFn F).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hlim := (hF.tendsto_integral_mul_exp_neg_div_div_mul (measurable_tailFn F) hint
    (by linarith)).comp tendsto_inv_nhdsGT_zero
  rw [neg_add_eq_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [Function.comp_apply, div_inv_eq_mul]
  rw [laplaceTransform_eq_sub_mul_integral_tailFn F hs, probReal_univ, sub_sub_cancel]
  simp_rw [mul_comm _ s]
  field_simp

/-- **The transforms of normed convolution powers.** Let the tail of a probability measure `F` on
`ℝ≥0` be regularly varying with index `-α`, `α < 1`, and let `n F((a n, ∞)) → 1`. Then
`F̂(l / a n) ^ n → exp (-Γ(1 - α) l ^ α)` for every `l > 0`. The left side is the Laplace transform
at `l` of the sum of `n` independent variables of law `F`, divided by `a n`. -/
theorem tendsto_laplaceTransform_div_pow (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n ↦ laplaceTransform F (l / a n) ^ n) atTop
      (𝓝 (Real.exp (-(Real.Gamma (1 - α) * l ^ α)))) := by
  have hanti := antitone_tailFn F
  have hatop := hF.tendsto_atTop_of_tendsto_mul hanti tendsto_natCast_atTop_atTop ha
  have hzero : Tendsto (fun n ↦ l / a n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop hatop, by
      filter_upwards [hatop.eventually_gt_atTop 0] with n hn using div_pos hl hn⟩
  -- `n (1 - F̂(l / a n))` is the product of the Abelian ratio at `l / a n`, the ratio of the tails
  -- at `a n / l` and `a n`, and `n F((a n, ∞))`.
  have hprod := (((tendsto_one_sub_laplaceTransform_div_tailFn F hα hF).comp hzero).mul
    ((hF.tendsto_div l⁻¹ (inv_pos.2 hl)).comp hatop)).mul ha
  rw [mul_one, Real.inv_rpow hl.le, Real.rpow_neg hl.le, inv_inv] at hprod
  have hexp : Tendsto (fun n : ℕ ↦ n * (laplaceTransform F (l / a n) - 1)) atTop
      (𝓝 (-(Real.Gamma (1 - α) * l ^ α))) := by
    refine hprod.neg.congr fun n ↦ ?_
    have h1 := (hF.pos_of_antitone hanti (a n)).ne'
    have h2 := (hF.pos_of_antitone hanti (a n / l)).ne'
    simp only [Function.comp_apply, inv_div, ← div_eq_mul_inv]
    field_simp
    ring
  simpa using Real.tendsto_one_add_pow_exp_of_tendsto hexp

end TauCeti
