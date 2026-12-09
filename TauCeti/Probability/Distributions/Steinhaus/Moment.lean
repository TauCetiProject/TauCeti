/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.Probability.Distributions.Steinhaus.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction

/-!
# Moments of phase sums and Rademacher moments

Let `rᵢ` be random scalars in an `RCLike` field `𝕜` whose joint law is invariant under every
coordinatewise change of sign, and let `xᵢ` be vectors of a normed space over `𝕜`. Independent
phases (Steinhaus variables) are the main example, but independent symmetric variables of modulus
one in `ℝ` or `ℂ` are covered as well. This file compares the moments of the random sum
`S = ∑ i, rᵢ • xᵢ` with the Rademacher moments `K_p(x) = (𝔼_ε ‖∑ i, εᵢ • xᵢ‖ ^ p) ^ (1 / p)` of
`TauCeti.rademacherMoment`.

Since `(εᵢ rᵢ)ᵢ` has the law of `(rᵢ)ᵢ` for every sign vector `ε`, averaging over `ε` gives
`𝔼 ‖S‖ ^ p = 𝔼 K_p((rᵢ • xᵢ)ᵢ) ^ p`: the `p`-th moment of `S` is the average of the Rademacher
moments of the random family `(rᵢ • xᵢ)ᵢ`. When every `rᵢ` has modulus one, the contraction
principle for real signs with `RCLike` coefficients
(`TauCeti.rademacherMoment_smul_le_two_mul`) compares `K_p((rᵢ • xᵢ)ᵢ)` with `K_p(x)` within a
factor `2` in both directions for `1 ≤ p`. Hence the moments of `S` are comparable with the
Rademacher moments of `x`, and Kahane's inequality for real signs
(`TauCeti.rademacherMoment_le_kahaneConst_mul`) transfers to `S`: all positive moments of `S` are
equivalent, with constants independent of the space, the number of terms and the coefficients.
In an inner product space the average squared norm of the signed sums is the sum of the squared
norms, so `‖S‖_{L²}² = ∑ i, ‖xᵢ‖ ^ 2`.

## Main declarations

* `TauCeti.lintegral_enorm_sum_smul_rpow_eq_of_map_units_smul_eq`: `𝔼 ‖S‖ ^ p` is the average of
  `K_p((rᵢ • xᵢ)ᵢ) ^ p`.
* `TauCeti.eLpNorm_sum_smul_le_rademacherMoment_of_map_units_smul_eq`,
  `TauCeti.rademacherMoment_le_eLpNorm_sum_smul_of_map_units_smul_eq`: two-sided comparison of
  the moments of `S` with Rademacher moments.
* `TauCeti.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq`: Kahane's inequality
  for `S`, for all exponents `0 < p` and `0 < q`.
* `TauCeti.eLpNorm_sum_smul_two_eq_of_map_units_smul_eq`: the `L²` norm of `S` in an inner product
  space.
* `TauCeti.IndependentPhases.map_units_smul_eq`: independent phases satisfy the sign-invariance
  hypothesis, giving `TauCeti.IndependentPhases.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul` and
  `TauCeti.IndependentPhases.eLpNorm_sum_smul_two_eq`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2, pp. 181–186.
* J.-P. Kahane, *Some Random Series of Functions*, 2nd ed., Cambridge Univ. Press, 1985, §2.6.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
  {μ : Measure Ω} {r : ι → Ω → 𝕜}

section NormedSpace

variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If the joint law of the random scalars `rᵢ` is invariant under coordinatewise sign changes,
then for `0 ≤ p` the `p`-th moment of `∑ i, rᵢ • xᵢ` is the average of the `p`-th power of the
Rademacher `p`-th moment of the random family `(rᵢ • xᵢ)ᵢ`. -/
theorem lintegral_enorm_sum_smul_rpow_eq_of_map_units_smul_eq (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (x : ι → X) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, ‖∑ i, r i ω • x i‖ₑ ^ p ∂μ =
      ∫⁻ ω, ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i) ^ p ∂μ := by
  set G : (ι → 𝕜) → ℝ≥0∞ := fun z => ‖∑ i, z i • x i‖ₑ ^ p with hG_def
  have hG : Measurable G :=
    (show Continuous fun z : ι → 𝕜 => ‖∑ i, z i • x i‖ₑ by fun_prop).measurable.pow_const p
  have hR (ε : ι → ℤˣ) : AEMeasurable (fun ω i => ε i • r i ω) μ :=
    AEMeasurable.of_eval fun i => (hr i).const_smul (ε i)
  -- Each sign change leaves the moment unchanged.
  have hε (ε : ι → ℤˣ) : ∫⁻ ω, G (fun i => ε i • r i ω) ∂μ = ∫⁻ ω, G (fun i => r i ω) ∂μ := by
    rw [← lintegral_map' hG.aemeasurable (hR ε), hsign,
      lintegral_map' hG.aemeasurable (AEMeasurable.of_eval hr)]
  -- Pointwise, the Rademacher moment is the average over the sign changes.
  have hpt (ω : Ω) : ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i) ^ p =
      (Fintype.card (ι → ℤˣ) : ℝ≥0∞)⁻¹ * ∑ ε : ι → ℤˣ, G (fun i => ε i • r i ω) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (rademacherMoment_nonneg _ _) hp, rademacherMoment_rpow,
      expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos (by simp),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofReal_natCast, card_univ,
      ENNReal.div_eq_inv_mul]
    congr 1
    refine sum_congr rfl fun ε _ => ?_
    simp only [hG_def]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
    simp_rw [smul_assoc]
  have hcard : (Fintype.card (ι → ℤˣ) : ℝ≥0∞) ≠ 0 := by simp
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum' _ (f := fun ε ω => G fun i => ε i • r i ω) fun ε _ =>
      hG.comp_aemeasurable (hR ε)]
  simp_rw [hε, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _), one_mul, hG_def]

/-- The `Lᵖ` norm of `∑ i, rᵢ • xᵢ` for `0 < p`, as the `p`-th root of the average of
`K_p((rᵢ • xᵢ)ᵢ) ^ p`. -/
private theorem eLpNorm_sum_smul_eq (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (x : ι → X) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal p) μ =
      (∫⁻ ω, ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i) ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hr i).aestronglyMeasurable.smul_const (x i)),
    ENNReal.toReal_ofReal hp.le,
    lintegral_enorm_sum_smul_rpow_eq_of_map_units_smul_eq hr hsign x hp.le]

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

variable [IsProbabilityMeasure μ]

/-- **Upper comparison with Rademacher moments.** If the joint law of the random scalars `rᵢ` is
invariant under coordinatewise sign changes and `‖rᵢ‖ ≤ 1` almost surely, then for every real
`p` and `1 ≤ s`, `‖∑ i, rᵢ • xᵢ‖_{Lᵖ} ≤ 2 * kahaneConst s p * K_s(x)`. For `s = p ≥ 1` the
constant is `2`. -/
theorem eLpNorm_sum_smul_le_rademacherMoment_of_map_units_smul_eq
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (hle : ∀ᵐ ω ∂μ, ∀ i, ‖r i ω‖ ≤ 1) (x : ι → X) {p s : ℝ} (hs : 1 ≤ s) :
    eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * kahaneConst s p * rademacherMoment s x) := by
  rcases le_or_gt p 0 with hp | hp
  · rw [ENNReal.ofReal_eq_zero.2 hp, eLpNorm_exponent_zero (Finset.aestronglyMeasurable_fun_sum _
      fun i _ => (hr i).aestronglyMeasurable.smul_const (x i))]
    exact zero_le
  rw [eLpNorm_sum_smul_eq hr hsign x hp]
  have hbound : ∀ᵐ ω ∂μ, ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i) ^ p ≤
      ENNReal.ofReal (2 * kahaneConst s p * rademacherMoment s x) ^ p := by
    filter_upwards [hle] with ω hω
    gcongr
    calc rademacherMoment p (fun i => r i ω • x i)
        ≤ kahaneConst s p * rademacherMoment s fun i => r i ω • x i :=
          rademacherMoment_le_kahaneConst_mul (zero_lt_one.trans_le hs) hp _
      _ ≤ kahaneConst s p * (2 * 1 * rademacherMoment s x) := by
          gcongr
          exact rademacherMoment_smul_le_two_mul hs hω x
      _ = 2 * kahaneConst s p * rademacherMoment s x := by ring
  calc (∫⁻ ω, ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i) ^ p ∂μ) ^ (1 / p)
      ≤ (∫⁻ _, ENNReal.ofReal (2 * kahaneConst s p * rademacherMoment s x) ^ p ∂μ) ^ (1 / p) := by
        gcongr ?_ ^ _
        exact lintegral_mono_ae hbound
    _ = ENNReal.ofReal (2 * kahaneConst s p * rademacherMoment s x) := by
        rw [lintegral_const, measure_univ, mul_one, one_div, ENNReal.rpow_rpow_inv hp.ne']

/-- **Lower comparison with Rademacher moments.** If the joint law of the random scalars `rᵢ` is
invariant under coordinatewise sign changes and `1 ≤ ‖rᵢ‖` almost surely, then for `0 < q` and
`1 ≤ s`, `K_s(x) ≤ 2 * kahaneConst q s * ‖∑ i, rᵢ • xᵢ‖_{L^q}`. For `s = q ≥ 1` the constant is
`2`. -/
theorem rademacherMoment_le_eLpNorm_sum_smul_of_map_units_smul_eq
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (hge : ∀ᵐ ω ∂μ, ∀ i, 1 ≤ ‖r i ω‖) (x : ι → X) {q s : ℝ} (hq : 0 < q) (hs : 1 ≤ s) :
    ENNReal.ofReal (rademacherMoment s x) ≤
      ENNReal.ofReal (2 * kahaneConst q s) *
        eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ := by
  rw [eLpNorm_sum_smul_eq hr hsign x hq]
  set D := ENNReal.ofReal (2 * kahaneConst q s)
  have hbound : ∀ᵐ ω ∂μ, ENNReal.ofReal (rademacherMoment s x) ^ q ≤
      D ^ q * ENNReal.ofReal (rademacherMoment q fun i => r i ω • x i) ^ q := by
    filter_upwards [hge] with ω hω
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    have hr0 (i : ι) : r i ω ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le (hω i))
    -- Undo the scalars `rᵢ` with the coefficients `rᵢ⁻¹`, of norm at most one.
    calc rademacherMoment s x = rademacherMoment s fun i => (r i ω)⁻¹ • r i ω • x i := by
          simp_rw [smul_smul, inv_mul_cancel₀ (hr0 _), one_smul]
      _ ≤ 2 * 1 * rademacherMoment s fun i => r i ω • x i :=
          rademacherMoment_smul_le_two_mul hs
            (fun i => by rw [norm_inv]; exact inv_le_one_of_one_le₀ (hω i)) _
      _ ≤ 2 * 1 * (kahaneConst q s * rademacherMoment q fun i => r i ω • x i) := by
          gcongr
          exact rademacherMoment_le_kahaneConst_mul hq (zero_lt_one.trans_le hs) _
      _ = 2 * kahaneConst q s * rademacherMoment q fun i => r i ω • x i := by ring
  have hint : ENNReal.ofReal (rademacherMoment s x) ^ q ≤
      D ^ q * ∫⁻ ω, ENNReal.ofReal (rademacherMoment q fun i => r i ω • x i) ^ q ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)]
    calc ENNReal.ofReal (rademacherMoment s x) ^ q
        = ∫⁻ _, ENNReal.ofReal (rademacherMoment s x) ^ q ∂μ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono_ae hbound
  calc ENNReal.ofReal (rademacherMoment s x)
      = (ENNReal.ofReal (rademacherMoment s x) ^ q) ^ (1 / q) := by
        rw [one_div, ENNReal.rpow_rpow_inv hq.ne']
    _ ≤ (D ^ q * ∫⁻ ω, ENNReal.ofReal (rademacherMoment q fun i => r i ω • x i) ^ q ∂μ) ^
          (1 / q) := by gcongr
    _ = D * (∫⁻ ω, ENNReal.ofReal (rademacherMoment q fun i => r i ω • x i) ^ q ∂μ) ^
          (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hq.ne']

omit [DecidableEq ι] in
/-- **Kahane's inequality for sign-invariant unimodular sums.** If the joint law of the random
scalars `rᵢ` is invariant under coordinatewise sign changes and `‖rᵢ‖ = 1` almost surely, then
all positive moments of `∑ i, rᵢ • xᵢ` are equivalent: for `0 < q` and any `1 ≤ s`,
`‖∑ i, rᵢ • xᵢ‖_{Lᵖ} ≤ 4 * kahaneConst s p * kahaneConst q s * ‖∑ i, rᵢ • xᵢ‖_{L^q}`. The
constant depends only on the exponents. -/
theorem eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (hnorm : ∀ᵐ ω ∂μ, ∀ i, ‖r i ω‖ = 1) (x : ι → X) {p q s : ℝ} (hq : 0 < q) (hs : 1 ≤ s) :
    eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 * kahaneConst s p * kahaneConst q s) *
        eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ := by
  classical
  have hle : ∀ᵐ ω ∂μ, ∀ i, ‖r i ω‖ ≤ 1 := hnorm.mono fun ω h i => (h i).le
  have hge : ∀ᵐ ω ∂μ, ∀ i, 1 ≤ ‖r i ω‖ := hnorm.mono fun ω h i => (h i).ge
  calc eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal (2 * kahaneConst s p) * ENNReal.ofReal (rademacherMoment s x) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact eLpNorm_sum_smul_le_rademacherMoment_of_map_units_smul_eq hr hsign hle x hs
    _ ≤ ENNReal.ofReal (2 * kahaneConst s p) * (ENNReal.ofReal (2 * kahaneConst q s) *
          eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ) := by
        gcongr
        exact rademacherMoment_le_eLpNorm_sum_smul_of_map_units_smul_eq hr hsign hge x hq hs
    _ = ENNReal.ofReal (4 * kahaneConst s p * kahaneConst q s) *
          eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end NormedSpace

section InnerProductSpace

variable [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [IsProbabilityMeasure μ]

omit [DecidableEq ι] in
/-- **The `L²` norm of a sign-invariant unimodular sum in an inner product space.** If the joint
law of the random scalars `rᵢ` is invariant under coordinatewise sign changes and `‖rᵢ‖ = 1`
almost surely, then `‖∑ i, rᵢ • xᵢ‖_{L²} = (∑ i, ‖xᵢ‖ ^ 2) ^ (1 / 2)`. -/
theorem eLpNorm_sum_smul_two_eq_of_map_units_smul_eq (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (hnorm : ∀ᵐ ω ∂μ, ∀ i, ‖r i ω‖ = 1) (x : ι → X) :
    eLpNorm (fun ω => ∑ i, r i ω • x i) 2 μ = ENNReal.ofReal √(∑ i, ‖x i‖ ^ 2) := by
  classical
  have hconst : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (rademacherMoment 2 fun i => r i ω • x i) ^ (2 : ℝ) =
        ENNReal.ofReal √(∑ i, ‖x i‖ ^ 2) ^ (2 : ℝ) := by
    filter_upwards [hnorm] with ω hω
    rw [rademacherMoment_two, rademacherSecondMoment_def,
      expect_norm_sum_units_smul_sq 𝕜 fun i => r i ω • x i]
    simp_rw [norm_smul, hω, one_mul]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, eLpNorm_sum_smul_eq hr hsign x two_pos, lintegral_congr_ae hconst, lintegral_const,
    measure_univ, mul_one, one_div, ENNReal.rpow_rpow_inv two_ne_zero]

end InnerProductSpace

section IndependentPhases

variable {r : ι → Ω → Circle}

omit [Fintype ι] [DecidableEq ι] in
/-- Changing the signs of independent phases coordinatewise does not change their joint law. -/
theorem IndependentPhases.map_units_smul_eq [Finite ι] (hr : IndependentPhases μ r)
    (ε : ι → ℤˣ) :
    μ.map (fun ω i => ε i • (r i ω : ℂ)) = μ.map (fun ω i => (r i ω : ℂ)) := by
  let a : ι → Circle := fun i => if ε i = 1 then 1 else -1
  have ha (i : ι) (z : Circle) : ((a i * z : Circle) : ℂ) = ε i • (z : ℂ) := by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [a, h]
  have hcoe : Measurable fun z : ι → Circle => fun i => (z i : ℂ) :=
    Measurable.of_eval fun i => Circle.measurable_coe.comp (measurable_pi_apply i)
  have hmul : Measurable fun ω i => a i * r i ω :=
    Measurable.of_eval fun i => (measurable_const_mul (a i)).comp (hr.measurable i)
  have hr' : Measurable fun ω i => r i ω := Measurable.of_eval hr.measurable
  calc μ.map (fun ω i => ε i • (r i ω : ℂ))
      = (μ.map fun ω i => a i * r i ω).map fun z i => (z i : ℂ) := by
        rw [Measure.map_map hcoe hmul]
        simp_rw [Function.comp_def, ha]
    _ = μ.map (fun ω i => (r i ω : ℂ)) := by
        rw [hr.map_mul_eq a, Measure.map_map hcoe hr', Function.comp_def]

variable [NormedAddCommGroup X]

omit [DecidableEq ι] in
/-- **Kahane's inequality for independent phases.** For independent phases `rᵢ` and vectors `xᵢ`
of a complex normed space, all positive moments of `∑ i, rᵢ • xᵢ` are equivalent: for `0 < q`
and any `1 ≤ s`,
`‖∑ i, rᵢ • xᵢ‖_{Lᵖ} ≤ 4 * kahaneConst s p * kahaneConst q s * ‖∑ i, rᵢ • xᵢ‖_{L^q}`. -/
theorem IndependentPhases.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul [NormedSpace ℂ X]
    (hr : IndependentPhases μ r) (x : ι → X) {p q s : ℝ} (hq : 0 < q) (hs : 1 ≤ s) :
    eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 * kahaneConst s p * kahaneConst q s) *
        eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) (ENNReal.ofReal q) μ :=
  have := hr.independent.isProbabilityMeasure
  eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq
    (fun i => Circle.measurable_coe.comp_aemeasurable (hr.measurable i).aemeasurable)
    hr.map_units_smul_eq (ae_of_all _ fun ω i => Circle.norm_coe (r i ω)) x hq hs

omit [DecidableEq ι] in
/-- For independent phases `rᵢ` and vectors `xᵢ` of a complex inner product space,
`‖∑ i, rᵢ • xᵢ‖_{L²} = (∑ i, ‖xᵢ‖ ^ 2) ^ (1 / 2)`. -/
theorem IndependentPhases.eLpNorm_sum_smul_two_eq [InnerProductSpace ℂ X]
    (hr : IndependentPhases μ r) (x : ι → X) :
    eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) 2 μ = ENNReal.ofReal √(∑ i, ‖x i‖ ^ 2) :=
  have := hr.independent.isProbabilityMeasure
  eLpNorm_sum_smul_two_eq_of_map_units_smul_eq
    (fun i => Circle.measurable_coe.comp_aemeasurable (hr.measurable i).aemeasurable)
    hr.map_units_smul_eq (ae_of_all _ fun ω i => Circle.norm_coe (r i ω)) x

end IndependentPhases

end TauCeti
