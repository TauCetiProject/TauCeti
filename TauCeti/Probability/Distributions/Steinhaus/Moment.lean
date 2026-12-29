/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.Probability.Distributions.Steinhaus.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction
import TauCeti.Probability.Distributions.Steinhaus.Comparison
import TauCeti.Probability.Process.JohnNirenberg.UnitSum

/-!
# Moments of phase sums and Rademacher moments

Let `rᵢ` be random scalars in an `RCLike` field `𝕜`, defined on a probability space, whose joint
law is invariant under every coordinatewise change of sign, and let `xᵢ` be vectors of a
seminormed space over `𝕜`. Independent phases (Steinhaus variables) are the main example, but
independent symmetric variables of modulus one in `ℝ` or `ℂ` are covered as well. This file
compares the moments of the random sum `S = ∑ i, rᵢ • xᵢ` with the Rademacher moments
`K_p(x) = (𝔼_ε ‖∑ i, εᵢ • xᵢ‖ ^ p) ^ (1 / p)` of `TauCeti.rademacherMoment`.

Since `(εᵢ rᵢ)ᵢ` has the law of `(rᵢ)ᵢ` for every sign vector `ε`, averaging over `ε` gives
`𝔼 ‖S‖ ^ p = 𝔼 K_p((rᵢ • xᵢ)ᵢ) ^ p`: the `p`-th moment of `S` is the average of the Rademacher
moments of the random family `(rᵢ • xᵢ)ᵢ`. (This identity holds for any measure.) When the
underlying measure is a probability measure and every `rᵢ` has modulus one, the contraction
principle for real signs with `RCLike` coefficients
(`TauCeti.rademacherMoment_smul_le_two_mul`) compares `K_p((rᵢ • xᵢ)ᵢ)` with `K_p(x)` within a
factor `2` in both directions for `1 ≤ p`. Hence the moments of `S` are comparable with the
Rademacher moments of `x`, and every real-sign moment bound `K_p(x) ≤ κ * K_q(x)` transfers to
`‖S‖_{Lᵖ} ≤ 4 * κ * ‖S‖_{L^q}`. With Kahane's inequality for real signs
(`TauCeti.rademacherMoment_le_kahaneConst_mul`) all positive moments of `S` are equivalent, with
constants independent of the space, the number of terms and the coefficients. With the
Kahane–Khintchine inequality of linear growth for real signs
(`TauCeti.rademacherMoment_le_mul_div_mul`), the constant for `1 ≤ q ≤ p` is at most
`16e (p / q)`. For independent phases it is at most `4e (p / q)`, as for real signs: there the
partial sums of `S` satisfy the John–Nirenberg inequality directly
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_mul_div_mul`), without a comparison with signs. In an
inner product space the average squared norm of the signed sums is the sum of the squared norms, so
`‖S‖_{L²}² = ∑ i, ‖xᵢ‖ ^ 2`.

## Main declarations

* `TauCeti.lintegral_enorm_sum_smul_rpow_eq_of_map_units_smul_eq`: `𝔼 ‖S‖ ^ p` is the average of
  `K_p((rᵢ • xᵢ)ᵢ) ^ p`.
* `TauCeti.eLpNorm_sum_smul_le_mul_rademacherMoment_of_map_units_smul_eq`,
  `TauCeti.rademacherMoment_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq`: two-sided comparison
  of the moments of `S` with Rademacher moments, on a probability space.
* `TauCeti.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq_of_rademacherMoment_le`:
  a real-sign bound `K_p(x) ≤ κ * K_q(x)` with `1 ≤ p, q` gives `‖S‖_{Lᵖ} ≤ 4 * κ * ‖S‖_{L^q}`.
* `TauCeti.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq`: Kahane's inequality
  for `S`, for all exponents `0 < p` and `0 < q`.
* `TauCeti.eLpNorm_sum_smul_le_mul_div_mul_eLpNorm_sum_smul_of_map_units_smul_eq`: Kahane's
  inequality for `S` with the constant `16e (p / q)` for `1 ≤ q ≤ p`.
* `TauCeti.eLpNorm_sum_smul_two_eq_of_map_units_smul_eq`: the `L²` norm of `S` in an inner product
  space.
* `TauCeti.IndependentPhases.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_rademacherMoment_le`,
  `TauCeti.IndependentPhases.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul`,
  `TauCeti.IndependentPhases.eLpNorm_sum_smul_two_eq`: the specializations to independent phases,
  which satisfy the sign-invariance hypothesis by `TauCeti.IndependentPhases.map_units_smul_eq`.
* `TauCeti.IndependentPhases.eLpNorm_sum_smul_le_mul_div_mul_eLpNorm_sum_smul`: Kahane's
  inequality for independent phases with the constant `4e (p / q)` for `1 ≤ q ≤ p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2, pp. 181–186.
* J.-P. Kahane, *Some Random Series of Functions*, 2nd ed., Cambridge Univ. Press, 1985, §2.6.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace TauCeti

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
  {μ : Measure Ω} {r : ι → Ω → 𝕜}

section NormedSpace

variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If the joint law of the random scalars `rᵢ` is invariant under coordinatewise sign changes,
then for `0 ≤ p` the `p`-th moment of `∑ i, rᵢ • xᵢ` is the average of the `p`-th power of the
Rademacher `p`-th moment of the random family `(rᵢ • xᵢ)ᵢ`. -/
theorem lintegral_enorm_sum_smul_rpow_eq_of_map_units_smul_eq (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (x : ι → X) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, ‖∑ i, r i ω • x i‖ₑ ^ p ∂μ =
      ∫⁻ ω, ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i) ^ p ∂μ := by
  set G : (ι → 𝕜) → ℝ≥0∞ := fun z => ‖∑ i, z i • x i‖ₑ ^ p with hG_def
  have hcont : Continuous fun z : ι → 𝕜 => ‖∑ i, z i • x i‖ₑ := by fun_prop
  have hG : Measurable G := by simpa [hG_def] using hcont.measurable.pow_const p
  have hR (ε : ι → ℤˣ) : AEMeasurable (fun ω i => ε i • r i ω) μ :=
    AEMeasurable.of_eval fun i => (hr i).const_smul (ε i)
  -- Each sign change leaves the moment unchanged.
  have hε (ε : ι → ℤˣ) : ∫⁻ ω, G (fun i => ε i • r i ω) ∂μ = ∫⁻ ω, G (fun i => r i ω) ∂μ := by
    rw [← lintegral_map' hG.aemeasurable (hR ε), hsign,
      lintegral_map' hG.aemeasurable (AEMeasurable.of_eval hr)]
  -- Pointwise, the Rademacher moment is the average over the sign changes.
  have hpt (ω : Ω) : ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i) ^ p =
      (Fintype.card (ι → ℤˣ) : ℝ≥0∞)⁻¹ * ∑ ε : ι → ℤˣ, G (fun i => ε i • r i ω) := by
    simp [ofReal_rademacherMoment_rpow _ hp, hG_def, smul_assoc]
  -- Averaging the constant family of moments cancels the cardinality of the sign cube.
  have hcard : (Fintype.card (ι → ℤˣ) : ℝ≥0∞)⁻¹ * ∑ _ε : ι → ℤˣ, ∫⁻ ω, G (fun i => r i ω) ∂μ =
      ∫⁻ ω, G (fun i => r i ω) ∂μ := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum' _ (f := fun ε ω => G fun i => ε i • r i ω) fun ε _ =>
      hG.comp_aemeasurable (hR ε)]
  simp_rw [hε, hcard, hG_def]

/-- The random Rademacher moment `ω ↦ K_p((rᵢ ω • xᵢ)ᵢ)` is a.e. strongly measurable for `0 < p`:
it is the positive root of a finite average of measurable functions. -/
private theorem aestronglyMeasurable_ofReal_rademacherMoment (hr : ∀ i, AEMeasurable (r i) μ)
    (x : ι → X) {p : ℝ} (hp : 0 < p) :
    AEStronglyMeasurable (fun ω => ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i)) μ := by
  have hroot (ω : Ω) : ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i) =
      ((Fintype.card (ι → ℤˣ) : ℝ≥0∞)⁻¹ *
        ∑ ε : ι → ℤˣ, ‖∑ i, ε i • r i ω • x i‖ₑ ^ p) ^ (1 / p) := by
    rw [← ofReal_rademacherMoment_rpow _ hp.le, one_div, ENNReal.rpow_rpow_inv hp.ne']
  simp_rw [hroot]
  refine ((Finset.aemeasurable_fun_sum _ fun ε _ => ?_).const_mul _).pow_const _
    |>.aestronglyMeasurable
  exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    ((hr i).aestronglyMeasurable.smul_const (x i)).const_smul (ε i)).eNorm.pow_const p

/-- The `Lᵖ` norm of `∑ i, rᵢ • xᵢ` for `0 < p` is the `Lᵖ` norm of the random Rademacher moment
`ω ↦ K_p((rᵢ ω • xᵢ)ᵢ)`. -/
private theorem eLpNorm_sum_smul_eq (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (x : ι → X) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal p) μ =
      eLpNorm (fun ω => ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i))
        (ENNReal.ofReal p) μ := by
  have hS : AEStronglyMeasurable (fun ω => ∑ i, r i ω • x i) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hr i).aestronglyMeasurable.smul_const (x i)
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp' ENNReal.ofReal_ne_top hS,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp' ENNReal.ofReal_ne_top
      (aestronglyMeasurable_ofReal_rademacherMoment hr x hp),
    ENNReal.toReal_ofReal hp.le,
    lintegral_enorm_sum_smul_rpow_eq_of_map_units_smul_eq hr hsign x hp.le]
  simp

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

variable [IsProbabilityMeasure μ]

/-- **Upper comparison with Rademacher moments.** Let `μ` be a probability measure. If the joint
law of the random scalars `rᵢ` is invariant under coordinatewise sign changes and `‖rᵢ‖ ≤ 1`
almost surely, then for `0 < p` and `1 ≤ s`,
`‖∑ i, rᵢ • xᵢ‖_{Lᵖ} ≤ 2 * kahaneConst s p * K_s(x)`. For `s = p ≥ 1` the constant is `2`.
The statement is made for every real `p`: for `p ≤ 0` the exponent `ENNReal.ofReal p` is `0`, so
the left side is the `L⁰` seminorm `0` and the bound is trivial. -/
theorem eLpNorm_sum_smul_le_mul_rademacherMoment_of_map_units_smul_eq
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
  have hbound : ∀ᵐ ω ∂μ, ‖ENNReal.ofReal (rademacherMoment p fun i => r i ω • x i)‖ₑ ≤
      ENNReal.ofReal (2 * kahaneConst s p * rademacherMoment s x) := by
    filter_upwards [hle] with ω hω
    rw [eNorm_eq_self]
    gcongr
    calc rademacherMoment p (fun i => r i ω • x i)
        ≤ kahaneConst s p * rademacherMoment s fun i => r i ω • x i :=
          rademacherMoment_le_kahaneConst_mul (zero_lt_one.trans_le hs) hp _
      _ ≤ kahaneConst s p * (2 * 1 * rademacherMoment s x) := by
          gcongr
          exact rademacherMoment_smul_le_two_mul hs hω x
      _ = 2 * kahaneConst s p * rademacherMoment s x := by ring
  simpa using eLpNorm_le_of_ae_eNorm_bound (p := ENNReal.ofReal p)
    (aestronglyMeasurable_ofReal_rademacherMoment hr x hp) hbound

/-- **Lower comparison with Rademacher moments.** Let `μ` be a probability measure. If the joint
law of the random scalars `rᵢ` is invariant under coordinatewise sign changes and `1 ≤ ‖rᵢ‖`
almost surely, then for `0 < q` and `1 ≤ s`,
`K_s(x) ≤ 2 * kahaneConst q s * ‖∑ i, rᵢ • xᵢ‖_{L^q}`. For `s = q ≥ 1` the constant is `2`. -/
theorem rademacherMoment_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (hge : ∀ᵐ ω ∂μ, ∀ i, 1 ≤ ‖r i ω‖) (x : ι → X) {q s : ℝ} (hq : 0 < q) (hs : 1 ≤ s) :
    ENNReal.ofReal (rademacherMoment s x) ≤
      ENNReal.ofReal (2 * kahaneConst q s) *
        eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ := by
  have hq' : ENNReal.ofReal q ≠ 0 := by simpa using hq
  rw [eLpNorm_sum_smul_eq hr hsign x hq, ← eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq')]
  have hbound : ∀ᵐ ω ∂μ, ‖ENNReal.ofReal (rademacherMoment s x)‖ₑ ≤
      ‖ENNReal.ofReal (2 * kahaneConst q s) *
        ENNReal.ofReal (rademacherMoment q fun i => r i ω • x i)‖ₑ := by
    filter_upwards [hge] with ω hω
    rw [eNorm_eq_self, eNorm_eq_self, ← ENNReal.ofReal_mul (by positivity)]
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
  calc ENNReal.ofReal (rademacherMoment s x)
      = eLpNorm (fun _ : Ω => ENNReal.ofReal (rademacherMoment s x)) (ENNReal.ofReal q) μ := by
        simp [eLpNorm_const _ hq' (IsProbabilityMeasure.ne_zero μ)]
    _ ≤ _ := eLpNorm_mono_eNorm_ae aestronglyMeasurable_const hbound

/-- **Transfer of real-sign moment bounds to sign-invariant unimodular sums.** Let `μ` be a
probability measure. If the joint law of the random scalars `rᵢ` is invariant under coordinatewise
sign changes and `‖rᵢ‖ = 1` almost surely, then for `1 ≤ p` and `1 ≤ q` every Rademacher moment
bound `K_p(x) ≤ κ * K_q(x)` gives `‖∑ i, rᵢ • xᵢ‖_{Lᵖ} ≤ 4 * κ * ‖∑ i, rᵢ • xᵢ‖_{L^q}`. -/
theorem eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq_of_rademacherMoment_le
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (hnorm : ∀ᵐ ω ∂μ, ∀ i, ‖r i ω‖ = 1) {x : ι → X} {p q κ : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hK : rademacherMoment p x ≤ κ * rademacherMoment q x) :
    eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 * κ) * eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ := by
  have hle : ∀ᵐ ω ∂μ, ∀ i, ‖r i ω‖ ≤ 1 := hnorm.mono fun ω h i => (h i).le
  have hge : ∀ᵐ ω ∂μ, ∀ i, 1 ≤ ‖r i ω‖ := hnorm.mono fun ω h i => (h i).ge
  have hupper :=
    eLpNorm_sum_smul_le_mul_rademacherMoment_of_map_units_smul_eq (p := p) hr hsign hle x hp
  have hlower := rademacherMoment_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq hr hsign hge x
    (zero_lt_one.trans_le hq) hq
  rw [kahaneConst_self, NNReal.coe_one, mul_one] at hupper hlower
  calc eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal (2 * κ) * ENNReal.ofReal (rademacherMoment q x) := by
        rw [← ENNReal.ofReal_mul' (rademacherMoment_nonneg q x)]
        refine hupper.trans (ENNReal.ofReal_le_ofReal ?_)
        linarith
    _ ≤ ENNReal.ofReal (2 * κ) * (ENNReal.ofReal 2 *
          eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ) := by gcongr
    _ = ENNReal.ofReal (4 * κ) * eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul' zero_le_two]
        ring_nf

omit [DecidableEq ι] in
/-- **Kahane's inequality with linear growth for sign-invariant unimodular sums.** Let `μ` be a
probability measure. If the joint law of the random scalars `rᵢ` is invariant under coordinatewise
sign changes and `‖rᵢ‖ = 1` almost surely, then for `1 ≤ q ≤ p`,
`‖∑ i, rᵢ • xᵢ‖_{Lᵖ} ≤ 16e (p / q) ‖∑ i, rᵢ • xᵢ‖_{L^q}`. -/
theorem eLpNorm_sum_smul_le_mul_div_mul_eLpNorm_sum_smul_of_map_units_smul_eq
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (hnorm : ∀ᵐ ω ∂μ, ∀ i, ‖r i ω‖ = 1) (x : ι → X) {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (16 * Real.exp 1 * (p / q)) *
        eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ := by
  classical
  have h := eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq_of_rademacherMoment_le
    hr hsign hnorm (hq.trans hqp) hq (rademacherMoment_le_mul_div_mul x hq hqp)
  norm_num [← mul_assoc] at h
  exact h

omit [DecidableEq ι] in
/-- **Kahane's inequality for sign-invariant unimodular sums.** Let `μ` be a probability measure.
If the joint law of the random scalars `rᵢ` is invariant under coordinatewise sign changes and
`‖rᵢ‖ = 1` almost surely, then all positive moments of `∑ i, rᵢ • xᵢ` are equivalent: for
`0 < p`, `0 < q` and any `1 ≤ s`,
`‖∑ i, rᵢ • xᵢ‖_{Lᵖ} ≤ 4 * kahaneConst s p * kahaneConst q s * ‖∑ i, rᵢ • xᵢ‖_{L^q}`. The
constant depends only on the exponents. (For `p ≤ 0` the left side is the `L⁰` seminorm `0`.) -/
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
        exact eLpNorm_sum_smul_le_mul_rademacherMoment_of_map_units_smul_eq hr hsign hle x hs
    _ ≤ ENNReal.ofReal (2 * kahaneConst s p) * (ENNReal.ofReal (2 * kahaneConst q s) *
          eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ) := by
        gcongr
        exact rademacherMoment_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq hr hsign hge x hq hs
    _ = ENNReal.ofReal (4 * kahaneConst s p * kahaneConst q s) *
          eLpNorm (fun ω => ∑ i, r i ω • x i) (ENNReal.ofReal q) μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end NormedSpace

section InnerProductSpace

variable [SeminormedAddCommGroup X] [InnerProductSpace 𝕜 X] [IsProbabilityMeasure μ]

omit [DecidableEq ι] in
/-- **The `L²` norm of a sign-invariant unimodular sum in an inner product space.** Let `μ` be a
probability measure. If the joint law of the random scalars `rᵢ` is invariant under coordinatewise
sign changes and `‖rᵢ‖ = 1` almost surely, then
`‖∑ i, rᵢ • xᵢ‖_{L²} = (∑ i, ‖xᵢ‖ ^ 2) ^ (1 / 2)`. -/
theorem eLpNorm_sum_smul_two_eq_of_map_units_smul_eq (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (hnorm : ∀ᵐ ω ∂μ, ∀ i, ‖r i ω‖ = 1) (x : ι → X) :
    eLpNorm (fun ω => ∑ i, r i ω • x i) 2 μ = ENNReal.ofReal √(∑ i, ‖x i‖ ^ 2) := by
  classical
  have hconst : (fun ω => ENNReal.ofReal (rademacherMoment 2 fun i => r i ω • x i)) =ᵐ[μ]
      fun _ => ENNReal.ofReal √(∑ i, ‖x i‖ ^ 2) := by
    filter_upwards [hnorm] with ω hω
    rw [rademacherMoment_two, rademacherSecondMoment_def,
      expect_norm_sum_units_smul_sq 𝕜 fun i => r i ω • x i]
    simp_rw [norm_smul, hω, one_mul]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, eLpNorm_sum_smul_eq hr hsign x two_pos, eLpNorm_congr_ae hconst,
    eLpNorm_const _ (by simp) (IsProbabilityMeasure.ne_zero μ)]
  simp

end InnerProductSpace

section IndependentPhases

variable {r : ι → Ω → Circle} [SeminormedAddCommGroup X]

/-- **Transfer of real-sign moment bounds to independent phases.** For independent phases `rᵢ`,
vectors `xᵢ` of a complex seminormed space and exponents `1 ≤ p` and `1 ≤ q`, every Rademacher
moment bound `K_p(x) ≤ κ * K_q(x)` gives
`‖∑ i, rᵢ • xᵢ‖_{Lᵖ} ≤ 4 * κ * ‖∑ i, rᵢ • xᵢ‖_{L^q}`. -/
theorem IndependentPhases.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_rademacherMoment_le
    [NormedSpace ℂ X] (hr : IndependentPhases μ r) {x : ι → X} {p q κ : ℝ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hK : rademacherMoment p x ≤ κ * rademacherMoment q x) :
    eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 * κ) * eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) (ENNReal.ofReal q) μ :=
  have := hr.independent.isProbabilityMeasure
  eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_map_units_smul_eq_of_rademacherMoment_le
    (fun i => Circle.measurable_coe.comp_aemeasurable (hr.measurable i).aemeasurable)
    hr.map_units_smul_eq (ae_of_all _ fun ω i => Circle.norm_coe (r i ω)) hp hq hK

omit [DecidableEq ι] in
/-- **Kahane's inequality with linear growth for independent phases.** For independent phases `rᵢ`,
vectors `xᵢ` of a complex seminormed space and exponents `1 ≤ q ≤ p`,
`‖∑ i, rᵢ • xᵢ‖_{Lᵖ} ≤ 4e (p / q) ‖∑ i, rᵢ • xᵢ‖_{L^q}`. The constant is the one for real signs in
`TauCeti.rademacherMoment_le_mul_div_mul`. -/
theorem IndependentPhases.eLpNorm_sum_smul_le_mul_div_mul_eLpNorm_sum_smul [NormedSpace ℂ X]
    (hr : IndependentPhases μ r) (x : ι → X) {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 * Real.exp 1 * (p / q)) *
        eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) (ENNReal.ofReal q) μ := by
  rw [hr.eLpNorm_sum_smul_eq_lawNorm, hr.eLpNorm_sum_smul_eq_lawNorm]
  exact Measure.isUnitLaw_phaseLaw.lawNorm_le_mul_div_mul hq hqp x

omit [DecidableEq ι] in
/-- **Kahane's inequality for independent phases.** For independent phases `rᵢ` and vectors `xᵢ`
of a complex seminormed space, all positive moments of `∑ i, rᵢ • xᵢ` are equivalent: for
`0 < p`, `0 < q` and any `1 ≤ s`,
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
