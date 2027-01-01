/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Series
import TauCeti.MeasureTheory.Function.LpSeminorm.Moment.Growth
import TauCeti.MeasureTheory.Function.LpSeminorm.Moment.Transfer
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Exponential square moments from the growth of even moments

For a random vector `Z` and `0 ≤ δ`, the exponential square moment `𝔼 exp (δ ‖Z‖²)` is the sum
of the even moments `δ ^ k 𝔼 ‖Z‖ ^ (2k) / k!`. Hence factorial growth `𝔼 ‖Z‖ ^ (2k) ≤ k! c ^ k`
of the even moments bounds it by the geometric series `(1 - δ c)⁻¹` for `0 ≤ δ` with `δ c < 1`.

The main application is to random vectors whose moments grow like `‖Z‖_{2k} ≤ K √k ‖Z‖₂`, such as
finite sums with independent uniform phases or standard circular Gaussian coefficients (with
`K = 1`). The even moments of such a vector grow factorially with `c = e K² ‖Z‖₂²`, by
`MeasureTheory.MemLp.lintegral_enorm_pow_le_factorial_mul_pow_of_eLpNorm_le_sqrt_natCast_mul`.
Therefore `exp (δ ‖Z‖²)` is integrable for every real `δ` with
`e K² δ ‖Z‖₂² < 1` (for `δ ≤ 0` because the integrand is at most `1`), and
`𝔼 exp (δ ‖Z‖²) ≤ (1 - e K² δ ‖Z‖₂²)⁻¹` when in addition `0 ≤ δ`. The hypercontractive growth
`‖Z‖_{2k} ≤ K √(2k - 1) ‖Z‖₂` of sums with independent real Rademacher or standard Gaussian
coefficients is the case `√2 K`, with `2e K²` in place of `e K²`.

When `μ` has total mass at most `1`, for `L²`-convergent families whose increments
satisfy this moment comparison, each exponential square moment of the remaining error is
eventually finite. If every approximating function is essentially bounded, the limit has
all exponential square moments. This applies to convergent Rademacher and phase series.

## Main results

* `AEMeasurable.lintegral_ofReal_exp_mul_norm_sq_eq_tsum`: the exponential square moment is the
  exponential series of the even moments, for any measure.
* `AEMeasurable.lintegral_ofReal_exp_mul_norm_sq_mono`: exponential square moments are monotone in
  the sequence of even moments.
* `AEMeasurable.lintegral_ofReal_exp_mul_norm_sq_le_of_lintegral_pow_le`: factorial growth of the
  even moments bounds the exponential square moment.
* `MeasureTheory.MemLp.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_natCast_mul`,
  `MeasureTheory.MemLp.integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_natCast_mul`:
  the exponential square bound for a random vector with moments of order `√k`.
* `MeasureTheory.MemLp.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_mul`,
  `MeasureTheory.MemLp.integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_mul`: the
  exponential square bound for a random vector with hypercontractive moments.
* `MeasureTheory.eventually_integrable_exp_mul_norm_sq_sub_of_tendsto_eLpNorm_sub`: on a measure
  of total mass at most `1`, hypercontractive increments of an `L²`-convergent family give
  eventual integrability of `exp (δ ‖S - f n‖²)` for every real `δ`.
* `MeasureTheory.integrable_exp_mul_norm_sq_of_tendsto_eLpNorm_sub_of_bounded`: on a measure
  of total mass at most `1`, the limit of such a family has every exponential square moment
  when each approximant is essentially bounded.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.2.7, p. 24, and Theorem 6.4.4, pp. 36–37.
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal Nat

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddGroup E]
  {Z : Ω → E}

/-- The exponential series of `exp (δ ‖z‖²)` in `ℝ≥0∞`. -/
private theorem ofReal_exp_mul_norm_sq_eq_tsum {δ : ℝ} (hδ : 0 ≤ δ) (z : E) :
    ENNReal.ofReal (exp (δ * ‖z‖ ^ 2)) =
      ∑' k : ℕ, ENNReal.ofReal (δ ^ k / k !) * ‖z‖ₑ ^ (2 * k) := by
  rw [← ENNReal.tsum_ofReal_pow_div_factorial (by positivity)]
  refine tsum_congr fun k ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  ring

namespace AEMeasurable

/-- **The exponential square moment is the exponential series of the even moments.** For every
measure `μ` and every `0 ≤ δ`, `𝔼 exp (δ ‖Z‖²) = ∑ k, δ ^ k / k! * 𝔼 ‖Z‖ ^ (2k)` in `ℝ≥0∞`, so
both sides may be infinite. The term `k = 0` is the total mass of `μ`. -/
theorem lintegral_ofReal_exp_mul_norm_sq_eq_tsum
    (hZ : AEMeasurable (fun ω ↦ ‖Z ω‖ₑ) μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖Z ω‖ ^ 2)) ∂μ =
      ∑' k : ℕ, ENNReal.ofReal (δ ^ k / k !) * ∫⁻ ω, ‖Z ω‖ₑ ^ (2 * k) ∂μ := by
  simp_rw [ofReal_exp_mul_norm_sq_eq_tsum hδ]
  rw [lintegral_tsum fun k ↦ (hZ.pow_const _).const_mul _]
  exact tsum_congr fun k ↦ lintegral_const_mul'' _ (hZ.pow_const _)

/-- **Exponential square moments are monotone in the even moments.** If each even moment of `Z` is
at most the corresponding even moment of `W`, `𝔼 ‖Z‖ ^ (2k) ≤ 𝔼 ‖W‖ ^ (2k)` for every `k`
including `k = 0`, then `𝔼 exp (δ ‖Z‖²) ≤ 𝔼 exp (δ ‖W‖²)` for every `0 ≤ δ`. The two vectors may
live on different measure spaces and in different seminormed groups, and both sides may be
infinite. -/
theorem lintegral_ofReal_exp_mul_norm_sq_mono {Ω' F : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [SeminormedAddGroup F] {W : Ω' → F}
    (hZ : AEMeasurable (fun ω ↦ ‖Z ω‖ₑ) μ) (hW : AEMeasurable (fun ω ↦ ‖W ω‖ₑ) ν)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hmom : ∀ k : ℕ, ∫⁻ ω, ‖Z ω‖ₑ ^ (2 * k) ∂μ ≤ ∫⁻ ω, ‖W ω‖ₑ ^ (2 * k) ∂ν) :
    ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖Z ω‖ ^ 2)) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖W ω‖ ^ 2)) ∂ν := by
  rw [hZ.lintegral_ofReal_exp_mul_norm_sq_eq_tsum hδ,
    hW.lintegral_ofReal_exp_mul_norm_sq_eq_tsum hδ]
  refine tsum_le_tsum fun k ↦ ?_
  gcongr
  exact hmom k

/-- **Exponential square moments from factorial growth of the even moments.** If `0 ≤ c` and
`𝔼 ‖Z‖ ^ (2k) ≤ k! c ^ k` for every `k`, then `𝔼 exp (δ ‖Z‖²) ≤ (1 - δ c)⁻¹` for every
`0 ≤ δ` with `δ c < 1`. -/
theorem lintegral_ofReal_exp_mul_norm_sq_le_of_lintegral_pow_le
    (hZ : AEMeasurable (fun ω ↦ ‖Z ω‖ₑ) μ)
    {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hδc : δ * c < 1)
    (hmom : ∀ k : ℕ, ∫⁻ ω, ‖Z ω‖ₑ ^ (2 * k) ∂μ ≤ ENNReal.ofReal (k ! * c ^ k)) :
    ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖Z ω‖ ^ 2)) ∂μ ≤ ENNReal.ofReal (1 - δ * c)⁻¹ := by
  have hgeom := summable_geometric_of_lt_one (mul_nonneg hδ hc) hδc
  calc ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖Z ω‖ ^ 2)) ∂μ
      = ∑' k : ℕ, ENNReal.ofReal (δ ^ k / k !) * ∫⁻ ω, ‖Z ω‖ₑ ^ (2 * k) ∂μ :=
        hZ.lintegral_ofReal_exp_mul_norm_sq_eq_tsum hδ
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((δ * c) ^ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        grw [hmom k, ← ENNReal.ofReal_mul (by positivity)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        field_simp
        ring
    _ = ENNReal.ofReal (1 - δ * c)⁻¹ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom,
          tsum_geometric_of_lt_one (mul_nonneg hδ hc) hδc]

end AEMeasurable

namespace MeasureTheory.MemLp

/-- Integrability and the bound for `exp (δ ‖Z‖²)` at a rate `0 ≤ δ`, when
`‖Z‖_{2k} ≤ K √k ‖Z‖₂`. -/
private theorem integrable_and_integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_natCast_mul
    (hZ : MemLp Z 2 μ) (hμ : μ Set.univ ≤ 1) (K : ℝ≥0)
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ K * ENNReal.ofReal √k * eLpNorm Z 2 μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2 < 1) :
    Integrable (fun ω ↦ exp (δ * ‖Z ω‖ ^ 2)) μ ∧
      ∫ ω, exp (δ * ‖Z ω‖ ^ 2) ∂μ ≤
        (1 - exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2)⁻¹ := by
  have hc : δ * (exp 1 * K ^ 2 * (eLpNorm Z 2 μ).toReal ^ 2) =
      exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2 := by ring
  have hfac (k : ℕ) : ∫⁻ ω, ‖Z ω‖ₑ ^ (2 * k) ∂μ ≤
      ENNReal.ofReal (k ! * (exp 1 * K ^ 2 * (eLpNorm Z 2 μ).toReal ^ 2) ^ k) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hμ
    · exact hZ.lintegral_enorm_pow_le_factorial_mul_pow_of_eLpNorm_le_sqrt_natCast_mul hk.ne' K
        (hmom k hk)
  have h := hZ.aestronglyMeasurable.eNorm.lintegral_ofReal_exp_mul_norm_sq_le_of_lintegral_pow_le
    hδ (by positivity) (hc ▸ hsmall) hfac
  rw [hc] at h
  exact TauCeti.MeasureTheory.integrable_and_integral_le_of_lintegral_ofReal_le
    (continuous_exp.comp_aestronglyMeasurable
      (((continuous_norm.comp_aestronglyMeasurable hZ.aestronglyMeasurable).pow 2).const_mul δ))
    (.of_forall fun _ ↦ (exp_pos _).le)
    (E := ⟨(1 - exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2)⁻¹,
      inv_nonneg.2 (sub_pos.2 hsmall).le⟩) (h.trans_eq (ENNReal.ofReal_eq_coe_nnreal _))

/-- **Exponential square integrability from square-root moment growth.** Let `μ` have total mass
at most `1`. If `‖Z‖_{2k} ≤ K √k ‖Z‖₂ < ∞` for every `k ≥ 1`, then `exp (δ ‖Z‖²)` is integrable for
every real `δ` with `e K² δ ‖Z‖₂² < 1`. -/
theorem integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_natCast_mul (hZ : MemLp Z 2 μ)
    (hμ : μ Set.univ ≤ 1) (K : ℝ≥0)
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ K * ENNReal.ofReal √k * eLpNorm Z 2 μ)
    {δ : ℝ} (hsmall : exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2 < 1) :
    Integrable (fun ω ↦ exp (δ * ‖Z ω‖ ^ 2)) μ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  rcases le_or_gt 0 δ with hδ | hδ
  · exact (integrable_and_integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_natCast_mul hZ hμ K hmom hδ
      hsmall).1
  · exact TauCeti.integrable_exp_mul_of_ge δ 0 hδ.le
      ((continuous_norm.comp_aestronglyMeasurable hZ.aestronglyMeasurable).pow 2).aemeasurable
      (.of_forall fun _ ↦ sq_nonneg _)

/-- **Exponential square bound from square-root moment growth.** Let `μ` have total mass at most
`1`. If `‖Z‖_{2k} ≤ K √k ‖Z‖₂ < ∞` for every `k ≥ 1`, then
`𝔼 exp (δ ‖Z‖²) ≤ (1 - e K² δ ‖Z‖₂²)⁻¹` for every `0 ≤ δ` with `e K² δ ‖Z‖₂² < 1`. -/
theorem integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_natCast_mul (hZ : MemLp Z 2 μ)
    (hμ : μ Set.univ ≤ 1) (K : ℝ≥0)
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ K * ENNReal.ofReal √k * eLpNorm Z 2 μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2 < 1) :
    ∫ ω, exp (δ * ‖Z ω‖ ^ 2) ∂μ ≤ (1 - exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2)⁻¹ :=
  (integrable_and_integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_natCast_mul hZ hμ K hmom hδ
    hsmall).2

/-- The multipliers `K √(2k - 1)` are at most `√2 K √k`. -/
private theorem eLpNorm_le_sqrt_natCast_mul_of_le {K : ℝ≥0}
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ K * ENNReal.ofReal √(2 * k - 1) * eLpNorm Z 2 μ) (k : ℕ)
    (hk : 1 ≤ k) :
    eLpNorm Z (2 * k) μ ≤ (NNReal.sqrt 2 * K : ℝ≥0) * ENNReal.ofReal √k * eLpNorm Z 2 μ := by
  refine (hmom k hk).trans ?_
  have hle : ENNReal.ofReal √(2 * k - 1) ≤ NNReal.sqrt 2 * ENNReal.ofReal √k := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      Real.coe_sqrt, NNReal.coe_ofNat, ← sqrt_mul zero_le_two]
    gcongr
    linarith
  rw [ENNReal.coe_mul, mul_comm (NNReal.sqrt 2 : ℝ≥0∞), mul_assoc (K : ℝ≥0∞) (NNReal.sqrt 2)]
  gcongr

/-- Rewriting the constant `e (√2 K)²` as `2e K²`. -/
private theorem exp_one_mul_sqrt_two_mul_sq (K : ℝ≥0) :
    exp 1 * ((NNReal.sqrt 2 * K : ℝ≥0) : ℝ) ^ 2 = 2 * exp 1 * K ^ 2 := by
  rw [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_ofNat, mul_pow, sq_sqrt zero_le_two]
  ring

/-- **Exponential square integrability under hypercontractive moments.** Let `μ` have total mass
at most `1`. If `‖Z‖_{2k} ≤ K √(2k - 1) ‖Z‖₂ < ∞` for every `k ≥ 1`, then `exp (δ ‖Z‖²)` is
integrable for every real `δ` with `2e K² δ ‖Z‖₂² < 1`. -/
theorem integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_mul (hZ : MemLp Z 2 μ)
    (hμ : μ Set.univ ≤ 1) (K : ℝ≥0)
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ K * ENNReal.ofReal √(2 * k - 1) * eLpNorm Z 2 μ)
    {δ : ℝ} (hsmall : 2 * exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2 < 1) :
    Integrable (fun ω ↦ exp (δ * ‖Z ω‖ ^ 2)) μ :=
  hZ.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_natCast_mul hμ (NNReal.sqrt 2 * K)
    (eLpNorm_le_sqrt_natCast_mul_of_le hmom) (by rwa [exp_one_mul_sqrt_two_mul_sq])

/-- **Exponential square bound under hypercontractive moments.** Let `μ` have total mass at most
`1`. If `‖Z‖_{2k} ≤ K √(2k - 1) ‖Z‖₂ < ∞` for every `k ≥ 1`, then
`𝔼 exp (δ ‖Z‖²) ≤ (1 - 2e K² δ ‖Z‖₂²)⁻¹` for every `0 ≤ δ` with `2e K² δ ‖Z‖₂² < 1`. -/
theorem integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_mul (hZ : MemLp Z 2 μ)
    (hμ : μ Set.univ ≤ 1) (K : ℝ≥0)
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ K * ENNReal.ofReal √(2 * k - 1) * eLpNorm Z 2 μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : 2 * exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2 < 1) :
    ∫ ω, exp (δ * ‖Z ω‖ ^ 2) ∂μ ≤
      (1 - 2 * exp 1 * K ^ 2 * δ * (eLpNorm Z 2 μ).toReal ^ 2)⁻¹ := by
  have h := hZ.integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_natCast_mul hμ
    (NNReal.sqrt 2 * K) (eLpNorm_le_sqrt_natCast_mul_of_le hmom) hδ
    (by rwa [exp_one_mul_sqrt_two_mul_sq])
  rwa [exp_one_mul_sqrt_two_mul_sq] at h

end MeasureTheory.MemLp

namespace MeasureTheory

open Filter
open scoped Topology

variable {F ι : Type*} [NormedAddCommGroup F] {l : Filter ι} [l.NeBot]
  [l.IsCountablyGenerated] {f : ι → Ω → F} {S : Ω → F}

/-- Let `μ` have total mass at most `1`. If the increments of an `L²`-convergent family
have hypercontractive even moments, `‖f m - f n‖_{2k} ≤ K √(2k - 1) ‖f m - f n‖₂`, then every
fixed exponential square moment of the remaining error is eventually finite. The increment
comparison need only hold eventually in the terminal index of the nontrivial, countably
generated filter. -/
theorem eventually_integrable_exp_mul_norm_sq_sub_of_tendsto_eLpNorm_sub
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hμ : μ Set.univ ≤ 1) (K : ℝ≥0)
    (hcomp : ∀ n, ∀ k : ℕ, 1 ≤ k → ∀ᶠ m in l,
      eLpNorm (f m - f n) (2 * k) μ ≤
        K * ENNReal.ofReal √(2 * k - 1) * eLpNorm (f m - f n) 2 μ)
    (h : Tendsto (fun n ↦ eLpNorm (f n - S) 2 μ) l (𝓝 0)) (δ : ℝ) :
    ∀ᶠ n in l, Integrable (fun ω ↦ exp (δ * ‖S ω - f n ω‖ ^ 2)) μ := by
  have hsmall : Tendsto (fun n ↦
      2 * exp 1 * K ^ 2 * δ * (eLpNorm (f n - S) 2 μ).toReal ^ 2) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2)
  filter_upwards [hsmall.eventually (gt_mem_nhds zero_lt_one),
    h.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn hfin
  have hmem : MemLp (S - f n) 2 μ :=
    (memLp_iff_eLpNorm_of_pos two_pos).2 (by simpa only [eLpNorm_sub_comm] using hfin)
  refine hmem.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_mul hμ K (fun k hk ↦ ?_) ?_
  · have hC : ((K * (√(2 * k - 1)).toNNReal : ℝ≥0) : ℝ≥0∞) = K * ENNReal.ofReal √(2 * k - 1) := by
      rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
    simpa only [eLpNorm_sub_comm, hC] using
      eLpNorm_sub_le_mul_of_increment_le_mul (q := (2 * k : ℝ≥0∞)) hf (by norm_num)
        (K * (√(2 * k - 1)).toNNReal) (by simpa only [hC] using hcomp n k hk) h
  · simpa only [eLpNorm_sub_comm] using hn

/-- Let `μ` have total mass at most `1`. An `L²` limit of essentially bounded functions
along a nontrivial, countably generated filter has every exponential square moment if the
increments satisfy a hypercontractive even-moment comparison
`‖f m - f n‖_{2k} ≤ K √(2k - 1) ‖f m - f n‖₂`. No common bound on the approximating functions,
completeness, or scalar structure is required. -/
theorem integrable_exp_mul_norm_sq_of_tendsto_eLpNorm_sub_of_bounded
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hμ : μ Set.univ ≤ 1)
    (hb : ∀ n, ∃ M : ℝ, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ M) (K : ℝ≥0)
    (hcomp : ∀ n, ∀ k : ℕ, 1 ≤ k → ∀ᶠ m in l,
      eLpNorm (f m - f n) (2 * k) μ ≤
        K * ENNReal.ofReal √(2 * k - 1) * eLpNorm (f m - f n) 2 μ)
    (h : Tendsto (fun n ↦ eLpNorm (f n - S) 2 μ) l (𝓝 0)) (δ : ℝ) :
    Integrable (fun ω ↦ exp (δ * ‖S ω‖ ^ 2)) μ := by
  have hS := TauCeti.aestronglyMeasurable_of_tendsto_eLpNorm_sub hf h
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  rcases le_or_gt 0 δ with hδ | hδ
  · obtain ⟨n, hn⟩ :=
      (eventually_integrable_exp_mul_norm_sq_sub_of_tendsto_eLpNorm_sub
        hf hμ K hcomp h (2 * δ)).exists
    obtain ⟨M, hM⟩ := hb n
    refine TauCeti.integrable_exp_of_ae_le_add
      ((hS.norm.pow 2).const_mul δ).aemeasurable hn
      (2 * δ * |M| ^ 2) ?_
    filter_upwards [hM] with ω hω
    have hnorm : ‖S ω‖ ≤ ‖S ω - f n ω‖ + |M| :=
      (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl (hω.trans (le_abs_self M)))
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      add_sq_le
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ]
  · exact TauCeti.integrable_exp_mul_of_ge δ 0 hδ.le
      (hS.norm.pow 2).aemeasurable (.of_forall fun _ ↦ sq_nonneg _)

end MeasureTheory
