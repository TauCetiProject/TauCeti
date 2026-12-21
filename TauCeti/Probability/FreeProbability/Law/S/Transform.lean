/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Probability.FreeProbability.Law.MultiplicativeConvolution
public import TauCeti.RingTheory.PowerSeries.EvalAt
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.Support.Bounded
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Determinacy

/-!
# The ψ-transform and the S-transform of a compactly supported measure

Let `μ` be a finite measure on `ℝ` concentrated on `[-r, r]`. Its *ψ-transform*

`ψ_μ(z) = ∫ z x / (1 - z x) dμ(x)`

is analytic on the disc `r |z| < 1`, where it is the reduced moment series
`∑_{n ≥ 1} (∫ xⁿ dμ) zⁿ`. When the mean `∫ x dμ = ψ_μ'(0)` is nonzero, `ψ_μ` has an analytic
inverse `ψ_μ⁻¹` near `0`, and the *S-transform* of `μ` is

`S_μ(w) = (1 + w) ψ_μ⁻¹(w) / w`,

extended analytically to `w = 0` by `S_μ(0) = 1 / ∫ x dμ`.

Here `S_μ(w)` is defined as the value at `w ∈ ℂ` of the formal S-series
`MeasureTheory.Measure.sSeries` of `μ`. The analytic-germ bridge proved here says that this series
has a positive radius of convergence, so `S_μ` is analytic at `0` with the formal S-series as its
Taylor series. Near `0` it satisfies Voiculescu's defining identities: `ψ_μ(w S_μ(w) / (1 + w)) = w`
and `ψ_μ(z) S_μ(ψ_μ(z)) = (1 + ψ_μ(z)) z`. The proof inverts `ψ_μ` with the analytic inverse
function theorem and identifies the Taylor series of the inverse with the compositional inverse
of the reduced moment series, which is how the formal S-series is built.

Consequently S-transforms that agree near `0` determine compactly supported laws, and the
multiplicativity of formal S-series under free multiplicative convolution becomes
`S_{μ ⊠ ν} = S_μ S_ν` near `0`. The S-transform of a point mass `δ_c` is the constant `c⁻¹`, and
dilating `μ` by `c` divides `S_μ` by `c`. The S-transform of the Marchenko–Pastur laws is in
`TauCeti.Probability.Distributions.MarchenkoPastur.SSeries`.

## Main definitions

* `MeasureTheory.Measure.psiTransform μ`: the ψ-transform `ψ_μ(z) = ∫ z x / (1 - z x) dμ(x)`.
* `MeasureTheory.Measure.sTransform μ hμ`: the S-transform of a measure `μ` of nonzero mean,
  the value of its formal S-series.

## Main results

* `MeasureTheory.Measure.hasSum_psiTransform` and
  `MeasureTheory.Measure.hasFPowerSeriesOnBall_psiTransform`: `ψ_μ(z) = ∑_{n ≥ 1} (∫ xⁿ dμ) zⁿ`
  for `r |z| < 1`, so `ψ_μ` is analytic on that disc.
* `MeasureTheory.Measure.psiTransform_inv`: `ψ_μ(ζ⁻¹) = -μ(ℝ) - ζ m_μ(ζ)` off the real axis, in
  terms of the resolvent transform `m_μ`.
* `MeasureTheory.Measure.deriv_psiTransform_zero` and
  `MeasureTheory.Measure.taylorSeries_psiTransform`: `ψ_μ'(0) = ∫ x dμ`, and the Taylor series of
  `ψ_μ` at `0` is the reduced moment series.
* `MeasureTheory.Measure.hasFPowerSeriesAt_sTransform` and
  `MeasureTheory.Measure.taylorSeries_sTransform`: the **analytic-germ bridge**, `S_μ` is analytic
  at `0` with the formal S-series as its Taylor series, which converges absolutely near `0`
  (`MeasureTheory.Measure.eventually_summable_norm_coeff_sSeries_smul_pow`).
* `MeasureTheory.Measure.eventually_psiTransform_mul_sTransform_div` and
  `MeasureTheory.Measure.eventually_psiTransform_mul_sTransform_psiTransform`: `w S_μ(w) / (1 + w)`
  is the inverse of `ψ_μ` near `0`.
* `MeasureTheory.Measure.ext_of_sTransform_eventuallyEq`: S-transforms that agree near `0`
  determine compactly supported finite measures of nonzero mean and equal mass.
* `MeasureTheory.Measure.sTransform_freeMulConv` and
  `MeasureTheory.Measure.sTransform_freeMulConv_eventuallyEq`: `S_{μ ⊠ ν} = S_μ S_ν` wherever both
  S-series converge absolutely, in particular near `0`.
* `MeasureTheory.Measure.sTransform_dirac` and `MeasureTheory.Measure.sTransform_map_const_mul`:
  `S_{δ_c} = c⁻¹` and `S_{μ ∘ (c ·)⁻¹} = c⁻¹ S_μ`.

## References

* D. Voiculescu, *Multiplication of certain non-commuting random variables*, J. Operator Theory
  18 (1987), 223–235.
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, §3.6.
* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 18.
-/

public section

noncomputable section

open Filter MeasureTheory PowerSeries TauCeti
open scoped Topology

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} {r : ℝ}

/-! ### The ψ-transform -/

/-- The **ψ-transform** `ψ_μ(z) = ∫ z x / (1 - z x) dμ(x)` of a measure `μ` on `ℝ`, at `z ∈ ℂ`.
For a finite measure concentrated on `[-r, r]` and `r |z| < 1` it is the reduced moment series
`∑_{n ≥ 1} (∫ xⁿ dμ) zⁿ` (`MeasureTheory.Measure.hasSum_psiTransform`). -/
def psiTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x, z * x / (1 - z * x) ∂μ

theorem psiTransform_def (μ : Measure ℝ) (z : ℂ) :
    μ.psiTransform z = ∫ x, z * x / (1 - z * x) ∂μ := (rfl)

/-- The ψ-transform vanishes at `0`. -/
@[simp]
theorem psiTransform_zero (μ : Measure ℝ) : μ.psiTransform 0 = 0 := by
  simp [psiTransform]

/-- **The ψ-transform and the resolvent transform.** For a finite measure `μ` and `ζ` off the real
axis, `ψ_μ(ζ⁻¹) = -μ(ℝ) - ζ m_μ(ζ)`, where `m_μ(ζ) = ∫ (x - ζ)⁻¹ dμ(x)` is the resolvent
transform of `μ`. -/
theorem psiTransform_inv [IsFiniteMeasure μ] {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    μ.psiTransform ζ⁻¹ = -(μ.real Set.univ : ℂ) - ζ * resolventTransform μ ζ := by
  have hζ0 : ζ ≠ 0 := fun h ↦ hζ (by simp [h])
  have hterm (x : ℝ) : ζ⁻¹ * x / (1 - ζ⁻¹ * x) = -1 - ζ * resolvent (R := ℝ) ζ x := by
    have hx : ζ - x ≠ 0 := fun h ↦ hζ (by simpa using congrArg Complex.im h)
    rw [Complex.resolvent_real_eq_inv, ← neg_sub ζ, inv_neg]
    field_simp
    ring
  simp_rw [psiTransform_def, hterm]
  rw [integral_sub (integrable_const _) ((integrable_resolvent_of_im_ne_zero hζ).const_mul ζ),
    integral_const_mul, resolventTransform_apply, integral_const, smul_neg, Complex.real_smul,
    mul_one]

/-- **Moment expansion of the ψ-transform.** For a finite measure `μ` concentrated on `[-r, r]`
and `r |z| < 1`, `ψ_μ(z) = ∑_{n ≥ 0} (∫ xⁿ⁺¹ dμ) zⁿ⁺¹`. -/
theorem hasSum_psiTransform [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) {z : ℂ}
    (hz : r * ‖z‖ < 1) :
    HasSum (fun n ↦ ((∫ x, x ^ (n + 1) ∂μ : ℝ) : ℂ) * z ^ (n + 1)) (μ.psiTransform z) := by
  -- Dominate the terms by a geometric series with nonnegative ratio `max r 0 * |z|`.
  set R := max r 0
  have hR : R * ‖z‖ < 1 := by
    rcases le_total r 0 with h | h
    · simp [R, max_eq_right h]
    · simpa only [R, max_eq_left h] using hz
  have hterm (n : ℕ) : ((∫ x, x ^ (n + 1) ∂μ : ℝ) : ℂ) * z ^ (n + 1) =
      ∫ x : ℝ, ((z : ℂ) * x) ^ (n + 1) ∂μ := by
    simp_rw [mul_pow, ← Complex.ofReal_pow, integral_const_mul, integral_complex_ofReal, mul_comm]
  simp_rw [hterm, psiTransform]
  refine hasSum_integral_of_dominated_convergence (fun n _ ↦ (R * ‖z‖) ^ (n + 1))
    (fun n ↦ by fun_prop) (fun n ↦ ?_) (ae_of_all _ fun _ ↦ ?_) (integrable_const _) ?_
  · filter_upwards [hμ] with x hx
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    gcongr
    exact hx.trans (le_max_left r 0)
  · exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) hR)
  · filter_upwards [hμ] with x hx
    have hq : ‖(z : ℂ) * x‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact (mul_le_mul_of_nonneg_right hx (norm_nonneg z)).trans_lt hz
    simpa only [pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hq).mul_left ((z : ℂ) * x)

/-- **The ψ-transform is analytic.** For a finite measure `μ` concentrated on `[-r, r]`, the
ψ-transform is analytic on the disc `r |z| < 1`, with the reduced moment series
`∑_{n ≥ 1} (∫ xⁿ dμ) zⁿ` as its power series at `0`. -/
theorem hasFPowerSeriesOnBall_psiTransform [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) :
    HasFPowerSeriesOnBall μ.psiTransform
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        if n = 0 then 0 else ((∫ x, x ^ n ∂μ : ℝ) : ℂ)) 0 (ENNReal.ofReal r)⁻¹ := by
  refine hasFPowerSeriesOnBall_of_hasSum_mul_pow (ENNReal.inv_pos.2 ENNReal.ofReal_ne_top)
    fun z hz ↦ (hasSum_nat_add_iff' 1).1 ?_
  have hz' : r * ‖z‖ < 1 := by
    rcases le_or_gt r 0 with h0 | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg z)).trans_lt one_pos
    rw [mem_eball_zero_iff, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hpos)] at hz
    calc r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hz hpos
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  simpa using hasSum_psiTransform hμ hz'

/-- The ψ-transform of a compactly supported finite measure has the reduced moment series
`∑_{n ≥ 1} (∫ xⁿ dμ) zⁿ` as its power series at `0`. -/
theorem hasFPowerSeriesAt_psiTransform [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    HasFPowerSeriesAt μ.psiTransform
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        if n = 0 then 0 else ((∫ x, x ^ n ∂μ : ℝ) : ℂ)) 0 := by
  obtain ⟨r, hr⟩ := exists_ae_norm_le_of_isBounded_support hμ.isBounded
  exact (hasFPowerSeriesOnBall_psiTransform (r := r) (by simpa only [Real.norm_eq_abs] using hr))
    |>.hasFPowerSeriesAt

/-- The ψ-transform of a compactly supported finite measure is analytic at `0`. -/
theorem analyticAt_psiTransform [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    AnalyticAt ℂ μ.psiTransform 0 :=
  (hasFPowerSeriesAt_psiTransform hμ).analyticAt

/-- The derivative of the ψ-transform of a compactly supported finite measure at `0` is the
mean. -/
theorem deriv_psiTransform_zero [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    deriv μ.psiTransform 0 = ((∫ x, x ∂μ : ℝ) : ℂ) := by
  rw [(hasFPowerSeriesAt_psiTransform hμ).deriv, FormalMultilinearSeries.ofScalars_apply_eq]
  simp

/-- The Taylor series of the ψ-transform at `0` is the reduced moment series
`M_μ - M_μ(0)`, for the moment series `M_μ = ∑_n (∫ xⁿ dμ) Xⁿ` with complex coefficients. -/
theorem taylorSeries_psiTransform [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    taylorSeries μ.psiTransform 0 =
      PowerSeries.map Complex.ofRealHom (PowerSeries.mk fun n ↦ ∫ x, x ^ n ∂μ) -
        C (constantCoeff
          (PowerSeries.map Complex.ofRealHom (PowerSeries.mk fun n ↦ ∫ x, x ^ n ∂μ))) := by
  ext n
  rw [(hasFPowerSeriesAt_psiTransform hμ).coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]
  rcases n with _ | n <;> simp

/-! ### The S-transform -/

/-- The **S-transform** `S_μ(w)` of a measure `μ` on `ℝ` of nonzero mean: the value at `w ∈ ℂ` of
the formal S-series `MeasureTheory.Measure.sSeries` of `μ`. For a compactly supported finite
measure the series converges near `0` (`MeasureTheory.Measure.hasFPowerSeriesAt_sTransform`), and
there `S_μ(w) = (1 + w) ψ_μ⁻¹(w) / w`. Where the series diverges, `S_μ(w)` is the junk value
`0`. -/
def sTransform (μ : Measure ℝ) (hμ : ∫ x, x ∂μ ≠ 0) (w : ℂ) : ℂ :=
  (μ.sSeries hμ).evalAt w

/-- The S-transform of `μ` at `w` is the value at `w` of the formal S-series of `μ`. -/
theorem sTransform_def (hμ : ∫ x, x ∂μ ≠ 0) (w : ℂ) :
    μ.sTransform hμ w = (μ.sSeries hμ).evalAt w := (rfl)

/-- The S-transform is the sum `∑ₙ sₙ wⁿ` of the coefficients `sₙ` of the formal S-series. -/
theorem sTransform_eq_tsum (hμ : ∫ x, x ∂μ ≠ 0) (w : ℂ) :
    μ.sTransform hμ w = ∑' n, ((coeff n (μ.sSeries hμ) : ℝ) : ℂ) * w ^ n := by
  rw [sTransform_def, evalAt_def]
  exact tsum_congr fun n ↦ Complex.real_smul

/-- The value of the S-transform at `0` is the inverse of the mean. -/
@[simp]
theorem sTransform_zero (hμ : ∫ x, x ∂μ ≠ 0) :
    μ.sTransform hμ 0 = (((∫ x, x ∂μ)⁻¹ : ℝ) : ℂ) := by
  simp [sTransform_def, evalAt_at_zero]

/-- The analytic inverse of the ψ-transform near `0`, for a compactly supported finite measure of
nonzero mean. -/
private theorem exists_analyticAt_psiTransform_inverse [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (hμ₀ : ∫ x, x ∂μ ≠ 0) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ (∀ᶠ w in 𝓝 0, μ.psiTransform (χ w) = w) ∧
      ∀ᶠ z in 𝓝 0, χ (μ.psiTransform z) = z := by
  have hψ := analyticAt_psiTransform hμ
  have hd : deriv μ.psiTransform 0 ≠ 0 := by
    rw [deriv_psiTransform_zero hμ]
    exact_mod_cast hμ₀
  have hs := hψ.hasStrictDerivAt
  refine ⟨hs.localInverse _ _ _ hd, ?_, ?_, ?_, hs.eventually_left_inverse hd⟩
  · simpa using hψ.analyticAt_localInverse hd
  · simpa using (hs.hasStrictFDerivAt_equiv hd).localInverse_apply_image
  · simpa using hs.eventually_right_inverse hd

/-- For an analytic inverse `χ` of the ψ-transform near `0`, the Taylor series of
`w ↦ (1 + w) χ(w) / w` at `0` is the formal S-series. -/
private theorem taylorSeries_one_add_mul_dslope [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    (hμ₀ : ∫ x, x ∂μ ≠ 0) {χ : ℂ → ℂ} (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = 0)
    (hψχ : ∀ᶠ w in 𝓝 0, μ.psiTransform (χ w) = w) :
    taylorSeries (fun w ↦ (1 + w) * dslope χ 0 w) 0 =
      PowerSeries.map Complex.ofRealHom (μ.sSeries hμ₀) := by
  set M : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ ∫ x, x ^ n ∂μ with hM
  have hM₁ : IsUnit (coeff 1 M) := by simpa [hM] using hμ₀.isUnit
  -- The Taylor series of `χ` is a right compositional inverse of that of `ψ_μ`.
  have hsubst : (taylorSeries μ.psiTransform 0).subst (taylorSeries χ 0) = X := by
    have h := taylorSeries_comp (F := μ.psiTransform)
      (by rw [hχ0]; exact analyticAt_psiTransform hμ) hχ
    rw [hχ0, map_zero, sub_zero] at h
    rw [← h, taylorSeries_congr (f := μ.psiTransform ∘ χ) (g := fun w ↦ w) hψχ, taylorSeries_id]
  have hT : taylorSeries χ 0 = X * taylorSeries (dslope χ 0) 0 := by
    rw [taylorSeries_eq_C_add_X_mul (f := χ), hχ0, map_zero, zero_add]
  -- So `dslope χ 0` has the boxed S-series of the moment series as its Taylor series.
  have hB : taylorSeries (dslope χ 0) 0 =
      PowerSeries.map Complex.ofRealHom (M.boxedSSeries hM₁) := by
    rw [map_boxedSSeries]
    exact eq_boxedSSeries_of_subst_X_mul_eq _
      (by rw [hM, ← taylorSeries_psiTransform hμ, ← hT, hsubst])
  have hg : (fun w ↦ (1 + w) * dslope χ 0 w) = ((fun _ ↦ (1 : ℂ)) + fun w ↦ w) * dslope χ 0 :=
    rfl
  rw [hg, taylorSeries_mul (f := (fun _ ↦ (1 : ℂ)) + fun w ↦ w) (g := dslope χ 0)
    (analyticAt_const.add analyticAt_id) (hχ.dslope 0), hB,
    taylorSeries_add (f := fun _ ↦ (1 : ℂ)) (g := fun w ↦ w) analyticAt_const analyticAt_id,
    taylorSeries_const, taylorSeries_id, sSeries_eq_one_add_X_mul_boxedSSeries, map_mul, map_add,
    map_one, map_X, map_one]

/-- For an analytic inverse `χ` of the ψ-transform near `0`, `w ↦ (1 + w) χ(w) / w` has the formal
S-series as its power series at `0`. -/
private theorem hasFPowerSeriesAt_one_add_mul_dslope [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (hμ₀ : ∫ x, x ∂μ ≠ 0) {χ : ℂ → ℂ} (hχ : AnalyticAt ℂ χ 0)
    (hχ0 : χ 0 = 0) (hψχ : ∀ᶠ w in 𝓝 0, μ.psiTransform (χ w) = w) :
    HasFPowerSeriesAt (fun w ↦ (1 + w) * dslope χ 0 w)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n (μ.sSeries hμ₀) : ℝ) : ℂ)) 0 := by
  have hg : AnalyticAt ℂ (fun w ↦ (1 + w) * dslope χ 0 w) 0 :=
    (analyticAt_const.add analyticAt_id).mul (hχ.dslope 0)
  obtain ⟨p, hp⟩ := hg
  have hpc : p = FormalMultilinearSeries.ofScalars ℂ
      fun n ↦ ((coeff n (μ.sSeries hμ₀) : ℝ) : ℂ) := by
    rw [← FormalMultilinearSeries.ofScalars_coeff p]
    congr 1
    funext n
    rw [← hp.coeff_taylorSeries, taylorSeries_one_add_mul_dslope hμ hμ₀ hχ hχ0 hψχ, coeff_map,
      Complex.ofRealHom_eq_coe]
  exact hpc ▸ hp

/-- For an analytic inverse `χ` of the ψ-transform near `0`, `S_μ(w) = (1 + w) χ(w) / w` near `0`,
with value `χ'(0)` at `w = 0`. -/
private theorem sTransform_eventuallyEq_one_add_mul_dslope [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (hμ₀ : ∫ x, x ∂μ ≠ 0) {χ : ℂ → ℂ} (hχ : AnalyticAt ℂ χ 0)
    (hχ0 : χ 0 = 0) (hψχ : ∀ᶠ w in 𝓝 0, μ.psiTransform (χ w) = w) :
    μ.sTransform hμ₀ =ᶠ[𝓝 0] fun w ↦ (1 + w) * dslope χ 0 w := by
  obtain ⟨ρ, hρ⟩ := hasFPowerSeriesAt_one_add_mul_dslope hμ hμ₀ hχ hχ0 hψχ
  filter_upwards [Metric.eball_mem_nhds 0 hρ.r_pos] with w hw
  rw [sTransform_eq_tsum]
  exact (hρ.hasSum_ofScalars (mem_eball_zero_iff.1 hw)).tsum_eq

/-- **The analytic-germ bridge.** The S-transform of a compactly supported finite measure of
nonzero mean is analytic at `0`, with the formal S-series as its power series there. -/
theorem hasFPowerSeriesAt_sTransform [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    (hμ₀ : ∫ x, x ∂μ ≠ 0) :
    HasFPowerSeriesAt (μ.sTransform hμ₀)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n (μ.sSeries hμ₀) : ℝ) : ℂ)) 0 := by
  obtain ⟨χ, hχ, hχ0, hψχ, -⟩ := exists_analyticAt_psiTransform_inverse hμ hμ₀
  exact (hasFPowerSeriesAt_one_add_mul_dslope hμ hμ₀ hχ hχ0 hψχ).congr
    (sTransform_eventuallyEq_one_add_mul_dslope hμ hμ₀ hχ hχ0 hψχ).symm

/-- The S-transform of a compactly supported finite measure of nonzero mean is analytic at `0`. -/
theorem analyticAt_sTransform [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    (hμ₀ : ∫ x, x ∂μ ≠ 0) : AnalyticAt ℂ (μ.sTransform hμ₀) 0 :=
  (hasFPowerSeriesAt_sTransform hμ hμ₀).analyticAt

/-- The Taylor series at `0` of the S-transform of a compactly supported finite measure of nonzero
mean is its formal S-series. -/
theorem taylorSeries_sTransform [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    (hμ₀ : ∫ x, x ∂μ ≠ 0) :
    taylorSeries (μ.sTransform hμ₀) 0 = PowerSeries.map Complex.ofRealHom (μ.sSeries hμ₀) := by
  ext n
  rw [(hasFPowerSeriesAt_sTransform hμ hμ₀).coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, coeff_map]
  rfl

/-- Near `0`, the S-series of a compactly supported finite measure of nonzero mean converges
absolutely. -/
theorem eventually_summable_norm_coeff_sSeries_smul_pow [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (hμ₀ : ∫ x, x ∂μ ≠ 0) :
    ∀ᶠ w in 𝓝 (0 : ℂ), Summable fun n ↦ ‖coeff n (μ.sSeries hμ₀) • w ^ n‖ := by
  obtain ⟨ρ, hρ⟩ := hasFPowerSeriesAt_sTransform hμ hμ₀
  filter_upwards [Metric.eball_mem_nhds 0 (hρ.r_pos.trans_le hρ.r_le)] with w hw
  refine (FormalMultilinearSeries.summable_norm_apply _ hw).congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, Complex.real_smul, smul_eq_mul]

/-! ### The S-transform inverts the ψ-transform -/

/-- **The S-transform inverts the ψ-transform.** For a compactly supported finite measure `μ` of
nonzero mean, `ψ_μ(w S_μ(w) / (1 + w)) = w` for `w` near `0`. -/
theorem eventually_psiTransform_mul_sTransform_div [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (hμ₀ : ∫ x, x ∂μ ≠ 0) :
    ∀ᶠ w in 𝓝 0, μ.psiTransform (w * μ.sTransform hμ₀ w / (1 + w)) = w := by
  obtain ⟨χ, hχ, hχ0, hψχ, -⟩ := exists_analyticAt_psiTransform_inverse hμ hμ₀
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
  filter_upwards [sTransform_eventuallyEq_one_add_mul_dslope hμ hμ₀ hχ hχ0 hψχ, hψχ, h1]
    with w hSw hw h1w
  have hχw := sub_smul_dslope χ 0 w
  rw [sub_zero, hχ0, sub_zero, smul_eq_mul] at hχw
  rwa [hSw, mul_left_comm, hχw, mul_div_cancel_left₀ _ h1w]

/-- **The S-transform inverts the ψ-transform**, in the form `ψ_μ(z) S_μ(ψ_μ(z)) = (1 + ψ_μ(z)) z`
for `z` near `0`, for a compactly supported finite measure `μ` of nonzero mean. -/
theorem eventually_psiTransform_mul_sTransform_psiTransform [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (hμ₀ : ∫ x, x ∂μ ≠ 0) :
    ∀ᶠ z in 𝓝 0, μ.psiTransform z * μ.sTransform hμ₀ (μ.psiTransform z) =
      (1 + μ.psiTransform z) * z := by
  obtain ⟨χ, hχ, hχ0, hψχ, hχψ⟩ := exists_analyticAt_psiTransform_inverse hμ hμ₀
  have hψ : Tendsto μ.psiTransform (𝓝 0) (𝓝 0) := by
    simpa using (analyticAt_psiTransform hμ).continuousAt.tendsto
  filter_upwards [hψ.eventually (sTransform_eventuallyEq_one_add_mul_dslope hμ hμ₀ hχ hχ0 hψχ),
    hχψ] with z hSz hz
  have hχz := sub_smul_dslope χ 0 (μ.psiTransform z)
  rw [sub_zero, hχ0, sub_zero, smul_eq_mul, hz] at hχz
  rw [hSz, mul_left_comm, hχz]

/-! ### Uniqueness and free multiplicative convolution -/

/-- **S-transforms determine compactly supported laws.** Two compactly supported finite measures
of the same total mass and nonzero means, whose S-transforms agree near `0`, are equal. -/
theorem ext_of_sTransform_eventuallyEq {ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (hmass : μ Set.univ = ν Set.univ)
    (hμ₀ : ∫ x, x ∂μ ≠ 0) (hν₀ : ∫ x, x ∂ν ≠ 0)
    (h : μ.sTransform hμ₀ =ᶠ[𝓝 0] ν.sTransform hν₀) : μ = ν := by
  have heq := FormalMultilinearSeries.ofScalars_series_injective (𝕜 := ℂ) (E := ℂ)
    ((hasFPowerSeriesAt_sTransform hμ hμ₀).eq_formalMultilinearSeries_of_eventually
      (hasFPowerSeriesAt_sTransform hν hν₀) h)
  refine ext_of_sSeries_eq (.of_isCompact_of_measure_compl_eq_zero hν measure_compl_support)
    hmass hμ₀ hν₀ (PowerSeries.ext fun n ↦ ?_)
  exact_mod_cast congrFun heq n

/-- **S-transforms are multiplicative.** For a compactly supported probability measure `μ` on
`[0, ∞)` and a compactly supported probability measure `ν`, both of nonzero mean,
`S_{μ ⊠ ν}(w) = S_μ(w) S_ν(w)` wherever the S-series of `μ` and `ν` converge absolutely. -/
theorem sTransform_freeMulConv {ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hμ₀ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : IsCompact ν.support)
    (hμm : ∫ x, x ∂μ ≠ 0) (hνm : ∫ x, x ∂ν ≠ 0) {w : ℂ}
    (hμw : Summable fun n ↦ ‖coeff n (μ.sSeries hμm) • w ^ n‖)
    (hνw : Summable fun n ↦ ‖coeff n (ν.sSeries hνm) • w ^ n‖) :
    (μ.freeMulConv ν).sTransform (by
        rw [integral_id_freeMulConv hμ hμ₀ hν]
        exact mul_ne_zero hμm hνm) w =
      μ.sTransform hμm w * ν.sTransform hνm w := by
  rw [sTransform_def, sSeries_freeMulConv hμ hμ₀ hν hμm hνm, evalAt_mul_of_summable_norm hμw hνw,
    sTransform_def, sTransform_def]

/-- **S-transforms are multiplicative near `0`.** For a compactly supported probability measure
`μ` on `[0, ∞)` and a compactly supported probability measure `ν`, both of nonzero mean,
`S_{μ ⊠ ν} = S_μ S_ν` on a neighbourhood of `0`. -/
theorem sTransform_freeMulConv_eventuallyEq {ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsCompact μ.support) (hμ₀ : ∀ᵐ x ∂μ, 0 ≤ x)
    (hν : IsCompact ν.support) (hμm : ∫ x, x ∂μ ≠ 0) (hνm : ∫ x, x ∂ν ≠ 0) :
    (μ.freeMulConv ν).sTransform (by
        rw [integral_id_freeMulConv hμ hμ₀ hν]
        exact mul_ne_zero hμm hνm) =ᶠ[𝓝 0]
      fun w ↦ μ.sTransform hμm w * ν.sTransform hνm w := by
  filter_upwards [eventually_summable_norm_coeff_sSeries_smul_pow hμ hμm,
    eventually_summable_norm_coeff_sSeries_smul_pow hν hνm] with w hμw hνw
  exact sTransform_freeMulConv hμ hμ₀ hν hμm hνm hμw hνw

/-! ### Point masses and dilations -/

/-- **The S-transform of a point mass.** For `c ≠ 0`, `S_{δ_c}` is the constant `c⁻¹`. -/
@[simp]
theorem sTransform_dirac {c : ℝ} (hc : ∫ x, x ∂(dirac c) ≠ 0) (w : ℂ) :
    (dirac c).sTransform hc w = ((c⁻¹ : ℝ) : ℂ) := by
  rw [sTransform_def, sSeries_dirac, evalAt_C]
  rfl

/-- **The S-transform of a dilation.** Dilating a measure of nonzero mean by a scalar `c ≠ 0`
divides its S-transform by `c`: `S_{μ ∘ (c ·)⁻¹}(w) = c⁻¹ S_μ(w)`. -/
theorem sTransform_map_const_mul (hμ : ∫ x, x ∂μ ≠ 0) {c : ℝ} (hc : c ≠ 0) (w : ℂ) :
    (μ.map (c * ·)).sTransform (by
      simpa using (integral_pow_map_const_mul μ c 1).trans_ne (by simpa using mul_ne_zero hc hμ))
      w = ((c⁻¹ : ℝ) : ℂ) * μ.sTransform hμ w := by
  rw [sTransform_def, sSeries_map_const_mul μ hμ hc, ← smul_eq_C_mul, sTransform_def, evalAt_def,
    evalAt_def, ← Complex.real_smul, ← tsum_const_smul'']
  exact tsum_congr fun n ↦ by rw [coeff_smul, smul_eq_mul, mul_smul]

end MeasureTheory.Measure
