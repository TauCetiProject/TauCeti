/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EuclideanAbelTransform.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Inversion of the Euclidean Abel transform

The Abel transform `𝒜f(x) = 2 ∫_x^∞ r (r² - x²)^(-1/2) f(r) dr` (`TauCeti.euclideanAbelTransform`)
is inverted by a second Abel-type integral followed by a derivative. The kernel identity
`∫_r^s x (x² - r²)^(-1/2) (s² - x²)^(-1/2) dx = π / 2` (the Beta integral `Β(1/2, 1/2) = π` after
the substitution `v = x²`) and Fubini give, for `r ≥ 0` and `s f(s)` integrable on `(r, ∞)`,
`∫_r^∞ x (x² - r²)^(-1/2) 𝒜f(x) dx = π ∫_r^∞ s f(s) ds`, both integrals absolutely convergent.
The Lebesgue differentiation theorem then recovers `-π r f(r)` at almost every `r > 0`. For `f` of
class `C¹` with compact support, differentiation under the integral sign in
`𝒜f(x) = 2 ∫_0^∞ f(√(s² + x²)) ds` gives `(𝒜f)'(x) = x 𝒜[ρ⁻¹ f'(ρ)](x)`, and the integrated
formula applied to `ρ⁻¹ f'(ρ)` gives the derivative form `f(r) = -π⁻¹ ∫_r^∞ (𝒜f)'(x)
(x² - r²)^(-1/2) dx`, with no differentiation under a moving singularity.

## Main results

* `TauCeti.integral_Ioo_div_sqrt_mul_sqrt`: the kernel identity, for `0 ≤ r < s`.
* `TauCeti.integral_Ioi_div_sqrt_smul_euclideanAbelTransform`: the integrated inversion formula.
* `TauCeti.ae_hasDerivAt_euclideanAbelTransform_inversion`: if `r f(r)` is integrable on `(0, ∞)`,
  then `d/dr ∫_r^∞ x (x² - r²)^(-1/2) 𝒜f(x) dx = -π r f(r)` at almost every `r > 0`.
* `TauCeti.hasDerivAt_euclideanAbelTransform`: `(𝒜f)'(x) = x 𝒜[ρ⁻¹ f'(ρ)](x)` for `f` of class
  `C¹` with compact support and `x ≠ 0`.
* `TauCeti.euclideanAbelTransform_inversion_deriv`: the derivative form of the inversion, for `f`
  of class `C¹` with compact support and `r ≥ 0`.

The values are in a real Banach space; where completeness is not needed (the integrated formula,
the derivative of the transform) it is not assumed.

## References

* S. R. Deans, *Radon and Abel transforms*, in A. D. Poularikas (ed.), *The Transforms and
  Applications Handbook*, 3rd ed., CRC Press, 2010, Chapter 8, (8.119c) and (8.120c), p. 8-24,
  and Example 8.33, p. 8-25.
* R. N. Bracewell, *The Fourier Transform and Its Applications*, 2nd ed., McGraw-Hill, 1978,
  Chapter 12, pp. 263–264.
* B. Rubin, *Introduction to Radon Transforms: With Elements of Fractional Calculus and Harmonic
  Analysis*, 2nd ed., Encyclopedia of Mathematics and its Applications 191, Cambridge University
  Press, 2027, Theorem 4.20 and (4.3.11)–(4.3.14), p. 136.
-/

public section

open MeasureTheory Set Filter Function Metric
open scoped Real Topology

namespace TauCeti

/-! ### The kernel integral -/

/-- The kernel integral of Abel inversion: for `0 ≤ r < s`,
`∫_r^s x / (√(x² - r²) √(s² - x²)) dx = π / 2`. -/
theorem integral_Ioo_div_sqrt_mul_sqrt {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∫ x in Ioo r s, x / (√(x ^ 2 - r ^ 2) * √(s ^ 2 - x ^ 2)) = π / 2 := by
  -- substitute `v = x²`, which maps `(r, s)` onto `(r², s²)`, and use `Β(1/2, 1/2) = π`
  have hmono : StrictMonoOn (fun x : ℝ ↦ x ^ 2) (Icc r s) :=
    (pow_left_strictMonoOn₀ two_ne_zero).mono fun x hx ↦ hr.trans hx.1
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x _ ↦ (hasDerivAt_pow 2 x).hasDerivWithinAt) (hmono.injOn.mono Ioo_subset_Icc_self)
    (fun v : ℝ ↦ (v - r ^ 2) ^ ((1 / 2 : ℝ) - 1) * (s ^ 2 - v) ^ ((1 / 2 : ℝ) - 1))
  -- the Beta integral over `(r², s²)` carries the factor `(s² - r²)^0`, which is `1`
  rw [ContinuousOn.image_Ioo_of_strictMonoOn hrs.le (by fun_prop) hmono,
    integral_Ioo_sub_rpow_mul_sub_rpow (by norm_num) (by norm_num) (pow_lt_pow_left₀ hrs hr
      two_ne_zero), ProbabilityTheory.beta_one_half_one_half,
    show (s ^ 2 - r ^ 2) ^ ((1 / 2 : ℝ) + 1 / 2 - 1) = 1 by norm_num] at h
  rw [← mul_one π, h, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hx0 : 0 < x := hr.trans_lt hx.1
  -- both powers are `(·)^(-1/2)`, that is `(√·)⁻¹`
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, ← Real.inv_sqrt_eq_rpow, ← Real.inv_sqrt_eq_rpow,
    smul_eq_mul, abs_of_pos (by positivity)]
  field_simp
  ring

/-! ### The integrated inversion formula -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The integrated Abel inversion formula**: for `r ≥ 0` and `s f(s)` integrable on `(r, ∞)`,
`∫_r^∞ x (x² - r²)^(-1/2) 𝒜f(x) dx = π ∫_r^∞ s f(s) ds`. -/
theorem integral_Ioi_div_sqrt_smul_euclideanAbelTransform {r : ℝ} (hr : 0 ≤ r) {f : ℝ → E}
    (hf : IntegrableOn (fun s ↦ s • f s) (Ioi r)) :
    ∫ x in Ioi r, (x / √(x ^ 2 - r ^ 2)) • euclideanAbelTransform f x =
      π • ∫ s in Ioi r, s • f s := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  set K : ℝ → ℝ → ℝ := fun x s ↦ x / (√(x ^ 2 - r ^ 2) * √(s ^ 2 - x ^ 2)) with hK
  -- for `s > r` the kernel integrates to `π / 2` over `x ∈ (r, ∞)`
  have hKint : ∀ s ∈ Ioi r, ∫ x in Ioi r, K x s = π / 2 := fun s hs ↦ by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self,
      integral_Ioo_div_sqrt_mul_sqrt hr hs]
    rintro x ⟨hrx, hxs⟩
    have hsx : s ≤ x := not_lt.1 fun h ↦ hxs ⟨hrx, h⟩
    simp only [hK, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ (hr.trans hs.le) hsx
      2)), mul_zero, div_zero]
  have hKi : ∀ s ∈ Ioi r, IntegrableOn (fun x ↦ K x s) (Ioi r) := fun s hs ↦
    Integrable.of_integral_ne_zero (by rw [hKint s hs]; positivity)
  have hK0 : ∀ x ∈ Ioi r, ∀ s, 0 ≤ K x s := fun x hx s ↦
    div_nonneg (hr.trans (le_of_lt hx)) (by positivity)
  have hmeas : AEStronglyMeasurable (uncurry fun x s ↦ K x s • (s • f s))
      ((volume.restrict (Ioi r)).prod (volume.restrict (Ioi r))) :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ K p.1 p.2)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable.comp_snd
  have hint : Integrable (uncurry fun x s ↦ K x s • (s • f s))
      ((volume.restrict (Ioi r)).prod (volume.restrict (Ioi r))) := by
    refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hKi s hs).smul_const (s • f s)
    · refine (hf.norm.const_mul (π / 2)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [← hKint s hs, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      simp only [uncurry_apply_pair, norm_smul (K x s), Real.norm_of_nonneg (hK0 x hx s)]
  calc ∫ x in Ioi r, (x / √(x ^ 2 - r ^ 2)) • euclideanAbelTransform f x
      = ∫ x in Ioi r, (2 : ℝ) • ∫ s in Ioi r, K x s • (s • f s) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        rw [euclideanAbelTransform_eq_integral_Ioi hr (le_of_lt hx), smul_comm, ← integral_smul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        simp only [hK]
        module
    _ = (2 : ℝ) • ∫ s in Ioi r, (∫ x in Ioi r, K x s) • (s • f s) := by
        rw [integral_smul, integral_integral_swap hint]
        simp only [integral_smul_const]
    _ = π • ∫ s in Ioi r, s • f s := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hKint s hs], integral_smul]
        module

/-! ### Inversion almost everywhere -/

/-- **Inversion of the Euclidean Abel transform**: if `r f(r)` is integrable on `(0, ∞)`, then
at almost every `r > 0`, `d/dr ∫_r^∞ x (x² - r²)^(-1/2) 𝒜f(x) dx = -π r f(r)`. -/
theorem ae_hasDerivAt_euclideanAbelTransform_inversion [CompleteSpace E] {f : ℝ → E}
    (hf : IntegrableOn (fun r ↦ r • f r) (Ioi 0)) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      HasDerivAt
        (fun r ↦ ∫ x in Ioi r, (x / √(x ^ 2 - r ^ 2)) • euclideanAbelTransform f x)
        ((-(π * r)) • f r) r := by
  -- extend `r f(r)` by `0` to a function integrable on `ℝ` and apply Lebesgue differentiation
  set g : ℝ → E := (Ioi 0).indicator fun s ↦ s • f s with hg
  have hgi : Integrable g := (integrable_indicator_iff measurableSet_Ioi).2 hf
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hgi.locallyIntegrable] with r hr hr0
  have heq : (fun ρ ↦ ∫ x in Ioi ρ, (x / √(x ^ 2 - ρ ^ 2)) • euclideanAbelTransform f x) =ᶠ[𝓝 r]
      fun ρ ↦ π • ((∫ t in Ioi 0, g t) - ∫ t in (0 : ℝ)..ρ, g t) := by
    filter_upwards [Ioi_mem_nhds hr0] with ρ hρ
    have hgρ : ∫ t in Ioi ρ, g t = ∫ t in Ioi ρ, t • f t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        indicator_of_mem (mem_Ioi.2 (hρ.trans ht)) _
    rw [integral_Ioi_div_sqrt_smul_euclideanAbelTransform hρ.le
      (hf.mono_set (Ioi_subset_Ioi hρ.le)), ← intervalIntegral.integral_Ioi_sub_Ioi
      hgi.integrableOn hρ.le, sub_sub_cancel, hgρ]
  refine (((hr 0).const_sub _).const_smul π).congr_of_eventuallyEq heq |>.congr_deriv ?_
  rw [hg, indicator_of_mem (mem_Ioi.2 hr0)]
  module

/-! ### The derivative form -/

omit [NormedSpace ℝ E] in
/-- If `‖φ‖ ≤ C` and `φ` vanishes outside `[-R, R]`, then `‖φ(√(s² + y²))‖` is at most `C` for
`|s| ≤ R` and vanishes for `|s| > R`, whatever `y`. -/
private lemma norm_comp_sqrt_sq_add_le {φ : ℝ → E} {C R : ℝ} (hC : ∀ ρ, ‖φ ρ‖ ≤ C)
    (hR : tsupport φ ⊆ closedBall 0 R) (s y : ℝ) :
    ‖φ √(s ^ 2 + y ^ 2)‖ ≤ (closedBall (0 : ℝ) R).indicator (fun _ ↦ C) s := by
  by_cases hs : s ∈ closedBall (0 : ℝ) R
  · rw [indicator_of_mem hs]
    exact hC _
  rw [indicator_of_notMem hs, image_eq_zero_of_notMem_tsupport (f := φ) fun h ↦ hs ?_, norm_zero]
  have h' := hR h
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h'
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  exact (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))).trans h'

/-- The derivative of the Abel transform of a `C¹` function with compact support: for `x ≠ 0`,
`(𝒜f)'(x) = x 𝒜[ρ⁻¹ f'(ρ)](x)`; for `x > 0` this is `2x ∫_x^∞ f'(ρ) (ρ² - x²)^(-1/2) dρ`. -/
theorem hasDerivAt_euclideanAbelTransform {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (euclideanAbelTransform f)
      (x • euclideanAbelTransform (fun ρ ↦ ρ⁻¹ • deriv f ρ) x) x := by
  obtain ⟨C₀, hC₀⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨C, hC⟩ := (hf.continuous_deriv le_rfl).bounded_above_of_compact_support hc.deriv
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hbound : ∀ D, Integrable ((closedBall (0 : ℝ) R).indicator fun _ ↦ D)
      (volume.restrict (Ioi 0)) := fun D : ℝ ↦
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)).integrableOn
  -- differentiate `y ↦ f(√(s² + y²))` for `y ≠ 0`
  have hderiv : ∀ s, ∀ y ∈ ({0}ᶜ : Set ℝ), HasDerivAt (fun y ↦ f √(s ^ 2 + y ^ 2))
      ((y / √(s ^ 2 + y ^ 2)) • deriv f √(s ^ 2 + y ^ 2)) y := fun s y hy ↦ by
    have h := Real.hasDerivAt_sqrt_sq_add (p := s ^ 2) y
      (by have hy' : y ≠ 0 := hy; positivity)
    simp only [add_comm _ (s ^ 2)] at h
    exact ((hf.differentiable one_ne_zero _).hasDerivAt).scomp y h
  have hratio : ∀ s y : ℝ, ‖y / √(s ^ 2 + y ^ 2)‖ ≤ 1 := fun s y ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg s)))
      (Real.sqrt_nonneg _)
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := fun y s ↦ f √(s ^ 2 + y ^ 2))
    (bound := (closedBall (0 : ℝ) R).indicator fun _ ↦ C) (isOpen_compl_singleton.mem_nhds hx)
    (Eventually.of_forall fun y ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
    ((hbound C₀).mono' (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ norm_comp_sqrt_sq_add_le hC₀ hR s x))
    ((by fun_prop : Measurable fun s : ℝ ↦ x / √(s ^ 2 + x ^ 2)).aestronglyMeasurable.smul
      ((hf.continuous_deriv le_rfl).comp (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun s y _ ↦ (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (hratio s y)).trans (norm_comp_sqrt_sq_add_le hC ((tsupport_deriv_subset).trans hR) s y)))
    (hbound C) (ae_of_all _ fun s y hy ↦ hderiv s y hy)
  rw [funext (euclideanAbelTransform_eq_integral_sqrt f), euclideanAbelTransform_eq_integral_sqrt,
    smul_comm x, ← integral_smul]
  refine (h.const_smul (2 : ℝ)).congr_deriv ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  module

/-- **The derivative form of Abel inversion**: for `f` of class `C¹` with compact support and
`r ≥ 0`, `f(r) = -π⁻¹ ∫_r^∞ (𝒜f)'(x) (x² - r²)^(-1/2) dx`. -/
theorem euclideanAbelTransform_inversion_deriv [CompleteSpace E] {f : ℝ → E}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {r : ℝ} (hr : 0 ≤ r) :
    f r = -π⁻¹ • ∫ x in Ioi r, (√(x ^ 2 - r ^ 2))⁻¹ • deriv (euclideanAbelTransform f) x := by
  have hdi : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  -- `s (s⁻¹ f'(s)) = f'(s)` for `s > r ≥ 0`
  have hsh : ∀ s ∈ Ioi r, s • (s⁻¹ • deriv f s) = deriv f s := fun s hs ↦
    smul_inv_smul₀ (hr.trans_lt hs).ne' _
  have key := integral_Ioi_div_sqrt_smul_euclideanAbelTransform hr
    (hdi.integrableOn.congr_fun (fun s hs ↦ (hsh s hs).symm) measurableSet_Ioi)
  -- `∫_r^∞ f' = -f(r)`, since `f` vanishes at infinity
  rw [setIntegral_congr_fun measurableSet_Ioi hsh, integral_Ioi_of_hasDerivAt_of_tendsto
    hf.continuous.continuousWithinAt (fun s _ ↦ (hf.differentiable one_ne_zero s).hasDerivAt)
    hdi.integrableOn (hc.is_zero_at_infty.mono_left atTop_le_cocompact), zero_sub] at key
  -- `(x² - r²)^(-1/2) (𝒜f)'(x)` is the integrand of the integrated formula
  have hint : ∀ x ∈ Ioi r, (√(x ^ 2 - r ^ 2))⁻¹ • deriv (euclideanAbelTransform f) x =
      (x / √(x ^ 2 - r ^ 2)) • euclideanAbelTransform (fun ρ ↦ ρ⁻¹ • deriv f ρ) x := fun x hx ↦ by
    rw [(hasDerivAt_euclideanAbelTransform hf hc (hr.trans_lt hx).ne').deriv]
    module
  rw [setIntegral_congr_fun measurableSet_Ioi hint, key]
  match_scalars
  field_simp

end TauCeti
