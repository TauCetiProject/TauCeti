/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Distribution.TemperedDistribution.LinearEquiv
public import TauCeti.Analysis.Sobolev.BesselPotential.ChangeOfVariables
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# Dilations of the Bessel-potential spaces

Let `E` be a finite-dimensional real inner product space of dimension `n`, and let `c ≠ 0`. The
dilation `u ↦ u (c • ·)` of the variable is an isomorphism of the Bessel-potential space
`H^{s,p}(E, F)` for every real order `s` and `1 < p < ∞` (`BesselPotentialSpace.dilate`), the case
of a linear map of the pullback `BesselPotentialSpace.compCLE`. On Schwartz functions it is
`SchwartzMap.dilate`, and its inverse is the dilation by `c⁻¹`.

For `p = 2` this file computes its effect on the norm. The Fourier transform of `φ (c • ·)` is
`|c|⁻ⁿ 𝓕 φ (c⁻¹ • ·)` (`SchwartzMap.fourier_dilate_apply`), so the change of variables
`ξ = c • η` gives, for a Schwartz function `φ`,

`‖φ (c • ·)‖²_{H^s} = |c|⁻ⁿ ∫ (1 + ‖c • η‖ ^ 2) ^ s ‖𝓕 φ η‖² dη`

(`BesselPotentialSpace.norm_dilate_toBesselPotentialSpaceCLM_sq`). The weight
`(1 + ‖c • η‖ ^ 2) ^ s` is at most `max 1 (|c| ^ (2 s))` times `(1 + ‖η‖ ^ 2) ^ s`
(`TauCeti.one_add_norm_smul_sq_rpow_le_max_mul`) and Schwartz functions are dense in `H^s`, which
gives the upper bound below; applied to the inverse dilation by `c⁻¹`, it gives the lower bound.
So for every `u ∈ H^s`

`|c|⁻ⁿ min 1 (|c| ^ (2 s)) ‖u‖² ≤ ‖u (c • ·)‖²_{H^s} ≤ |c|⁻ⁿ max 1 (|c| ^ (2 s)) ‖u‖²`

(`BesselPotentialSpace.norm_dilate_sq_le`,
`BesselPotentialSpace.min_mul_norm_sq_le_norm_dilate_sq`). The constants are the extreme values of
the ratio `(1 + ‖c • η‖ ^ 2) ^ s / (1 + ‖η‖ ^ 2) ^ s`, at `η = 0` and as `‖η‖ → ∞`. The factor
`|c|⁻ⁿ` is the change of volume, and the factor `|c| ^ (2 s)` the scaling of `s` derivatives; it is
the Sobolev counterpart of the scaling laws for the `Lᵖ` norms of the derivatives of a dilated
function (`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_comp_smul`). These are the factors by
which a field concentrated at the length scale `|c|⁻¹`, such as a plane vortex grafted into a
normal disc of a curve at the scale of the large parameter, is measured in a fixed Sobolev norm.

## Main declarations

* `BesselPotentialSpace.dilate`: the dilation `u ↦ u (c • ·)` as an isomorphism of `H^{s,p}`, with
  its distribution (`BesselPotentialSpace.toDistr_dilate`), its value on Schwartz functions
  (`BesselPotentialSpace.dilate_toBesselPotentialSpaceCLM`) and its inverse
  (`BesselPotentialSpace.dilate_symm`).
* `BesselPotentialSpace.norm_dilate_toBesselPotentialSpaceCLM_sq`: the norm of the dilate of a
  Schwartz function on the Fourier side.
* `BesselPotentialSpace.norm_dilate_sq_le`,
  `BesselPotentialSpace.min_mul_norm_sq_le_norm_dilate_sq`: the two-sided bound of the norm of a
  dilate in `H^s`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334 (the rescaled norms of fields concentrating at the
  vortex scale).
-/

public noncomputable section

open MeasureTheory Module TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace FourierTransform

namespace BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (F) in
/-- **Dilation of the variable on `H^{s,p}`.** For `c ≠ 0`, `1 < p < ∞` and every real order `s`,
the pullback `u ↦ u (c • ·)` of tempered distributions (`BesselPotentialSpace.toDistr_dilate`)
restricts to an isomorphism of `H^{s,p}(E, F)`. On a Schwartz function `φ` it is `φ (c • ·)`
(`BesselPotentialSpace.dilate_toBesselPotentialSpaceCLM`), and its inverse is the dilation by
`c⁻¹` (`BesselPotentialSpace.dilate_symm`). -/
def dilate (hp : 1 < p) (hp_top : p ≠ ∞) (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    H^{s, p}(E, F) ≃L[ℂ] H^{s, p}(E, F) :=
  compCLE F hp hp_top s (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : E ≃L[ℝ] E).toEquiv
    (by
      rw [ContinuousLinearEquiv.coe_toEquiv]
      exact ((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : E ≃L[ℝ] E) :
        E →L[ℝ] E).hasTemperateGrowth)
    (by
      rw [ContinuousLinearEquiv.coe_toEquiv_symm]
      exact (((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : E ≃L[ℝ] E).symm :
        E →L[ℝ] E)).hasTemperateGrowth)
    (by
      rw [ContinuousLinearEquiv.coe_toEquiv]
      exact fun _ h₁ _ ↦ ⟨_, ((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : E ≃L[ℝ] E) :
        E →L[ℝ] E).norm_iteratedFDeriv_le_norm h₁⟩)
    (by
      rw [ContinuousLinearEquiv.coe_toEquiv_symm]
      exact fun _ h₁ _ ↦ ⟨_, ((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : E ≃L[ℝ] E).symm :
        E →L[ℝ] E).norm_iteratedFDeriv_le_norm h₁⟩)

variable {hp : 1 < p} {hp_top : p ≠ ∞} {s c : ℝ} {hc : c ≠ 0}

/-- On a Schwartz function `φ`, the dilation is the Schwartz function `φ (c • ·)`. -/
@[simp]
theorem dilate_toBesselPotentialSpaceCLM (φ : 𝓢(E, F)) :
    dilate F hp hp_top s hc (SchwartzMap.toBesselPotentialSpaceCLM s p φ) =
      SchwartzMap.toBesselPotentialSpaceCLM s p (φ.dilate hc) := by
  rw [dilate, compCLE_toBesselPotentialSpaceCLM]
  congr 1
  ext x
  simp [Units.smul_def]

/-- The distribution of the dilate `u (c • ·)` is the pullback of the distribution of `u` along
`x ↦ c • x`. -/
@[simp]
theorem toDistr_dilate (u : H^{s, p}(E, F)) :
    (dilate F hp hp_top s hc u).toDistr =
      compCLMOfContinuousLinearEquiv F (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
        u.toDistr := by
  have hl : Continuous fun u : H^{s, p}(E, F) ↦ (dilate F hp hp_top s hc u).toDistr := by
    have h := (toDistrCLM E F s p).continuous.comp (dilate F hp hp_top s hc).continuous
    simpa only [Function.comp_def, toDistrCLM_apply] using h
  have hr : Continuous fun u : H^{s, p}(E, F) ↦
      compCLMOfContinuousLinearEquiv F (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
        u.toDistr := by
    have h := (compCLMOfContinuousLinearEquiv F
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : E ≃L[ℝ] E)).continuous.comp
        (toDistrCLM E F s p).continuous
    simpa only [Function.comp_def, toDistrCLM_apply] using h
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s hp_top).induction_on u
    (isClosed_eq hl hr) fun φ ↦ ?_
  have hφ : φ.dilate hc = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : E ≃L[ℝ] E) φ := by
    ext x
    simp [Units.smul_def]
  rw [dilate_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, hφ]
  exact (compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM volume _ φ).symm

/-- The inverse of the dilation by `c` is the dilation by `c⁻¹`. -/
@[simp]
theorem dilate_symm :
    (dilate (E := E) F hp hp_top s hc).symm = dilate F hp hp_top s (inv_ne_zero hc) := by
  refine ContinuousLinearEquiv.ext <| (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s
    hp_top).equalizer (ContinuousLinearEquiv.continuous _) (ContinuousLinearEquiv.continuous _) ?_
  funext φ
  rw [Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.symm_apply_eq,
    dilate_toBesselPotentialSpaceCLM, dilate_toBesselPotentialSpaceCLM, SchwartzMap.dilate_dilate]
  congr 1
  ext x
  simp [inv_mul_cancel₀ hc]

/-! ### The norm of a dilate in `H^s` -/

/-- **The norm of a dilated Schwartz function on the Fourier side.** For `c ≠ 0` and a Schwartz
function `φ`, `‖φ (c • ·)‖²_{H^s} = |c|⁻ⁿ ∫ (1 + ‖c • ξ‖ ^ 2) ^ s ‖𝓕 φ ξ‖² dξ`, where `n` is the
dimension of `E`. -/
theorem norm_dilate_toBesselPotentialSpaceCLM_sq {hp : 1 < (2 : ℝ≥0∞)}
    {hp_top : (2 : ℝ≥0∞) ≠ ∞} (φ : 𝓢(E, F)) :
    ‖dilate F hp hp_top s hc (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)‖ ^ 2 =
      |c ^ finrank ℝ E|⁻¹ * ∫ ξ, (1 + ‖c • ξ‖ ^ 2) ^ s * ‖𝓕 φ ξ‖ ^ 2 := by
  rw [dilate_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM_sq]
  have hn : |c ^ finrank ℝ E| ≠ 0 := abs_ne_zero.2 (pow_ne_zero _ hc)
  -- The Fourier transform of `φ (c • ·)` at `ξ` is `|c|⁻ⁿ 𝓕 φ (c⁻¹ • ξ)`.
  have h (ξ : E) : (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (φ.dilate hc) ξ‖ ^ 2 =
      |c ^ finrank ℝ E|⁻¹ ^ 2 *
        ((1 + ‖c • (c⁻¹ • ξ)‖ ^ 2) ^ s * ‖𝓕 φ (c⁻¹ • ξ)‖ ^ 2) := by
    rw [SchwartzMap.fourier_dilate_apply φ hc ξ, smul_inv_smul₀ hc, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_abs]
    ring
  simp_rw [h]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul volume (fun ξ ↦ (1 + ‖c • ξ‖ ^ 2) ^ s * ‖𝓕 φ ξ‖ ^ 2) c,
    smul_eq_mul]
  field_simp

/-- **Upper bound for the norm of a dilate.** For `c ≠ 0` and `u ∈ H^s(E, F)`,
`‖u (c • ·)‖²_{H^s} ≤ |c|⁻ⁿ max 1 (|c| ^ (2 s)) ‖u‖²`, where `n` is the dimension of `E`. -/
theorem norm_dilate_sq_le {hp : 1 < (2 : ℝ≥0∞)} {hp_top : (2 : ℝ≥0∞) ≠ ∞} (u : H^{s}(E, F)) :
    ‖dilate F hp hp_top s hc u‖ ^ 2 ≤
      |c ^ finrank ℝ E|⁻¹ * max 1 (|c| ^ (2 * s)) * ‖u‖ ^ 2 := by
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := F) (p := 2) s
    ENNReal.ofNat_ne_top).induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  rw [norm_dilate_toBesselPotentialSpaceCLM_sq, SchwartzMap.norm_toBesselPotentialSpaceCLM_sq,
    mul_assoc]
  gcongr
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ξ ↦ by positivity)
    ((SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm_fourier_sq s φ).const_mul _)
    (.of_forall fun ξ ↦ ?_)
  have hw := TauCeti.one_add_norm_smul_sq_rpow_le_max_mul hc (2 * s) ξ
  rw [mul_div_cancel_left₀ s two_ne_zero] at hw
  simp only [← mul_assoc]
  gcongr

/-- **Lower bound for the norm of a dilate.** For `c ≠ 0` and `u ∈ H^s(E, F)`,
`|c|⁻ⁿ min 1 (|c| ^ (2 s)) ‖u‖² ≤ ‖u (c • ·)‖²_{H^s}`, where `n` is the dimension of `E`. -/
theorem min_mul_norm_sq_le_norm_dilate_sq {hp : 1 < (2 : ℝ≥0∞)} {hp_top : (2 : ℝ≥0∞) ≠ ∞}
    (u : H^{s}(E, F)) :
    |c ^ finrank ℝ E|⁻¹ * min 1 (|c| ^ (2 * s)) * ‖u‖ ^ 2 ≤
      ‖dilate F hp hp_top s hc u‖ ^ 2 := by
  -- Apply the upper bound to the dilation by `c⁻¹`, which inverts the dilation by `c`.
  have h := norm_dilate_sq_le (hp := hp) (hp_top := hp_top) (hc := inv_ne_zero hc)
    (dilate F hp hp_top s hc u)
  rw [← dilate_symm (hc := hc), ContinuousLinearEquiv.symm_apply_apply, inv_pow, abs_inv,
    inv_inv, abs_inv, Real.inv_rpow (abs_nonneg c)] at h
  have hn : |c ^ finrank ℝ E| ≠ 0 := abs_ne_zero.2 (pow_ne_zero _ hc)
  have hy : 0 < |c| ^ (2 * s) := Real.rpow_pos_of_pos (abs_pos.2 hc) _
  -- The two factors are inverse to each other: `min 1 y * max 1 y⁻¹ = 1` for `y > 0`.
  have hmm : min 1 (|c| ^ (2 * s)) * max 1 (|c| ^ (2 * s))⁻¹ = 1 := by
    rcases le_total (|c| ^ (2 * s)) 1 with h1 | h1
    · rw [min_eq_right h1, max_eq_right ((one_le_inv₀ hy).2 h1), mul_inv_cancel₀ hy.ne']
    · rw [min_eq_left h1, max_eq_left (inv_le_one_of_one_le₀ h1), one_mul]
  calc |c ^ finrank ℝ E|⁻¹ * min 1 (|c| ^ (2 * s)) * ‖u‖ ^ 2
      ≤ |c ^ finrank ℝ E|⁻¹ * min 1 (|c| ^ (2 * s)) *
          (|c ^ finrank ℝ E| * max 1 (|c| ^ (2 * s))⁻¹ * ‖dilate F hp hp_top s hc u‖ ^ 2) := by
        gcongr
    _ = min 1 (|c| ^ (2 * s)) * max 1 (|c| ^ (2 * s))⁻¹ * ‖dilate F hp hp_top s hc u‖ ^ 2 := by
        field_simp
    _ = ‖dilate F hp hp_top s hc u‖ ^ 2 := by rw [hmm, one_mul]

end BesselPotentialSpace
