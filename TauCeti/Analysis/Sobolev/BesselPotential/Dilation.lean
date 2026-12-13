/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Distribution.TemperedDistribution.LinearEquiv
public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
public import TauCeti.Analysis.Sobolev.BesselPotential.ChangeOfVariables
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Dilations of the Bessel-potential spaces

Let `E` be a finite-dimensional real inner product space of dimension `n`, and let `c ≠ 0`. The
dilation `u ↦ u (c • ·)` of the variable is an isomorphism of the Bessel-potential space
`H^{s,p}(E, F)` for every real order `s` and `1 < p < ∞` (`BesselPotentialSpace.dilate`), the case
`x ↦ c • x` of the linear pullback `BesselPotentialSpace.compContinuousLinearEquiv`. On Schwartz
functions it is `SchwartzMap.dilate`, and its inverse is the dilation by `c⁻¹`.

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
  (`BesselPotentialSpace.dilate_toBesselPotentialSpaceCLM`), its inverse
  (`BesselPotentialSpace.dilate_symm`) and its composition law (`BesselPotentialSpace.dilate_one`,
  `BesselPotentialSpace.dilate_dilate`); for `s ≥ 0` its `Lᵖ` function is `x ↦ u (c • x)`
  (`BesselPotentialSpace.coeFn_inclusionLp_dilate`), it commutes with the inclusions between
  orders (`BesselPotentialSpace.inclusion_dilate`), and it multiplies derivatives by `c`,
  `∂_v (u (c • ·)) = c (∂_v u) (c • ·)` (`BesselPotentialSpace.lineDerivCLM_dilate`); on the
  algebra `H^s(E)`, `s > n / 2`, it is multiplicative (`BesselPotentialSpace.mulCLM_dilate`).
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
  compContinuousLinearEquiv F hp hp_top s (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))

variable {hp : 1 < p} {hp_top : p ≠ ∞} {s c : ℝ} {hc : c ≠ 0}

/-- On a Schwartz function `φ`, the dilation is the Schwartz function `φ (c • ·)`. -/
@[simp]
theorem dilate_toBesselPotentialSpaceCLM (φ : 𝓢(E, F)) :
    dilate F hp hp_top s hc (SchwartzMap.toBesselPotentialSpaceCLM s p φ) =
      SchwartzMap.toBesselPotentialSpaceCLM s p (φ.dilate hc) := by
  rw [dilate, compContinuousLinearEquiv_toBesselPotentialSpaceCLM]
  congr 1
  ext x
  simp [Units.smul_def]

/-- The distribution of the dilate `u (c • ·)` is the pullback of the distribution of `u` along
`x ↦ c • x`. -/
@[simp]
theorem toDistr_dilate (u : H^{s, p}(E, F)) :
    (dilate F hp hp_top s hc u).toDistr =
      compCLMOfContinuousLinearEquiv F (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
        u.toDistr :=
  toDistr_compContinuousLinearEquiv _ u

/-- The inverse of the dilation by `c` is the dilation by `c⁻¹`. -/
@[simp]
theorem dilate_symm :
    (dilate (E := E) F hp hp_top s hc).symm = dilate F hp hp_top s (inv_ne_zero hc) := by
  rw [dilate, dilate, compContinuousLinearEquiv_symm]
  congr 1
  ext x
  simp [ContinuousLinearEquiv.symm_apply_eq, inv_smul_smul₀ hc]

/-- The dilation by `1` is the identity. -/
@[simp]
theorem dilate_one : dilate (E := E) F hp hp_top s one_ne_zero = .refl ℂ _ := by
  rw [dilate, ← compContinuousLinearEquiv_refl (F := F) (hp := hp) (hp_top := hp_top) (s := s)]
  congr 1
  ext x
  simp only [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, one_smul,
    ContinuousLinearEquiv.coe_refl', id_eq]

/-- Successive dilations multiply their scales: dilating `u (c • ·)` by `d` gives
`u ((c * d) • ·)`. -/
@[simp]
theorem dilate_dilate {d : ℝ} (hd : d ≠ 0) (u : H^{s, p}(E, F)) :
    dilate F hp hp_top s hd (dilate F hp hp_top s hc u) =
      dilate F hp hp_top s (mul_ne_zero hc hd) u := by
  rw [dilate, dilate, dilate, ← ContinuousLinearEquiv.trans_apply,
    ← compContinuousLinearEquiv_trans]
  congr 2
  ext x
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_def, Units.val_mk0, smul_smul]

/-- **The `Lᵖ` function of a dilate.** For `s ≥ 0`, the `Lᵖ` function of `u (c • ·)` is almost
everywhere the `Lᵖ` function of `u` composed with `x ↦ c • x`. -/
theorem coeFn_inclusionLp_dilate (hs : 0 ≤ s) (u : H^{s, p}(E, F)) :
    ⇑(inclusionLp hs (dilate F hp hp_top s hc u)) =ᵐ[volume] fun x ↦ inclusionLp hs u (c • x) :=
  (coeFn_inclusionLp_compContinuousLinearEquiv hs _ u).trans
    (.of_forall fun x ↦ by simp [Units.smul_def])

/-- The dilation commutes with the inclusion `H^{s,p} ⊆ H^{r,p}`, `r ≤ s`. -/
theorem inclusion_dilate {r : ℝ} (h : r ≤ s) (u : H^{s, p}(E, F)) :
    inclusion h (dilate F hp hp_top s hc u) = dilate F hp hp_top r hc (inclusion h u) :=
  ext (by simp [toDistr_inclusion])

/-- **Derivatives of a dilate.** The derivative in the direction `v` of the dilate `u (c • ·)` is
`c` times the dilate of the derivative of `u`: `∂_v (u (c • ·)) = c (∂_v u) (c • ·)`. -/
theorem lineDerivCLM_dilate (v : E) (u : H^{s + 1, p}(E, F)) :
    lineDerivCLM hp hp_top v (dilate F hp hp_top (s + 1) hc u) =
      (c : ℂ) • dilate F hp hp_top s hc (lineDerivCLM hp hp_top v u) := by
  rw [dilate, dilate, lineDerivCLM_compContinuousLinearEquiv]
  refine ext ?_
  simp [Units.smul_def, LineDeriv.lineDerivOp_left_smul]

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
  rw [← dilate_symm (hc := hc), ContinuousLinearEquiv.symm_apply_apply] at h
  simp only [inv_pow, abs_inv, inv_inv, Real.inv_rpow (abs_nonneg c)] at h
  have hn : |c ^ finrank ℝ E| ≠ 0 := abs_ne_zero.2 (pow_ne_zero _ hc)
  have hy : 0 < |c| ^ (2 * s) := Real.rpow_pos_of_pos (abs_pos.2 hc) _
  calc |c ^ finrank ℝ E|⁻¹ * min 1 (|c| ^ (2 * s)) * ‖u‖ ^ 2
      ≤ |c ^ finrank ℝ E|⁻¹ * min 1 (|c| ^ (2 * s)) *
          (|c ^ finrank ℝ E| * max 1 (|c| ^ (2 * s))⁻¹ * ‖dilate F hp hp_top s hc u‖ ^ 2) := by
        gcongr
    _ = min 1 (|c| ^ (2 * s)) * max 1 (|c| ^ (2 * s))⁻¹ * ‖dilate F hp hp_top s hc u‖ ^ 2 := by
        field_simp
    _ = ‖dilate F hp hp_top s hc u‖ ^ 2 := by rw [TauCeti.min_one_mul_max_one_inv hy, one_mul]

/-! ### Products -/

/-- **Dilation is multiplicative.** For `s > n / 2`, where `n` is the dimension of `E`, and
`c ≠ 0`, the dilation `u ↦ u (c • ·)` of the algebra `H^s(E)` preserves the pointwise product:
`(u v) (c • ·) = u (c • ·) v (c • ·)`. -/
theorem mulCLM_dilate {hp : 1 < (2 : ℝ≥0∞)} {hp_top : (2 : ℝ≥0∞) ≠ ∞}
    (hs : finrank ℝ E < 2 * s) (u v : H^{s}(E)) :
    mulCLM hs (dilate ℂ hp hp_top s hc u) (dilate ℂ hp hp_top s hc v) =
      dilate ℂ hp hp_top s hc (mulCLM hs u v) := by
  have h := TauCeti.nonneg_of_finrank_lt_two_mul hs
  refine ext_of_ae_eq_inclusionLp h ?_
  filter_upwards [coeFn_inclusionLp_mulCLM hs h (dilate ℂ hp hp_top s hc u)
      (dilate ℂ hp hp_top s hc v), coeFn_inclusionLp_dilate h u, coeFn_inclusionLp_dilate h v,
    coeFn_inclusionLp_dilate h (mulCLM hs u v),
    (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp
      (coeFn_inclusionLp_mulCLM hs h u v)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄]
  exact h₅.symm

end BesselPotentialSpace
