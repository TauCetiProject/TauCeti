/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.One
public import TauCeti.Analysis.Sobolev.BesselPotential.RealInterpolation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Checks for the real interpolation of `H^{0,p}(ℝ)` and `H^{2,p}(ℝ)` at `p = ∞` and `p = 1`

The real interpolation space `(H^{0,p}, H^{2,p})_{θ,q}` is the Besov space `B^{2θ}_{p,q}` with an
equivalent norm (`TauCeti.CompatibleCouple.besselPotentialSpaceKMethodEquiv`), not an isometric
one. These checks compute the `K`-functional and the interpolation norms of two explicit elements
of the couple on `ℝ`, at the endpoint exponents `p = ∞` and `p = 1`, where Hilbert-space methods do
not apply.

In both cases the inverse Bessel potential `J^{-2}` is convolution with the Bessel kernel `G₂`,
which is nonnegative with mass one, so `H^{2,p}(ℝ)` embeds in `H^{0,p}(ℝ) = Lᵖ(ℝ)` without
increasing norms (`BesselPotentialSpace.norm_inclusion_apply_le`). An element `u` with the
same norm `1` in both spaces then has `K(t, u) = min 1 t`
(`TauCeti.CompatibleCouple.kFunctional_besselPotentialSpace_sndToSum`), so its interpolation norm
at `θ = 1 / 2` is `1` for `q = ∞` and `√2` for `q = 2`.

* **`p = ∞`: the constant `1`.** The constant function `1` lies in `H^{s,∞}(ℝ)` with norm `1` for
  every `s` (`BesselPotentialSpace.toLp_one`, `NormOneClass`), so `K(t, 1) = min 1 t`
  (`kFunctional_sndToSum_one`). Its interpolation norm at `θ = 1 / 2` is `1` for `q = ∞`
  (`kMethodENorm_sndToSum_one_half_top`) and `√2` for `q = 2`
  (`kMethodENorm_sndToSum_one_half_two`). The Besov blocks of `1` are `(1, 0, 0, …)` and its
  Besov norm is `1` (`TauCeti.BesovSpace.block_one`), so for `q = ∞` all three norms of `1` agree,
  whereas for `q = 2` the interpolation norm differs from the Besov norm.
* **`p = 1`: the Bessel potential of a Gaussian.** The constant is not integrable on `ℝ`, so
  `p = 1` needs another element. The Gaussian `g(x) = π^{-1/2} e^{-x²}` (`normalizedGaussian`) is
  nonnegative with mass one, and `u = J^{-2} g` is the element of `H^{2,1}(ℝ)` with `J² u = g`.
  Then `‖J² u‖₁ = ‖g‖₁ = 1` (`norm_ofLp_normalizedGaussian`) and `‖u‖₁ = ‖G₂ ⋆ g‖₁ = 1`, since
  convolution with `G₂` preserves the integral (`norm_inclusion_ofLp_normalizedGaussian`). So
  `K(t, u) = min 1 t` (`kFunctional_sndToSum_ofLp_normalizedGaussian`) and the interpolation norm
  at `θ = 1 / 2`, `q = ∞` is `1` (`kMethodENorm_sndToSum_ofLp_normalizedGaussian_half_top`).
-/

public section

noncomputable section

open MeasureTheory Real BesselPotentialSpace TauCeti.CompatibleCouple
open scoped ENNReal BesselPotentialSpace

namespace TauCeti.BesselPotentialCoupleExample

/-! ### The constant `1` at `p = ∞` -/

section Top

/-- The couple `(H^{0,∞}(ℝ), H^{2,∞}(ℝ))`. -/
local notation "C∞" => besselPotentialSpace ℝ ℂ 0 ∞ 2 ∞

/-- The constant `1` has the same norm `1` in `H^{0,∞}(ℝ)` and in `H^{2,∞}(ℝ)`. -/
private theorem norm_inclusion_one :
    ‖inclusion (by norm_num : (0 : ℝ) ≤ 2) (1 : H^{2, ∞}(ℝ))‖ = ‖(1 : H^{2, ∞}(ℝ))‖ := by
  rw [inclusion_one, norm_one, norm_one]

/-- **The `K`-functional of the constant `1`.** In the couple `(H^{0,∞}(ℝ), H^{2,∞}(ℝ))`,
`K(t, 1) = min 1 t` for `t ≥ 0`. -/
theorem kFunctional_sndToSum_one {t : ℝ} (ht : 0 ≤ t) :
    C∞.kFunctional t (C∞.sndToSum 1) = min 1 t := by
  rw [kFunctional_besselPotentialSpace_sndToSum (by norm_num) norm_inclusion_one ht, norm_one,
    mul_one]

/-- At `θ = 1 / 2` and `q = ∞`, the real interpolation norm of the constant `1` is `1`, its norm in
`H^{0,∞}(ℝ)` and in `H^{2,∞}(ℝ)`. -/
theorem kMethodENorm_sndToSum_one_half_top : C∞.kMethodENorm (1 / 2) ∞ (C∞.sndToSum 1) = 1 := by
  rw [kMethodENorm_besselPotentialSpace_sndToSum (by norm_num) norm_inclusion_one,
    kMethodConst_top (by norm_num), ← ofReal_norm, norm_one, ENNReal.ofReal_one, one_mul]

/-- At `θ = 1 / 2` and `q = 2`, the real interpolation norm of the constant `1` is `√2`, although
its norms in `H^{0,∞}(ℝ)` and in `H^{2,∞}(ℝ)` are `1`. -/
theorem kMethodENorm_sndToSum_one_half_two :
    C∞.kMethodENorm (1 / 2) 2 (C∞.sndToSum 1) = ENNReal.ofReal √2 := by
  rw [kMethodENorm_besselPotentialSpace_sndToSum (by norm_num) norm_inclusion_one,
    kMethodConst_eq (by norm_num) (by norm_num) (by norm_num), ← ofReal_norm, norm_one,
    ENNReal.ofReal_one, mul_one, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  congr 1
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) * 2 = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num), inv_inv]
  norm_num

end Top

/-! ### The Bessel potential of a Gaussian at `p = 1` -/

section One

/-- The couple `(H^{0,1}(ℝ), H^{2,1}(ℝ))`. -/
local notation "C¹" => besselPotentialSpace ℝ ℂ 0 1 2 1

/-- The Gaussian `x ↦ π^{-1/2} e^{-x²}` on `ℝ`. -/
private theorem integrable_normalizedGaussian :
    Integrable fun x : ℝ ↦ (((√π)⁻¹ * exp (-x ^ 2) : ℝ) : ℂ) := by
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul (√π)⁻¹).ofReal.congr (.of_forall fun x ↦ ?_)
  simp

/-- The **normalized Gaussian** `g(x) = π^{-1/2} e^{-x²}` on `ℝ`, nonnegative with mass one, as an
element of `L¹(ℝ)`. -/
def normalizedGaussian : Lp ℂ 1 (volume : Measure ℝ) :=
  integrable_normalizedGaussian.toL1 _

private theorem coeFn_normalizedGaussian :
    ⇑normalizedGaussian =ᵐ[volume] fun x : ℝ ↦ (((√π)⁻¹ * exp (-x ^ 2) : ℝ) : ℂ) :=
  integrable_normalizedGaussian.coeFn_toL1

private theorem integral_exp_neg_sq : ∫ x : ℝ, exp (-x ^ 2) = √π := by
  simpa using integral_gaussian 1

/-- The normalized Gaussian has mass one: `∫ g = 1`. -/
theorem integral_normalizedGaussian : ∫ x, normalizedGaussian x = 1 := by
  rw [integral_congr_ae coeFn_normalizedGaussian, integral_complex_ofReal, integral_const_mul,
    integral_exp_neg_sq, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]

/-- The normalized Gaussian has `L¹` norm one: `‖g‖₁ = 1`. -/
theorem norm_normalizedGaussian : ‖normalizedGaussian‖ = 1 := by
  rw [L1.norm_eq_integral_norm,
    integral_congr_ae (coeFn_normalizedGaussian.mono fun x hx ↦ congrArg norm hx)]
  simp_rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (√π)⁻¹ * exp (-_ ^ 2))]
  rw [integral_const_mul, integral_exp_neg_sq, inv_mul_cancel₀ (by positivity)]

/-- `‖J² u‖₁ = 1` for `u = J^{-2} g`: the element of `H^{2,1}(ℝ)` defined by the normalized
Gaussian `g` has norm `‖g‖₁ = 1`. -/
theorem norm_ofLp_normalizedGaussian : ‖(ofLp 2 normalizedGaussian : H^{2, 1}(ℝ))‖ = 1 := by
  rw [← norm_toLp_eq, toLp_ofLp, norm_normalizedGaussian]

/-- `‖u‖₁ = 1` for `u = J^{-2} g`: the inclusion of the element of `H^{2,1}(ℝ)` defined by the
normalized Gaussian `g` in `H^{0,1}(ℝ) = L¹(ℝ)` also has norm `1`, since `J^{-2} g = G₂ ⋆ g`
preserves the integral `1 = ‖g‖₁`. -/
theorem norm_inclusion_ofLp_normalizedGaussian :
    ‖inclusion (by norm_num : (0 : ℝ) ≤ 2) (ofLp 2 normalizedGaussian : H^{2, 1}(ℝ))‖ = 1 := by
  rw [norm_inclusion_ofLp_of_norm_integral_eq _ (by
    rw [integral_normalizedGaussian, norm_normalizedGaussian, norm_one]), norm_normalizedGaussian]

/-- **The `K`-functional of `J^{-2} g`.** In the couple `(H^{0,1}(ℝ), H^{2,1}(ℝ))`, the Bessel
potential `u = J^{-2} g` of the normalized Gaussian has `K(t, u) = min 1 t` for `t ≥ 0`. -/
theorem kFunctional_sndToSum_ofLp_normalizedGaussian {t : ℝ} (ht : 0 ≤ t) :
    C¹.kFunctional t (C¹.sndToSum (ofLp 2 normalizedGaussian)) = min 1 t := by
  rw [kFunctional_besselPotentialSpace_sndToSum (by norm_num)
    (by rw [norm_inclusion_ofLp_normalizedGaussian, norm_ofLp_normalizedGaussian]) ht,
    norm_ofLp_normalizedGaussian, mul_one]

/-- At `θ = 1 / 2` and `q = ∞`, the real interpolation norm of `J^{-2} g` is `1`. -/
theorem kMethodENorm_sndToSum_ofLp_normalizedGaussian_half_top :
    C¹.kMethodENorm (1 / 2) ∞ (C¹.sndToSum (ofLp 2 normalizedGaussian)) = 1 := by
  rw [kMethodENorm_besselPotentialSpace_sndToSum (by norm_num)
    (by rw [norm_inclusion_ofLp_normalizedGaussian, norm_ofLp_normalizedGaussian]),
    kMethodConst_top (by norm_num), ← ofReal_norm, norm_ofLp_normalizedGaussian,
    ENNReal.ofReal_one, one_mul]

end One

end TauCeti.BesselPotentialCoupleExample
