/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Riesz.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.BochnerRiesz
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski.Boost
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv

/-!
# The Laplace transform of the Riesz functions

Let `E` be a real inner product space of dimension `n`, and `R(α)` the future Riesz function on
Minkowski space `ℝ × E` (`TauCeti.Minkowski.rieszFunction`). For `n ≥ 1`, `Re α > n - 1` and a
future timelike covector, written through the Minkowski form `η` as `η(k, ·)` with `k = (σ, ξ)`,
`σ > ‖ξ‖`, the Laplace transform of `R(α)` is

`∫ R(α)(p) e^{η(k, p)} dp = ∫ R(α)(t, x) e^{-σt + ⟪ξ, x⟫} dt dx = (σ² - ‖ξ‖²)^{-α/2}`.

This is the identity behind the normalisation `C(α, n)` of the Riesz functions. Integrating out
space first, the integral of `R(α)` over each time slice `{t} × E` is the Riemann–Liouville
kernel `t^{α-1}/Γ(α)`, so at `k = (σ, 0)` the transform is Euler's integral
`∫₀^∞ t^{α-1} e^{-σt} dt / Γ(α) = σ^{-α}`. As a function of `α` the right-hand side is entire and
equals `1` at `α = 0`; this is how the Laplace transform identifies the value at zero of the
analytically continued family with the Dirac measure at the origin.

## Main results

* `TauCeti.Minkowski.integral_rieszFunction_prodMk`: for `Re α > n - 1` and `t > 0`, the
  integral of `R(α)` over the time slice `{t} × E` is the Riemann–Liouville kernel,
  `∫ R(α)(t, x) dx = t^{α-1}/Γ(α)`.
* `TauCeti.Minkowski.integrable_rieszFunction_prodMk`: for `Re α > n - 1`, `R(α)` is integrable
  on every time slice, for any Haar measure on `E`.
* `TauCeti.Minkowski.integrable_rieszFunction_mul_exp_neg_mul`,
  `TauCeti.Minkowski.integral_rieszFunction_mul_exp_neg_mul`: for `n ≥ 1`, the Laplace transform
  in the rest frame of `(s, 0)`, `s > 0`, converges absolutely and equals `s^{-α}`.
* `TauCeti.Minkowski.integrable_rieszFunction_mul_exp`,
  `TauCeti.Minkowski.integral_rieszFunction_mul_exp`: for `n ≥ 1`, the Laplace transform
  converges absolutely and equals `(σ² - ‖ξ‖²)^{-α/2}`.

## Implementation notes

On the slice at time `t > 0`, `R(α)(t, x) = C(α, n) t^{α-n-1} m_β(x/t)` with `β = (α - n - 1)/2`
and `m_β(y) = (1 - ‖y‖²)^β` the Bochner–Riesz function (`TauCeti.bochnerRiesz`), whose integral
`π^{n/2} Γ(β + 1)/Γ(n/2 + β + 1)` is known. Legendre's duplication formula
`Γ(α/2) Γ((α + 1)/2) = 2^{1-α} √π Γ(α)` turns the product of the constants into `1/Γ(α)`. The
case `ξ = 0` then follows from Fubini's theorem and Euler's integral for `Γ(α)`. For general `ξ`,
the Lorentz boost carrying `(s, 0)`, `s = √(σ² - ‖ξ‖²)`, to `(σ, ξ)` is an orthochronous isometry
(`TauCeti.orthochronousMinkowskiBoost`), so it preserves `R(α)` and Lebesgue measure and turns
`η(k, ·)` into `η((s, 0), ·)`.

## References

* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*,
  ESI Lectures in Mathematics and Physics, EMS, 2007, Section 1.2.
* M. Riesz, *L'intégrale de Riemann–Liouville et le problème de Cauchy*, Acta Math. **81**
  (1949), 1–223.
-/

public section

noncomputable section

open Complex MeasureTheory Module Set
open scoped RealInnerProductSpace

namespace TauCeti.Minkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Time slices -/

/-- On the time slice at `t > 0`, the Riesz function is a rescaled Bochner–Riesz function:
`R(α)(t, x) = C(α, n) t^{α-n-1} m_β(x/t)` with `β = (α - n - 1)/2`. -/
private theorem rieszFunction_prodMk_eq {t : ℝ} (ht : 0 < t) (α : ℂ) (x : E) :
    rieszFunction α (t, x) = rieszConst (finrank ℝ E) α * (t : ℂ) ^ (α - finrank ℝ E - 1) *
      bochnerRiesz ((α - finrank ℝ E - 1) / 2) (t⁻¹ • x) := by
  have hnorm : ‖t⁻¹ • x‖ = ‖x‖ / t := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_eq_div]
  rcases lt_or_ge ‖x‖ t with hx | hx
  · have hx' : ‖t⁻¹ • x‖ < 1 := by rwa [hnorm, div_lt_one ht]
    have hγ : t ^ 2 - ‖x‖ ^ 2 = t ^ 2 * (1 - ‖t⁻¹ • x‖ ^ 2) := by
      rw [hnorm]
      field_simp
    rw [rieszFunction_of_norm_lt (p := (t, x)) hx, bochnerRiesz_of_norm_lt_one _ hx', hγ,
      ofReal_mul, ofReal_mul_cpow (by positivity), ofReal_pow,
      ofReal_pow_cpow ht.le,
      show ((2 : ℕ) : ℂ) * ((α - finrank ℝ E - 1) / 2) = α - finrank ℝ E - 1 by push_cast; ring]
    ring
  · have hx' : 1 ≤ ‖t⁻¹ • x‖ := by rwa [hnorm, one_le_div ht]
    rw [rieszFunction_of_le (p := (t, x)) hx, bochnerRiesz_of_one_le_norm _ hx', mul_zero]

/-- The Riesz function vanishes on the time slices at `t ≤ 0`. -/
private theorem rieszFunction_prodMk_of_nonpos {t : ℝ} (ht : t ≤ 0) (α : ℂ) (x : E) :
    rieszFunction α (t, x) = 0 :=
  rieszFunction_of_le (p := (t, x)) (ht.trans (norm_nonneg x))

/-- The constant of the slice integral: `C(α, n) π^{n/2} Γ((α - n + 1)/2) / Γ((α + 1)/2)` is
`1/Γ(α)`, by Legendre's duplication formula. -/
private theorem rieszConst_mul_integral_bochnerRiesz (n : ℕ) {α : ℂ} (hα : (n : ℝ) - 1 < α.re) :
    rieszConst n α * ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * Gamma ((α - n - 1) / 2 + 1) /
      Gamma ((n : ℂ) / 2 + (α - n - 1) / 2 + 1)) = (Gamma α)⁻¹ := by
  have hΓ : Gamma ((α - n + 1) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos <| by
    simp only [div_ofNat_re, add_re, sub_re, natCast_re, one_re]
    linarith
  have h2 : (2 : ℂ) ^ (1 - α) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hsqrt : ((√Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  -- Legendre's duplication formula, in inverted form so that no `Γ(α/2)` needs to be nonzero.
  have hdup : (Gamma (α / 2))⁻¹ * (Gamma ((α + 1) / 2))⁻¹ =
      (Gamma α)⁻¹ * ((2 : ℂ) ^ (1 - α))⁻¹ * ((√Real.pi : ℝ) : ℂ)⁻¹ := by
    have h := Gamma_mul_Gamma_add_half (α / 2)
    rw [show α / 2 + 1 / 2 = (α + 1) / 2 by ring, show 2 * (α / 2) = α by ring] at h
    rw [← mul_inv, h, mul_inv, mul_inv]
  have hπ : (Real.pi : ℂ) ^ ((1 - n : ℂ) / 2) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) =
      ((√Real.pi : ℝ) : ℂ) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 Real.pi_ne_zero), Real.sqrt_eq_rpow,
      ofReal_cpow Real.pi_pos.le]
    congr 1
    push_cast
    ring
  rw [show (α - n - 1) / 2 + 1 = (α - n + 1) / 2 by ring,
    show (n : ℂ) / 2 + (α - n - 1) / 2 + 1 = (α + 1) / 2 by ring, rieszConst_def]
  calc _ = (2 : ℂ) ^ (1 - α) * ((Real.pi : ℂ) ^ ((1 - n : ℂ) / 2) * (Real.pi : ℂ) ^ ((n : ℂ) / 2))
        * ((Gamma (α / 2))⁻¹ * (Gamma ((α + 1) / 2))⁻¹) *
          ((Gamma ((α - n + 1) / 2))⁻¹ * Gamma ((α - n + 1) / 2)) := by ring
    _ = (Gamma α)⁻¹ := by
        rw [hπ, hdup, inv_mul_cancel₀ hΓ]
        field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `Re α > n - 1`, the Riesz function is integrable on every time slice `{t} × E`, for any
Haar measure `μ` on `E`. -/
theorem integrable_rieszFunction_prodMk {μ : Measure E} [μ.IsAddHaarMeasure] {α : ℂ}
    (hα : (finrank ℝ E : ℝ) - 1 < α.re) (t : ℝ) :
    Integrable (fun x : E ↦ rieszFunction α (t, x)) μ := by
  rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  refine Integrable.smul_measure_nnreal ?_
  rcases le_or_gt t 0 with ht | ht
  · simp_rw [rieszFunction_prodMk_of_nonpos ht]
    exact integrable_zero _ _ _
  simp_rw [rieszFunction_prodMk_eq ht]
  refine ((integrable_bochnerRiesz ?_).comp_smul (inv_ne_zero ht.ne')).const_mul _
  simp only [div_ofNat_re, sub_re, natCast_re, one_re]
  linarith

/-- **The slice integral of the Riesz function** is the Riemann–Liouville kernel: for
`Re α > n - 1` and `t > 0`, `∫ R(α)(t, x) dx = t^{α-1}/Γ(α)`. -/
theorem integral_rieszFunction_prodMk {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re) {t : ℝ}
    (ht : 0 < t) : ∫ x : E, rieszFunction α (t, x) = (t : ℂ) ^ (α - 1) / Gamma α := by
  have hβ : -1 < ((α - finrank ℝ E - 1) / 2).re := by
    simp only [div_ofNat_re, sub_re, natCast_re, one_re]
    linarith
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hpow : (t : ℂ) ^ (α - finrank ℝ E - 1) * ((t ^ finrank ℝ E : ℝ) : ℂ) =
      (t : ℂ) ^ (α - 1) := by
    rw [ofReal_pow, ← cpow_natCast, ← cpow_add _ _ ht0]
    congr 1
    ring
  simp_rw [rieszFunction_prodMk_eq ht]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le,
    integral_bochnerRiesz hβ, real_smul, ← hpow]
  linear_combination ((t : ℂ) ^ (α - finrank ℝ E - 1) * ((t ^ finrank ℝ E : ℝ) : ℂ)) *
    rieszConst_mul_integral_bochnerRiesz _ hα

/-- The integral of `‖R(α)‖` over the time slice at `t > 0` is a constant multiple of
`t^{Re α - 1}`. -/
private theorem integral_norm_rieszFunction_prodMk (α : ℂ) {t : ℝ} (ht : 0 < t) :
    ∫ x : E, ‖rieszFunction α (t, x)‖ = ‖rieszConst (finrank ℝ E) α‖ *
      (∫ y : E, ‖bochnerRiesz ((α - finrank ℝ E - 1) / 2) y‖) * t ^ (α.re - 1) := by
  have hpow : t ^ (α.re - finrank ℝ E - 1) * t ^ finrank ℝ E = t ^ (α.re - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    congr 1
    ring
  simp_rw [rieszFunction_prodMk_eq ht, norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y ↦ ‖bochnerRiesz ((α - finrank ℝ E - 1) / 2) y‖) ht.le, smul_eq_mul, ← hpow]
  simp only [sub_re, natCast_re, one_re]
  ring

/-- **Change of variables by a boost.** The boost carrying `(s, 0)`, `s = √(σ² - ‖ξ‖²)`, to
`(σ, ξ)` is a measure-preserving equivalence of Minkowski space that turns the Laplace integrand
of `R(α)` at `(σ, ξ)` into the Laplace integrand at `(s, 0)`: it is an orthochronous isometry of
the Minkowski form, so it preserves `R(α)`, Lebesgue measure and the form. -/
private theorem exists_measurePreserving_boost {σ : ℝ} {ξ : E} (hσ : ‖ξ‖ < σ) (α : ℂ) :
    ∃ e : (ℝ × E) ≃ᵐ (ℝ × E), MeasurePreserving e ∧ ∀ q : ℝ × E,
      rieszFunction α (e q) * exp (minkowskiForm E (σ, ξ) (e q) : ℂ) =
        rieszFunction α q * exp (-((√(σ ^ 2 - ‖ξ‖ ^ 2) : ℂ) * q.1)) := by
  have hsep : (minkowskiForm E).SeparatingLeft :=
    LinearMap.separatingLeft_iff_ker_eq_bot.2 ker_minkowskiForm
  let g := orthochronousMinkowskiBoost hσ
  have : IsModuleTopology ℝ (ℝ × E) := isModuleTopologyOfFiniteDimensional
  have : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ⟨(g : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv,
    LinearMap.BilinForm.measurePreserving_isometryGroup (minkowskiForm E) g hsep volume,
    fun q ↦ ?_⟩
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
    LinearEquiv.coe_toContinuousLinearEquiv']
  rw [rieszFunction_map_of_mem_orthochronousSubgroup g.property,
    ← minkowskiBoost_apply_sqrt_sub_sq_zero (hσ.trans_le (le_abs_self σ)),
    ← orthochronousMinkowskiBoost_apply hσ, LinearMap.isometryGroup_map_app, minkowskiForm_apply]
  simp

/-! ### The Laplace transform in the rest frame -/

variable [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For `Re α > n - 1 ≥ 0`, the exponent `α` has positive real part. -/
private theorem re_pos_of_finrank_sub_one_lt {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re) :
    0 < α.re := by
  have : (1 : ℝ) ≤ finrank ℝ E := Nat.one_le_cast.2 finrank_pos
  linarith

/-- For `n ≥ 1` and `Re α > n - 1`, in the rest frame of `(s, 0)`, `s > 0`, the Laplace
integrand `R(α)(t, x) e^{-st}` is integrable. -/
theorem integrable_rieszFunction_mul_exp_neg_mul {α : ℂ}
    (hα : (finrank ℝ E : ℝ) - 1 < α.re) {s : ℝ} (hs : 0 < s) :
    Integrable fun p : ℝ × E ↦ rieszFunction α p * exp (-(s * p.1)) := by
  have hαpos := re_pos_of_finrank_sub_one_lt hα
  rw [Measure.volume_eq_prod]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × E ↦ rieszFunction α p * exp (-(s * p.1)))
      (volume.prod volume) := ((measurable_rieszFunction α).mul (by fun_prop)).aestronglyMeasurable
  refine (integrable_prod_iff hmeas).2 ⟨Filter.Eventually.of_forall fun t ↦
      (integrable_rieszFunction_prodMk hα t).mul_const (exp (-(s * t))), ?_⟩
  set K := ‖rieszConst (finrank ℝ E) α‖ *
    ∫ y : E, ‖bochnerRiesz ((α - finrank ℝ E - 1) / 2) y‖
  have heq : (fun t : ℝ ↦ ∫ x : E, ‖rieszFunction α (t, x) * exp (-(s * t))‖) =
      (Ioi 0).indicator fun t ↦ K * (t ^ (α.re - 1) * Real.exp (-s * t ^ (1 : ℝ))) := by
    funext t
    simp_rw [norm_mul, integral_mul_const]
    rcases le_or_gt t 0 with ht | ht
    · rw [indicator_of_notMem (not_lt.2 ht)]
      simp [rieszFunction_prodMk_of_nonpos ht]
    · rw [indicator_of_mem ht, integral_norm_rieszFunction_prodMk α ht, norm_exp, Real.rpow_one]
      simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul, K]
      ring
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hs).const_mul K

/-- **The Laplace transform of `R(α)` in the rest frame**: for `n ≥ 1`, `Re α > n - 1` and
`s > 0`, `∫ R(α)(t, x) e^{-st} dt dx = s^{-α}`. -/
theorem integral_rieszFunction_mul_exp_neg_mul {α : ℂ}
    (hα : (finrank ℝ E : ℝ) - 1 < α.re) {s : ℝ} (hs : 0 < s) :
    ∫ p : ℝ × E, rieszFunction α p * exp (-(s * p.1)) = (s : ℂ) ^ (-α) := by
  have hαpos := re_pos_of_finrank_sub_one_lt hα
  have hint := integrable_rieszFunction_mul_exp_neg_mul hα hs
  rw [Measure.volume_eq_prod] at hint ⊢
  have heq : (fun t : ℝ ↦ ∫ x : E, rieszFunction α (t, x) * exp (-(s * t))) =
      (Ioi 0).indicator fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * exp (-(s * t)) / Gamma α := by
    funext t
    rw [integral_mul_const]
    rcases le_or_gt t 0 with ht | ht
    · rw [indicator_of_notMem (not_lt.2 ht)]
      simp [rieszFunction_prodMk_of_nonpos ht]
    · rw [indicator_of_mem ht, integral_rieszFunction_prodMk hα ht]
      ring
  have hinv : (1 / (s : ℂ)) ^ α = (s : ℂ) ^ (-α) := by
    rw [one_div, inv_cpow _ _ (by simp [arg_ofReal_of_nonneg hs.le, Real.pi_ne_zero.symm]),
      cpow_neg]
  rw [integral_prod _ hint, heq, integral_indicator measurableSet_Ioi, integral_div,
    integral_cpow_mul_exp_neg_mul_Ioi hαpos hs, hinv]
  exact mul_div_cancel_right₀ _ (Gamma_ne_zero_of_re_pos hαpos)

/-! ### The general Laplace transform -/

/-- **Integrability of the Laplace integrand of `R(α)`**: for `n ≥ 1`, `Re α > n - 1` and a
future timelike `k = (σ, ξ)`, `σ > ‖ξ‖`, the function `R(α)(p) e^{η(k, p)}` is integrable on
Minkowski space. -/
theorem integrable_rieszFunction_mul_exp {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re) (ξ : E)
    {σ : ℝ} (hσ : ‖ξ‖ < σ) :
    Integrable fun p : ℝ × E ↦ rieszFunction α p * exp (minkowskiForm E (σ, ξ) p : ℂ) := by
  obtain ⟨e, he, heq⟩ := exists_measurePreserving_boost hσ α
  rw [← he.integrable_comp_emb e.measurableEmbedding]
  simp only [Function.comp_def, heq]
  exact integrable_rieszFunction_mul_exp_neg_mul hα
    (Real.sqrt_pos.2 (sq_sub_sq_norm_pos (p := (σ, ξ)) hσ))

/-- **The Laplace transform of the Riesz functions**: for `n ≥ 1`, `Re α > n - 1` and a future
timelike `k = (σ, ξ)`, `σ > ‖ξ‖`,
`∫ R(α)(p) e^{η(k, p)} dp = ∫ R(α)(t, x) e^{-σt + ⟪ξ, x⟫} dt dx = (σ² - ‖ξ‖²)^{-α/2}`,
with `η` the Minkowski form. -/
theorem integral_rieszFunction_mul_exp {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re) (ξ : E)
    {σ : ℝ} (hσ : ‖ξ‖ < σ) :
    ∫ p : ℝ × E, rieszFunction α p * exp (minkowskiForm E (σ, ξ) p : ℂ) =
      ((σ ^ 2 - ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (-α / 2) := by
  obtain ⟨e, he, heq⟩ := exists_measurePreserving_boost hσ α
  have hpos : 0 < σ ^ 2 - ‖ξ‖ ^ 2 := sq_sub_sq_norm_pos (p := (σ, ξ)) hσ
  have hs : 0 < √(σ ^ 2 - ‖ξ‖ ^ 2) := Real.sqrt_pos.2 hpos
  rw [← he.integral_comp' (fun p ↦ rieszFunction α p * exp (minkowskiForm E (σ, ξ) p : ℂ))]
  simp only [heq]
  rw [integral_rieszFunction_mul_exp_neg_mul hα hs]
  conv_rhs => rw [← Real.sq_sqrt hpos.le]
  rw [ofReal_pow, ofReal_pow_cpow hs.le]
  congr 1
  push_cast
  ring

end TauCeti.Minkowski
