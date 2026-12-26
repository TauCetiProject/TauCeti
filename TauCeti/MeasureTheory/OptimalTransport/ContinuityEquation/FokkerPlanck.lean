/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.DiffusionTerm
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Topology.Algebra.Support

/-!
# From the Fokker–Planck equation to the continuity equation

The densities `p t` of a diffusion `dX = f dt + G dB` with diffusion matrix `A = G Gᵀ` solve the
Fokker–Planck equation `∂ₜp = -div (p f) + (1/2) ∑ᵢⱼ ∂ᵢ∂ⱼ(Aᵢⱼ p)`. The second-order term is the
divergence of the vector field `(1/2) rowDivergence (p A)`, so the same densities solve the
continuity equation `∂ₜp = -div (p w)` for every velocity field `w` with flux
`p w = p f - (1/2) rowDivergence (p A)`. This is the probability-flow field: where `p > 0`, it is
`w = f - (1/2) rowDivergence A - (1/2) A ∇p / p`. That a deterministic particle which follows this
field has the law of the diffusion at each time needs in addition a flow of the field and
uniqueness for the continuity equation, and is not proved here.

Both equations are understood in the sense of distributions on `(a, b) × E`.

## Main results

* `TauCeti.isContinuityEquation_of_fokkerPlanck`: a curve of densities that solves the
  Fokker–Planck equation solves the continuity equation with every field of the above flux.
* `TauCeti.smul_eq_smul_sub_rowDivergence_smul`: the probability-flow field has this flux, also at
  the zeros of the density.
* `TauCeti.isContinuityEquation_probabilityFlow`: the first result for the probability-flow field.

## References

* Y. Song, J. Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon and B. Poole, *Score-based
  generative modeling through stochastic differential equations*, International Conference on
  Learning Representations 2021, arXiv:2011.13456, Section 4.3 and Appendix D.1, equations
  (35)–(37). The derivation there is formal, for smooth positive densities.
-/

public section

open Filter MeasureTheory Set Function
open scoped ENNReal Gradient Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The probability-flow field -/

/-- **The flux of the probability-flow field.** Let `p` be a density that is nonnegative near `x`,
and `A` a field of diffusion matrices, both differentiable at `x`. If `w = f - (1/2) rowDivergence A
- (1/2) A ∇p / p` holds at `x` when `p x > 0`, then `p w = p f - (1/2) rowDivergence (p A)` at `x`.
If `p x = 0` the value of `w` does not matter, since `∇p` vanishes there. -/
theorem smul_eq_smul_sub_rowDivergence_smul {p : E → ℝ} {A : E → E →L[ℝ] E} {x f w : E}
    (hp0 : ∀ᶠ y in 𝓝 x, 0 ≤ p y) (hp : DifferentiableAt ℝ p x) (hA : DifferentiableAt ℝ A x)
    (hw : 0 < p x →
      w = f - (1 / 2 : ℝ) • rowDivergence A x - (1 / 2 : ℝ) • A x ((p x)⁻¹ • ∇ p x)) :
    p x • w = p x • f - (1 / 2 : ℝ) • rowDivergence (fun y ↦ p y • A y) x := by
  rw [rowDivergence_smul hp hA]
  rcases hp0.self_of_nhds.eq_or_lt with h | h
  · have hmin : IsLocalMin p x := hp0.mono fun y hy ↦ h ▸ hy
    have hgrad : ∇ p x = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
    simp [← h, hgrad]
  · rw [hw h, map_smul]
    have hcancel : p x * (1 / 2 * (p x)⁻¹) = 1 / 2 := by field_simp
    simp only [smul_sub, smul_add, smul_smul]
    rw [hcancel, mul_comm (p x)]
    abel

/-! ### The continuity equation -/

variable [MeasurableSpace E] [BorelSpace E]

/-- At one time, the drift part of the integrands is integrable: `(1, f)` is integrable against the
finite measure with density `p`. -/
private theorem integrable_fderiv_apply_mul {p : E → ℝ} {f : E → E} {φ : ℝ × E → ℝ} (t : ℝ)
    (hp0 : ∀ᵐ x, 0 ≤ p x) (hpm : Measurable p) (hfm : Measurable f)
    (hmass : ∫⁻ x, ENNReal.ofReal (p x) < ∞) (hf : ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (p x) < ∞)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Integrable fun x ↦ fderiv ℝ φ (t, x) (1, f x) * p x := by
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    isFiniteMeasure_withDensity hmass.ne
  have hfi : Integrable f (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_withDensity_eq_lintegral_mul _ hpm.ennreal_ofReal
      hfm.eNorm]
    simpa only [Pi.mul_apply, mul_comm] using hf
  have h := integrable_fderiv_apply (hφ.of_le (by simp)) hφc
    (G := fun x ↦ (t, x)) measurable_prodMk_left.aestronglyMeasurable
    ((integrable_const (1 : ℝ)).prodMk hfi)
  rw [integrable_withDensity_iff_integrable_smul' hpm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
  refine h.congr ?_
  filter_upwards [hp0] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

/-- The case of one time of `isContinuityEquation_of_fokkerPlanck`: at that time the integrands of
the continuity equation and of the Fokker–Planck equation have the same integral over space. -/
private theorem integral_fderiv_withDensity_eq {p : E → ℝ} {f w : E → E} {A : E → E →L[ℝ] E}
    {φ : ℝ × E → ℝ} {t : ℝ} (hp0 : ∀ᵐ x, 0 ≤ p x) (hpm : Measurable p) (hfm : Measurable f)
    (hpA : ContDiff ℝ 1 fun y ↦ p y • A y) (hmass : ∫⁻ x, ENNReal.ofReal (p x) < ∞)
    (hf : ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (p x) < ∞)
    (hw : ∀ᵐ x, p x • w x = p x • f x - (1 / 2 : ℝ) • rowDivergence (fun y ↦ p y • A y) x)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ (t, x) (1, w x) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      ∫ x, (fderiv ℝ φ (t, x) (1, f x) +
        1 / 2 * diffusionTerm (A x) (fun y ↦ φ (t, y)) x) * p x := by
  set ψ : E → ℝ := fun y ↦ φ (t, y)
  have hψ : ContDiff ℝ 2 ψ := (hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hψc : HasCompactSupport ψ := hφc.comp_prodMk_right t
  have h₁ := integrable_fderiv_apply_mul t hp0 hpm hfm hmass hf hφ hφc
  have h₂ : Integrable fun x ↦ fderiv ℝ ψ x (rowDivergence (fun y ↦ p y • A y) x) :=
    integrable_bilinear_of_forall_notMem_tsupport_eq_zero (ContinuousLinearMap.apply ℝ ℝ) hψc
      (continuous_rowDivergence hpA) (hψ.continuous_fderiv two_ne_zero)
      fun x hx ↦ fderiv_of_notMem_tsupport ℝ hx
  have h₃ : Integrable fun x ↦ diffusionTerm (p x • A x) ψ x :=
    integrable_diffusionTerm hpA.continuous.continuousOn hψ hψc
  calc ∫ x, fderiv ℝ φ (t, x) (1, w x) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
      = ∫ x, p x * fderiv ℝ φ (t, x) (1, w x) := by
        rw [integral_withDensity_eq_integral_toReal_smul₀ hpm.ennreal_ofReal.aemeasurable
          (.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae ?_
        filter_upwards [hp0] with x hx
        rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
    _ = ∫ x, (fderiv ℝ φ (t, x) (1, f x) * p x -
          1 / 2 * fderiv ℝ ψ x (rowDivergence (fun y ↦ p y • A y) x)) := by
        refine integral_congr_ae ?_
        filter_upwards [hw] with x hx
        have hsplit : p x • ((1 : ℝ), w x) = p x • ((1 : ℝ), f x) -
            (1 / 2 : ℝ) • ((0 : ℝ), rowDivergence (fun y ↦ p y • A y) x) := by
          ext1 <;> simp [hx]
        have h := congrArg (fderiv ℝ φ (t, x)) hsplit
        rw [map_smul, map_sub, map_smul, map_smul,
          DifferentiableAt.fderiv_apply_zero_mk (hφ.differentiable (by simp) _)] at h
        simpa only [smul_eq_mul, mul_comm (p x)] using h
    _ = ∫ x, (fderiv ℝ φ (t, x) (1, f x) * p x + 1 / 2 * diffusionTerm (p x • A x) ψ x) := by
        rw [integral_sub h₁ (h₂.const_mul _), integral_add h₁ (h₃.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_diffusionTerm_eq_neg_integral_fderiv_rowDivergence (fun _ _ ↦ hpA.contDiffAt) hψ
            hψc]
        ring
    _ = _ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [diffusionTerm_smul]
        ring

variable {p : ℝ → E → ℝ} {f w : ℝ → E → E} {A : ℝ → E → E →L[ℝ] E} {a b : ℝ}

/-- **From the Fokker–Planck equation to the continuity equation.** Let the measurable nonnegative
densities `p t` and the measurable drift `f` solve `∂ₜp = -div (p f) + (1/2) ∑ᵢⱼ ∂ᵢ∂ⱼ(Aᵢⱼ p)` on
`(a, b)` in the sense of distributions, and let `p t • A t` be `C¹` for almost every `t`. Then they
solve the continuity equation with every measurable field `w` such that
`p w = p f - (1/2) rowDivergence (p A)`, provided that `p`, `p f` and `rowDivergence (p A)` are
integrable over `(a, b) × E`. -/
theorem isContinuityEquation_of_fokkerPlanck (hp0 : ∀ᵐ t, t ∈ Ioo a b → ∀ᵐ x, 0 ≤ p t x)
    (hpm : Measurable (uncurry p)) (hfm : Measurable (uncurry f)) (hwm : Measurable (uncurry w))
    (hpA : ∀ᵐ t, t ∈ Ioo a b → ContDiff ℝ 1 fun y ↦ p t y • A t y)
    (hmass : ∫⁻ t in Ioo a b, ∫⁻ x, ENNReal.ofReal (p t x) < ∞)
    (hf : ∫⁻ t in Ioo a b, ∫⁻ x, ‖f t x‖ₑ * ENNReal.ofReal (p t x) < ∞)
    (hdiv : ∫⁻ t in Ioo a b, ∫⁻ x, ‖rowDivergence (fun y ↦ p t y • A t y) x‖ₑ < ∞)
    (hFP : ∀ ζ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ univ →
      ∫ t in Ioo a b, ∫ x, (fderiv ℝ ζ (t, x) (1, f t x) +
        1 / 2 * diffusionTerm (A t x) (fun y ↦ ζ (t, y)) x) * p t x = 0)
    (hw : ∀ᵐ t, t ∈ Ioo a b → ∀ᵐ x,
      p t x • w t x = p t x • f t x - (1 / 2 : ℝ) • rowDivergence (fun y ↦ p t y • A t y) x) :
    IsContinuityEquation (fun t ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p t x)) w a b := by
  have hpm' (t : ℝ) : Measurable (p t) := hpm.comp measurable_prodMk_left
  have hfm' (t : ℝ) : Measurable (f t) := hfm.comp measurable_prodMk_left
  have hwm' (t : ℝ) : Measurable (w t) := hwm.comp measurable_prodMk_left
  have hmassm : Measurable fun t ↦ ∫⁻ x, ENNReal.ofReal (p t x) :=
    hpm.ennreal_ofReal.lintegral_prod_right'
  have hfmassm : Measurable fun t ↦ ∫⁻ x, ‖f t x‖ₑ * ENNReal.ofReal (p t x) :=
    (hfm.eNorm.mul hpm.ennreal_ofReal).lintegral_prod_right'
  refine ⟨measurable_withDensity hpm.ennreal_ofReal, hwm, by simpa using hmass, ?_,
    fun φ hφ hφc hφs ↦ ?_⟩
  · -- The flux of `w` is at most that of `f` plus the row divergence.
    calc ∫⁻ t in Ioo a b, ∫⁻ x, ‖w t x‖ₑ ∂volume.withDensity (fun x ↦ ENNReal.ofReal (p t x))
        ≤ ∫⁻ t in Ioo a b, ((∫⁻ x, ‖f t x‖ₑ * ENNReal.ofReal (p t x)) +
            ∫⁻ x, ‖rowDivergence (fun y ↦ p t y • A t y) x‖ₑ) := by
          refine setLIntegral_mono_ae' measurableSet_Ioo ?_
          filter_upwards [hw, hp0] with t ht hp0t htI
          have hm : Measurable fun x ↦ ‖f t x‖ₑ * ENNReal.ofReal (p t x) :=
            (hfm' t).eNorm.mul (hpm' t).ennreal_ofReal
          rw [lintegral_withDensity_eq_lintegral_mul _ (hpm' t).ennreal_ofReal (hwm' t).eNorm,
            ← lintegral_add_left hm]
          refine lintegral_mono_ae ?_
          filter_upwards [ht htI, hp0t htI] with x hx hp0x
          have hnorm (v : E) : ENNReal.ofReal (p t x) * ‖v‖ₑ = ‖p t x • v‖ₑ := by
            rw [eNorm_smul, Real.eNorm_of_nonneg hp0x]
          rw [Pi.mul_apply, hnorm, hx, mul_comm ‖f t x‖ₑ, hnorm]
          refine eNorm_sub_le.trans ?_
          gcongr
          rw [eNorm_smul]
          refine mul_le_of_le_one_left' ?_
          rw [Real.eNorm_of_nonneg (by norm_num)]
          exact ENNReal.ofReal_le_one.2 (by norm_num)
      _ < ∞ := by
          rw [lintegral_add_left hfmassm]
          exact ENNReal.add_lt_top.2 ⟨hf, hdiv⟩
  · rw [← hFP φ hφ hφc hφs]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hw, hp0, hpA, (ae_restrict_iff' measurableSet_Ioo).1 (ae_lt_top hmassm
      hmass.ne),
      (ae_restrict_iff' measurableSet_Ioo).1 (ae_lt_top hfmassm hf.ne)] with t h₁ h₀ h₂ h₃ h₄ ht
    exact integral_fderiv_withDensity_eq (h₀ ht) (hpm' t) (hfm' t) (h₂ ht) (h₃ ht) (h₄ ht)
      (h₁ ht) hφ hφc

/-- **The continuity equation for the probability-flow field.** Let the measurable nonnegative
densities `p t` and the measurable drift `f` solve the Fokker–Planck equation with diffusion matrix
`A` on `(a, b)` in the sense of distributions, with `p t` and `A t` of class `C¹` for almost every
`t`, and let `p`, `p f` and `rowDivergence (p A)` be integrable over `(a, b) × E`. Then the
densities solve the continuity equation with every measurable field `w` that is equal to `f - (1/2)
rowDivergence A - (1/2) A ∇p / p` where `p > 0`. -/
theorem isContinuityEquation_probabilityFlow (hp0 : ∀ᵐ t, t ∈ Ioo a b → ∀ᵐ x, 0 ≤ p t x)
    (hpm : Measurable (uncurry p)) (hfm : Measurable (uncurry f)) (hwm : Measurable (uncurry w))
    (hp1 : ∀ᵐ t, t ∈ Ioo a b → ContDiff ℝ 1 (p t))
    (hA1 : ∀ᵐ t, t ∈ Ioo a b → ContDiff ℝ 1 (A t))
    (hmass : ∫⁻ t in Ioo a b, ∫⁻ x, ENNReal.ofReal (p t x) < ∞)
    (hf : ∫⁻ t in Ioo a b, ∫⁻ x, ‖f t x‖ₑ * ENNReal.ofReal (p t x) < ∞)
    (hdiv : ∫⁻ t in Ioo a b, ∫⁻ x, ‖rowDivergence (fun y ↦ p t y • A t y) x‖ₑ < ∞)
    (hFP : ∀ ζ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ univ →
      ∫ t in Ioo a b, ∫ x, (fderiv ℝ ζ (t, x) (1, f t x) +
        1 / 2 * diffusionTerm (A t x) (fun y ↦ ζ (t, y)) x) * p t x = 0)
    (hw : ∀ᵐ t, t ∈ Ioo a b → ∀ᵐ x, 0 < p t x →
      w t x = f t x - (1 / 2 : ℝ) • rowDivergence (A t) x -
        (1 / 2 : ℝ) • A t x ((p t x)⁻¹ • ∇ (p t) x)) :
    IsContinuityEquation (fun t ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p t x)) w a b := by
  refine isContinuityEquation_of_fokkerPlanck hp0 hpm hfm hwm ?_ hmass hf hdiv hFP ?_
  · filter_upwards [hp1, hA1] with t hpt hAt ht using (hpt ht).smul (hAt ht)
  · filter_upwards [hp0, hp1, hA1, hw] with t hp0t hpt hAt hwt ht
    -- A continuous density that is nonnegative almost everywhere is nonnegative.
    have hnonneg (y : E) : 0 ≤ p t y := eq_univ_iff_forall.1
      ((isClosed_le continuous_const (hpt ht).continuous).ae_eq_univ_iff_eq.1
        (eventuallyEqSet_univ.2 (hp0t ht))) y
    filter_upwards [hwt ht] with x hx
    exact smul_eq_smul_sub_rowDivergence_smul (.of_forall hnonneg)
      ((hpt ht).differentiable one_ne_zero x) ((hAt ht).differentiable one_ne_zero x) hx

end TauCeti
