/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.LineShift
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Comparison
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Fourier type and the complex method: Peetre's embedding into the real method

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces and `0 < θ < 1`. Suppose that `Xⱼ`
has the Fourier bound `Aⱼ` at the exponents `(pⱼ, qⱼ)` on the line (`TauCeti.FourierBound`); for
`qⱼ = pⱼ'` and `pⱼ ≤ 2` this says that `Xⱼ` has Fourier type `pⱼ` with constant at most `Aⱼ`.
Then every element `u` of the complex interpolation space `[X₀, X₁]_θ` has a Lions–Peetre mean
representation with exponents `q₀, q₁`, and its second mean is controlled by its complex norm:

`secondMean θ q₀ q₁ u ≤ e max(A₀, A₁) ‖u‖_θ`

(`TauCeti.CompatibleCouple.ComplexMethodSpace.secondMean_toSum_le`). The identity of the sum
space is therefore a continuous linear map from `[X₀, X₁]_θ` into the second mean space
`S(θ; q₀, q₁)` (`TauCeti.CompatibleCouple.ComplexMethodSpace.toMeanSpace`). By Lions and Peetre
the second mean with exponents `q₀`, `q₁` is an equivalent norm on the real interpolation space
`(X₀, X₁)_{θ,q}` of the `K`-method, `1 / q = (1 - θ) / q₀ + θ / q₁`
(`TauCeti.CompatibleCouple.MeanSpace.equivKMethodSpace`), so the identity of the sum space is
also a continuous linear map `[X₀, X₁]_θ → (X₀, X₁)_{θ,q}` of norm at most
`4 max(1 / θ, 1 / (1 - θ)) e max(A₀, A₁)`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.toKMethodSpace`). With the conjugate exponents
`qⱼ = pⱼ'` the exponent `q` is the conjugate `p'` of the exponent `p` with
`1 / p = (1 - θ) / p₀ + θ / p₁`, and this is Peetre's embedding `[X₀, X₁]_θ ⊆ (X₀, X₁)_{θ,p'}`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.toSum_mem_kMethod_of_holderConjugate`).

## The argument

Let `F` be a bounded-boundary strip function with `F θ = u` and boundary traces `g₀`, `g₁`, and
put `G z = exp ((z - θ)²) F z`. The Gaussian factor makes `G` decay along vertical lines without
changing `G θ = u`. Mellin inversion on the line `re z = θ` defines

`w(t) = t ^ θ (2π)⁻¹ ∫ t ^ (-(θ + i y)) G (θ + i y) dy`,

and `∫₀^∞ w(t) dt / t = G θ = u` (`TauCeti.mellin_mellinInv_eq`). Since `G` is holomorphic on the
strip, the line of integration can be moved to `re z = 0` and to `re z = 1`
(`TauCeti.mellinInv_eq_mellinInv_of_differentiableOn`). On these lines `G` takes values in `X₀`
and in `X₁`, so `w(t)` lies in `X₀ ∩ X₁`. In the variable `log t`, the functions `t ^ (-θ) w(t)`
and `t ^ (1 - θ) w(t)` are the Fourier transforms of `y ↦ G (j + 2π i y)` for `j = 0, 1`. The
Fourier bounds of `X₀` and `X₁` bound the two weighted norms of `w` by `A₀ e ^ {θ²} ‖g₀‖` and
`A₁ e ^ {(1 - θ)²} ‖g₁‖`
(`TauCeti.CompatibleCouple.IsBoundedStripFunction.exists_isMeanRepresentation_meanENorm_le`).

## References

* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*, Rend. Sem.
  Mat. Univ. Padova 42 (1969), Théorème 3.1.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines MeasureTheory Filter Set Topology
  TauCeti.Complex.HadamardThreeLines
open scoped ENNReal NNReal FourierTransform Real BoundedContinuousFunction ZeroAtInfty

namespace TauCeti

/-! ### Fourier bounds of Gaussian-dominated functions -/

/-- A Fourier bound controls the Fourier transform of a continuous function dominated by a
multiple of the Gaussian `y ↦ exp (-4π² y²) = exp (-(2π y)²)`, whose `Lᵖ` norms are at most one
(`SchwartzMap.eLpNorm_gaussian`, `SchwartzMap.eLpNorm_gaussian_top`). -/
private theorem FourierBound.eLpNorm_fourier_le_of_norm_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ≥0}
    (hA : FourierBound X ℝ p q A) {k : ℝ → X} (hk : Continuous k) {c : ℝ}
    (hkc : ∀ y, ‖k y‖ ≤ c * Real.exp (-(4 * π ^ 2) * y ^ 2)) :
    eLpNorm (𝓕 k) q volume ≤ A * ENNReal.ofReal c := by
  -- The Gaussian is Tau Ceti's Schwartz Gaussian `SchwartzMap.gaussian` at `b = 4π²`.
  have hb : 0 < ((4 * π ^ 2 : ℝ) : ℂ).re := by
    rw [ofReal_re]
    positivity
  set γ : SchwartzMap ℝ ℂ := SchwartzMap.gaussian hb
  have hkγ (y : ℝ) : ‖k y‖ ≤ c * ‖γ y‖ := by
    rw [SchwartzMap.norm_gaussian_apply, ofReal_re, Real.norm_eq_abs, sq_abs]
    exact hkc y
  have hγ1 : eLpNorm γ p volume ≤ 1 := by
    rcases eq_or_ne p ∞ with hp_top | hp_top
    · rw [hp_top, SchwartzMap.eLpNorm_gaussian_top]
    have hpr : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
    rw [SchwartzMap.eLpNorm_gaussian hb (zero_lt_one.trans_le Fact.out).ne' hp_top,
      ENNReal.ofReal_le_one]
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [ofReal_re, div_le_one (by positivity)]
    nlinarith [Real.two_le_pi]
  have hle : eLpNorm k p volume ≤ ENNReal.ofReal c :=
    calc eLpNorm k p volume ≤ ENNReal.ofReal c * eLpNorm γ p volume :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul hk.aestronglyMeasurable (ae_of_all _ hkγ) p
      _ ≤ ENNReal.ofReal c * 1 := by gcongr
      _ = ENNReal.ofReal c := mul_one _
  have hki : Integrable k :=
    (γ.integrable.norm.const_mul c).mono' hk.aestronglyMeasurable (ae_of_all _ hkγ)
  have hkp : MemLp k p volume := (memLp_iff_eLpNorm_of_ne_zero
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne').2 (hle.trans_lt ENNReal.ofReal_lt_top)
  calc eLpNorm (𝓕 k) q volume ≤ A * eLpNorm k p volume := hA.eLpNorm_fourier_le hki hkp
    _ ≤ A * ENNReal.ofReal c := by gcongr

/-! ### Gaussian-damped boundary values and their Mellin inverses -/

section Line

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- On the vertical line `re z = σ`, the modulus of the Gaussian factor is
`exp ((σ - θ)² - y²)` at height `y`. -/
private theorem norm_stripGaussian_line (θ σ y : ℝ) :
    ‖stripGaussian 1 θ (σ + y * I)‖ = Real.exp ((σ - θ) ^ 2) * Real.exp (-y ^ 2) := by
  rw [norm_stripGaussian, ← Real.exp_add]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, one_mul]
  ring_nf

/-- A bounded function on the line `re z = σ`, damped by the Gaussian factor, is integrable on
that line. -/
private theorem verticalIntegrable_stripGaussian_smul (θ σ : ℝ) (h : ℝ →ᵇ X) :
    VerticalIntegrable (fun z => stripGaussian 1 θ z • h z.im) σ := by
  have hγ := (integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp ((σ - θ) ^ 2) * ‖h‖)
  refine hγ.mono' (((differentiable_stripGaussian 1 θ).continuous.comp (by fun_prop)).smul
    (h.continuous.comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, norm_smul, norm_stripGaussian_line, neg_mul, one_mul]
  calc Real.exp ((σ - θ) ^ 2) * Real.exp (-y ^ 2) * ‖h y‖
      ≤ Real.exp ((σ - θ) ^ 2) * Real.exp (-y ^ 2) * ‖h‖ := by
        gcongr; exact h.norm_coe_le_norm y
    _ = _ := by ring

/-- The Mellin inverse along `re z = σ` of the Gaussian-damped boundary values `h`, multiplied by
`t ^ θ`. For the two boundary lines of the strip these are the two components of the mean
representation built in this file. -/
private def lineRep (θ σ : ℝ) (h : ℝ →ᵇ X) (t : ℝ) : X :=
  (t : ℂ) ^ (θ : ℂ) • mellinInv σ (fun z => stripGaussian 1 θ z • h z.im) t

private theorem continuousOn_lineRep (θ σ : ℝ) (h : ℝ →ᵇ X) :
    ContinuousOn (lineRep θ σ h) (Ioi 0) := by
  refine ContinuousOn.smul (fun t (ht : 0 < t) => ?_)
    (continuousOn_mellinInv (verticalIntegrable_stripGaussian_smul θ σ h))
  exact (continuous_ofReal.continuousAt.cpow continuousAt_const
    (ofReal_mem_slitPlane.2 ht)).continuousWithinAt

/-- In the variable `log t`, the weighted norm `t ^ (σ - θ) ‖lineRep θ σ h t‖` is the norm of a
Fourier transform. -/
private theorem rpow_mul_norm_lineRep (θ σ : ℝ) (h : ℝ →ᵇ X) {t : ℝ} (ht : 0 < t) :
    t ^ (σ - θ) * ‖lineRep θ σ h t‖ =
      ‖𝓕 (fun y : ℝ => stripGaussian 1 θ (σ + 2 * π * y * I) • h (2 * π * y)) (Real.log t)‖ := by
  have hfun : (fun y : ℝ => (fun z => stripGaussian 1 θ z • h z.im) ((σ : ℂ) + 2 * π * y * I)) =
      fun y : ℝ => stripGaussian 1 θ (σ + 2 * π * y * I) • h (2 * π * y) := by
    funext y
    simp
  rw [lineRep, mellinInv_eq_fourierInv σ _ ht, hfun, Real.fourierInv_eq_fourier_neg, neg_neg,
    norm_smul, norm_smul, norm_cpow_eq_rpow_re_of_pos ht, norm_cpow_eq_rpow_re_of_pos ht]
  simp only [ofReal_re, neg_re]
  have hexp : σ - θ + θ + -σ = 0 := by ring
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add ht, ← Real.rpow_add ht, hexp, Real.rpow_zero,
    one_mul]

/-- **The weighted norm of `lineRep` is bounded by a Fourier bound.** If `X` has the Fourier bound
`A` at `(p, q)` on the line, then `‖t ↦ t ^ (σ - θ) lineRep θ σ h t‖_{L^q(dt / t)}` is at most
`A exp ((σ - θ)²) ‖h‖`. -/
private theorem eLpNorm_rpow_mul_norm_lineRep_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : ℝ≥0} (hA : FourierBound X ℝ p q A) (θ σ : ℝ) (h : ℝ →ᵇ X) :
    eLpNorm (fun t => t ^ (σ - θ) * ‖lineRep θ σ h t‖) q multHaar ≤
      A * ENNReal.ofReal (Real.exp ((σ - θ) ^ 2) * ‖h‖) := by
  set k : ℝ → X := fun y => stripGaussian 1 θ (σ + 2 * π * y * I) • h (2 * π * y)
  have hk : Continuous k :=
    ((differentiable_stripGaussian 1 θ).continuous.comp (by fun_prop)).smul
      (h.continuous.comp (by fun_prop))
  have hkb (y : ℝ) : ‖k y‖ ≤ Real.exp ((σ - θ) ^ 2) * ‖h‖ * Real.exp (-(4 * π ^ 2) * y ^ 2) := by
    have hline := norm_stripGaussian_line θ σ (2 * π * y)
    have hsq : -(2 * π * y) ^ 2 = -(4 * π ^ 2) * y ^ 2 := by ring
    simp only [ofReal_mul, ofReal_ofNat] at hline
    rw [norm_smul, hline, hsq]
    calc Real.exp ((σ - θ) ^ 2) * Real.exp (-(4 * π ^ 2) * y ^ 2) * ‖h (2 * π * y)‖
        ≤ Real.exp ((σ - θ) ^ 2) * Real.exp (-(4 * π ^ 2) * y ^ 2) * ‖h‖ := by
          gcongr; exact h.norm_coe_le_norm _
      _ = _ := by ring
  have hki : Integrable k :=
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).mono' hk.aestronglyMeasurable
      (ae_of_all _ hkb)
  rw [eLpNorm_congr_ae (g := fun t => ‖𝓕 k (Real.log t)‖)
    (ae_pos_multHaar.mono fun t ht => rpow_mul_norm_lineRep θ σ h ht),
    eLpNorm_comp_log_multHaar (fun x => ‖𝓕 k x‖) q,
    eLpNorm_norm _ hki.continuous_fourier.aestronglyMeasurable]
  exact hA.eLpNorm_fourier_le_of_norm_le hk hkb

end Line

/-! ### The Gaussian-damped strip function -/

namespace CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ} {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}

namespace IsBoundedStripFunction

/-- The damped strip function `exp ((z - θ)²) F z` decays like `exp (-(im z)²)` on the closed
strip. -/
private theorem norm_stripGaussian_smul_le (hF : C.IsBoundedStripFunction F g)
    (hθ : θ ∈ Icc 0 1) {z : ℂ} (hz : z.re ∈ Icc 0 1) :
    ‖stripGaussian 1 θ z • F z‖ ≤ ‖g‖ * Real.exp 1 * Real.exp (-1 * z.im ^ 2) := by
  rw [norm_smul, norm_stripGaussian, mul_assoc, ← Real.exp_add, mul_comm]
  refine mul_le_mul (hF.norm_le hz) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (norm_nonneg _)
  nlinarith [hz.1, hz.2, hθ.1, hθ.2]

private theorem continuousOn_stripGaussian_smul (hF : C.IsBoundedStripFunction F g) :
    ContinuousOn (fun z => stripGaussian 1 θ z • F z) (verticalClosedStrip 0 1) :=
  (differentiable_stripGaussian 1 θ).continuous.continuousOn.smul
    (hF.diffContOnCl.continuousOn_verticalClosedStrip zero_lt_one)

private theorem differentiableOn_stripGaussian_smul (hF : C.IsBoundedStripFunction F g) :
    DifferentiableOn ℂ (fun z => stripGaussian 1 θ z • F z) (verticalStrip 0 1) :=
  (differentiable_stripGaussian 1 θ).differentiableOn.smul hF.diffContOnCl.differentiableOn

/-- Along a vertical line of the closed strip the damped function is continuous. -/
private theorem continuous_stripGaussian_smul_line (hF : C.IsBoundedStripFunction F g) {σ : ℝ}
    (hσ : σ ∈ Icc 0 1) : Continuous fun y : ℝ => stripGaussian 1 θ (σ + y * I) • F (σ + y * I) :=
  hF.continuousOn_stripGaussian_smul.comp_continuous (by fun_prop) fun y => by
    simpa [verticalClosedStrip] using hσ

/-- The damped function is integrable on every vertical line of the closed strip. -/
private theorem verticalIntegrable_stripGaussian_smul (hF : C.IsBoundedStripFunction F g)
    (hθ : θ ∈ Icc 0 1) {σ : ℝ} (hσ : σ ∈ Icc 0 1) :
    VerticalIntegrable (fun z => stripGaussian 1 θ z • F z) σ :=
  ((integrable_exp_neg_mul_sq one_pos).const_mul (‖g‖ * Real.exp 1)).mono'
    (hF.continuous_stripGaussian_smul_line hσ).aestronglyMeasurable
    (ae_of_all _ fun y => by
      simpa [neg_mul] using hF.norm_stripGaussian_smul_le hθ (z := σ + y * I) (by simpa using hσ))

/-- The damped function tends to zero as `|im z| → ∞`, uniformly on the closed strip. -/
private theorem tendsto_stripGaussian_smul (hF : C.IsBoundedStripFunction F g) (hθ : θ ∈ Icc 0 1)
    {c d : ℝ} (hd : 0 ≤ d) (hc : c ≤ 1) :
    Tendsto (fun q : ℝ × ℝ => stripGaussian 1 θ (q.2 + q.1 * I) • F (q.2 + q.1 * I))
      (cocompact ℝ ×ˢ 𝓟 (Icc d c)) (𝓝 0) := by
  have h2 : Tendsto (fun T : ℝ => T ^ 2) (cocompact ℝ) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr
      fun T => by simp
  have hsq : Tendsto (fun T : ℝ => -1 * T ^ 2) (cocompact ℝ) atBot :=
    (tendsto_neg_atTop_atBot.comp h2).congr fun T => by simp
  have hlim : Tendsto (fun q : ℝ × ℝ => ‖g‖ * Real.exp 1 * Real.exp (-1 * q.1 ^ 2))
      (cocompact ℝ ×ˢ 𝓟 (Icc d c)) (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp hsq).comp tendsto_fst).const_mul (‖g‖ * Real.exp 1)
  refine squeeze_zero_norm' (mem_prod_principal.mpr (univ_mem' fun T σ hσ => ?_)) hlim
  simpa using hF.norm_stripGaussian_smul_le hθ (z := σ + T * I)
    (by simpa using ⟨hd.trans hσ.1, hσ.2.trans hc⟩)

/-- **Shifting the line of Mellin inversion inside the strip.** For `0 ≤ d ≤ c ≤ 1` the Mellin
inverses of the damped function along `re z = c` and `re z = d` agree. -/
private theorem mellinInv_stripGaussian_smul_eq (hF : C.IsBoundedStripFunction F g)
    (hθ : θ ∈ Icc 0 1) {c d x : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c) (hc : c ≤ 1) (hx : 0 ≤ x) :
    mellinInv c (fun z => stripGaussian 1 θ z • F z) x =
      mellinInv d (fun z => stripGaussian 1 θ z • F z) x :=
  mellinInv_eq_mellinInv_of_differentiableOn hdc hx
    (hF.continuousOn_stripGaussian_smul.mono fun _ hz => ⟨hd.trans hz.1, hz.2.trans hc⟩)
    (hF.differentiableOn_stripGaussian_smul.mono fun _ hz =>
      ⟨hd.trans_lt hz.1, hz.2.trans_le hc⟩)
    (hF.verticalIntegrable_stripGaussian_smul hθ ⟨hd.trans hdc, hc⟩)
    (hF.verticalIntegrable_stripGaussian_smul hθ ⟨hd, hdc.trans hc⟩)
    (hF.tendsto_stripGaussian_smul hθ hd hc)

/-! ### The mean representation -/

variable [CompleteSpace X₀] [CompleteSpace X₁]

/-- On `re z = 0` the damped function takes the damped values of `g₀` in `X₀`: the image of the
`X₀`-valued component `lineRep θ 0 g₀` in the sum space is `t ^ θ` times the Mellin inverse of the
damped function along `re z = θ`. -/
private theorem fstToSum_lineRep (hF : C.IsBoundedStripFunction F g) (hθ : θ ∈ Icc 0 1)
    {t : ℝ} (ht : 0 < t) :
    C.fstToSum (lineRep θ 0 g.1 t) =
      (t : ℂ) ^ (θ : ℂ) • mellinInv θ (fun z => stripGaussian 1 θ z • F z) t := by
  rw [lineRep, map_smul, C.fstToSum.map_mellinInv
    (TauCeti.verticalIntegrable_stripGaussian_smul θ 0 g.1) ht,
    hF.mellinInv_stripGaussian_smul_eq hθ le_rfl hθ.1 hθ.2 ht.le]
  congr 1
  exact mellinInv_congr_ae (ae_of_all _ fun y => by simp [hF.apply_mul_I])

/-- On `re z = 1` the damped function takes the damped values of `g₁` in `X₁`. -/
private theorem sndToSum_lineRep (hF : C.IsBoundedStripFunction F g) (hθ : θ ∈ Icc 0 1)
    {t : ℝ} (ht : 0 < t) :
    C.sndToSum (lineRep θ 1 g.2 t) =
      (t : ℂ) ^ (θ : ℂ) • mellinInv θ (fun z => stripGaussian 1 θ z • F z) t := by
  rw [lineRep, map_smul, C.sndToSum.map_mellinInv
    (TauCeti.verticalIntegrable_stripGaussian_smul θ 1 g.2) ht,
    ← hF.mellinInv_stripGaussian_smul_eq hθ hθ.1 hθ.2 le_rfl ht.le]
  congr 1
  exact mellinInv_congr_ae (ae_of_all _ fun y => by simp [hF.apply_one_add_mul_I])

/-- The intersection-valued mean representation of `F θ`: for `t > 0` its two components are
`lineRep θ 0 g₀ t ∈ X₀` and `lineRep θ 1 g₁ t ∈ X₁`, which agree in the sum space by
`fstToSum_lineRep` and `sndToSum_lineRep`. -/
private def meanRep (hF : C.IsBoundedStripFunction F g) (hθ : θ ∈ Icc 0 1) (t : ℝ) : C.inter :=
  ⟨((Ioi 0).indicator (lineRep θ 0 g.1) t, (Ioi 0).indicator (lineRep θ 1 g.2) t), by
    rw [C.mem_inter_iff, ← C.fstToSum_eq_sndToSum_iff]
    by_cases ht : t ∈ Ioi 0
    · rw [indicator_of_mem ht, indicator_of_mem ht, hF.fstToSum_lineRep hθ ht,
        hF.sndToSum_lineRep hθ ht]
    · simp [indicator_of_notMem ht]⟩

private theorem interFst_meanRep (hF : C.IsBoundedStripFunction F g) (hθ : θ ∈ Icc 0 1)
    {t : ℝ} (ht : 0 < t) : C.interFst (hF.meanRep hθ t) = lineRep θ 0 g.1 t := by
  rw [interFst_apply]
  exact indicator_of_mem (mem_Ioi.2 ht) _

private theorem interSnd_meanRep (hF : C.IsBoundedStripFunction F g) (hθ : θ ∈ Icc 0 1)
    {t : ℝ} (ht : 0 < t) : C.interSnd (hF.meanRep hθ t) = lineRep θ 1 g.2 t := by
  rw [interSnd_apply]
  exact indicator_of_mem (mem_Ioi.2 ht) _

private theorem aestronglyMeasurable_meanRep (hF : C.IsBoundedStripFunction F g)
    (hθ : θ ∈ Icc 0 1) : AEStronglyMeasurable (hF.meanRep hθ) multHaar := by
  refine Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 ?_
  exact ((continuousOn_lineRep θ 0 g.1).aestronglyMeasurable_multHaar.indicator
    measurableSet_Ioi).prodMk
    ((continuousOn_lineRep θ 1 g.2).aestronglyMeasurable_multHaar.indicator measurableSet_Ioi)

private theorem meanENormFst_meanRep_le {p₀ q₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ q₀)]
    {A₀ : ℝ≥0} (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀) (hF : C.IsBoundedStripFunction F g)
    (hθ : θ ∈ Icc 0 1) :
    C.meanENormFst θ q₀ (hF.meanRep hθ) ≤ A₀ * ENNReal.ofReal (Real.exp (θ ^ 2) * ‖g.1‖) := by
  rw [meanENormFst_def, eLpNorm_congr_ae (g := fun t => t ^ (0 - θ) * ‖lineRep θ 0 g.1 t‖)
    (ae_pos_multHaar.mono fun t ht => by rw [hF.interFst_meanRep hθ ht, zero_sub])]
  simpa using eLpNorm_rpow_mul_norm_lineRep_le hA₀ θ 0 g.1

private theorem meanENormSnd_meanRep_le {p₁ q₁ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ q₁)]
    {A₁ : ℝ≥0} (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) (hF : C.IsBoundedStripFunction F g)
    (hθ : θ ∈ Icc 0 1) :
    C.meanENormSnd θ q₁ (hF.meanRep hθ) ≤
      A₁ * ENNReal.ofReal (Real.exp ((1 - θ) ^ 2) * ‖g.2‖) := by
  rw [meanENormSnd_def, eLpNorm_congr_ae (g := fun t => t ^ (1 - θ) * ‖lineRep θ 1 g.2 t‖)
    (ae_pos_multHaar.mono fun t ht => by rw [hF.interSnd_meanRep hθ ht])]
  exact eLpNorm_rpow_mul_norm_lineRep_le hA₁ θ 1 g.2

variable {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
  {A₀ A₁ : ℝ≥0}

/-- **Peetre's mean representation of a strip function.** Let `0 < θ < 1` and suppose that `X₀`
and `X₁` have the Fourier bounds `A₀` at `(p₀, q₀)` and `A₁` at `(p₁, q₁)` on the line. If `F` is a
bounded-boundary strip function with boundary traces `g = (g₀, g₁)`, then `F θ` has a mean
representation `w` whose weighted norms satisfy
`‖t ^ (-θ) w‖_{L^{q₀}(dt / t; X₀)} ≤ A₀ exp (θ²) ‖g₀‖` and
`‖t ^ (1 - θ) w‖_{L^{q₁}(dt / t; X₁)} ≤ A₁ exp ((1 - θ)²) ‖g₁‖`. -/
theorem exists_isMeanRepresentation_meanENorm_le (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀)
    (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) (hF : C.IsBoundedStripFunction F g) (hθ : θ ∈ Ioo 0 1) :
    ∃ w : ℝ → C.inter, C.IsMeanRepresentation w (F θ) ∧
      C.meanENormFst θ q₀ w ≤ A₀ * ENNReal.ofReal (Real.exp (θ ^ 2) * ‖g.1‖) ∧
      C.meanENormSnd θ q₁ w ≤ A₁ * ENNReal.ofReal (Real.exp ((1 - θ) ^ 2) * ‖g.2‖) := by
  have hθ' : θ ∈ Icc 0 1 := Ioo_subset_Icc_self hθ
  have h₀ := meanENormFst_meanRep_le hA₀ hF hθ'
  have h₁ := meanENormSnd_meanRep_le hA₁ hF hθ'
  have hint : Integrable (fun t => C.fstToSum (C.interFst (hF.meanRep hθ' t))) multHaar :=
    integrable_fstToSum_of_meanENorm_lt_top hθ Fact.out Fact.out
      (hF.aestronglyMeasurable_meanRep hθ')
      (h₀.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))
      (h₁.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))
  -- On `(0, ∞)` the representation is `t ^ θ` times the Mellin inverse along `re z = θ` of the
  -- damped function, so its integral against `dt / t` is a Mellin transform.
  have hae : (fun t => C.fstToSum (C.interFst (hF.meanRep hθ' t))) =ᵐ[multHaar]
      fun t => (t : ℂ) ^ (θ : ℂ) • mellinInv θ (fun z => stripGaussian 1 θ z • F z) t :=
    ae_pos_multHaar.mono fun t ht => by
      dsimp only
      rw [hF.interFst_meanRep hθ' ht, hF.fstToSum_lineRep hθ' ht]
  refine ⟨hF.meanRep hθ', isMeanRepresentation_iff.2
    ⟨hF.aestronglyMeasurable_meanRep hθ', hint, ?_⟩, h₀, h₁⟩
  rw [integral_congr_ae hae, integral_multHaar_cpow_smul, mellin_mellinInv_eq (by simp)
    (hF.verticalIntegrable_stripGaussian_smul hθ' hθ')
    (hF.continuous_stripGaussian_smul_line hθ').continuousAt
    (integrable_multHaar_cpow_smul_iff.1 (hint.congr hae))]
  simp

end IsBoundedStripFunction

/-! ### The complex interpolation space embeds into the second mean space -/

namespace ComplexMethodSpace

variable [CompleteSpace X₀] [CompleteSpace X₁]
  {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
  {A₀ A₁ : ℝ≥0}

/-- **Peetre's embedding, the norm estimate.** Let `0 < θ < 1` and suppose that `X₀` and `X₁`
have the Fourier bounds `A₀` at `(p₀, q₀)` and `A₁` at `(p₁, q₁)` on the line. Then every
`u ∈ [X₀, X₁]_θ` has second mean `secondMean θ q₀ q₁ u ≤ e max(A₀, A₁) ‖u‖_θ`. -/
theorem secondMean_toSum_le (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀)
    (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) (hθ : θ ∈ Ioo 0 1) (u : C.ComplexMethodSpace θ) :
    C.secondMean θ q₀ q₁ (toSum u) ≤ ENNReal.ofReal (Real.exp 1 * max A₀ A₁ * ‖u‖) := by
  set c : ℝ := Real.exp 1 * max A₀ A₁
  -- Each factor `A exp (s²) n` of the weighted bounds is at most `c r` when `‖g‖ < r`.
  have hfactor {A : ℝ≥0} (hA : (A : ℝ) ≤ max A₀ A₁) {s n r : ℝ} (hs : s ^ 2 ≤ 1)
      (hn0 : 0 ≤ n) (hn : n ≤ r) : (A : ℝ≥0∞) * ENNReal.ofReal (Real.exp (s ^ 2) * n) ≤
        ENNReal.ofReal (c * r) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul A.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (A : ℝ) * (Real.exp (s ^ 2) * n) ≤ max A₀ A₁ * (Real.exp 1 * r) := by
          gcongr
      _ = c * r := by ring
  have hθ1 : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
  have hθ2 : (1 - θ) ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
  have key (r : ℝ) (hr : ‖u‖ < r) : C.secondMean θ q₀ q₁ (toSum u) ≤ ENNReal.ofReal (c * r) := by
    obtain ⟨g, rfl, hg⟩ := norm_lt_iff.1 hr
    have hF := (C.isStripFunction_stripFunction g).isBoundedStripFunction
    obtain ⟨w, hw, h₀, h₁⟩ := hF.exists_isMeanRepresentation_meanENorm_le hA₀ hA₁ hθ
    have hg₀ : ‖(g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).1.toBCF‖ ≤ r := by
      rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (norm_fst_le _).trans hg.le
    have hg₁ : ‖(g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).2.toBCF‖ ≤ r := by
      rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (norm_snd_le _).trans hg.le
    rw [toSum_mk, stripEval_apply]
    exact (secondMean_le hw).trans (max_le
      (h₀.trans (hfactor (le_max_left _ _) hθ1 (norm_nonneg _) hg₀))
      (h₁.trans (hfactor (le_max_right _ _) hθ2 (norm_nonneg _) hg₁)))
  -- Let `r` decrease to `‖u‖`.
  have hlim : Tendsto (fun r => ENNReal.ofReal (c * r)) (𝓝[>] ‖u‖)
      (𝓝 (ENNReal.ofReal (c * ‖u‖))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- Elements of `[X₀, X₁]_θ` have finite second mean with the exponents of the Fourier bounds. -/
theorem toSum_mem_secondMeanDomain (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀)
    (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) (hθ : θ ∈ Ioo 0 1) (u : C.ComplexMethodSpace θ) :
    toSum u ∈ C.secondMeanDomain θ q₀ q₁ :=
  C.mem_secondMeanDomain_iff.2
    ((secondMean_toSum_le hA₀ hA₁ hθ u).trans_lt ENNReal.ofReal_lt_top)

/-- If `X₀` and `X₁` have the Fourier bounds `A₀` at `(p₀, q₀)` and `A₁` at `(p₁, q₁)` on the
line, then every element of `[X₀, X₁]_θ` lies in the real interpolation space `(X₀, X₁)_{θ,q}`,
`1 / q = (1 - θ) / q₀ + θ / q₁`. -/
theorem toSum_mem_kMethod {q : ℝ≥0∞} (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀)
    (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (u : C.ComplexMethodSpace θ) : toSum u ∈ C.kMethod θ q :=
  secondMeanDomain_eq_kMethod C hθ Fact.out Fact.out hq ▸ toSum_mem_secondMeanDomain hA₀ hA₁ hθ u

/-- **Peetre's embedding `[X₀, X₁]_θ ⊆ (X₀, X₁)_{θ,p'}`.** If `X₀` and `X₁` have the Fourier
bounds `A₀` at `(p₀, p₀')` and `A₁` at `(p₁, p₁')` on the line, that is, Fourier type `p₀` and
`p₁`, and `1 / p = (1 - θ) / p₀ + θ / p₁`, then `[X₀, X₁]_θ` is contained in the real
interpolation space `(X₀, X₁)_{θ,p'}` of the conjugate exponent `p'`. -/
theorem toSum_mem_kMethod_of_holderConjugate {p q : ℝ≥0∞} [p₀.HolderConjugate q₀]
    [p₁.HolderConjugate q₁] [p.HolderConjugate q] (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀)
    (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (u : C.ComplexMethodSpace θ) : toSum u ∈ C.kMethod θ q := by
  have hq := inv_conjExponent_eq_of_inv_eq (ENNReal.HolderConjugate.one_le p₀ q₀)
    (ENNReal.HolderConjugate.one_le p₁ q₁) (Ioo_subset_Icc_self hθ) hp
  rw [ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q),
    ENNReal.HolderConjugate.conjExponent_eq (p := p₀) (q := q₀),
    ENNReal.HolderConjugate.conjExponent_eq (p := p₁) (q := q₁)] at hq
  exact toSum_mem_kMethod hA₀ hA₁ hθ hq u

variable [hθ : Fact (θ ∈ Ioo 0 1)]

/-- **Peetre's embedding into the second mean space.** If `X₀` and `X₁` have the Fourier bounds
`A₀` at `(p₀, q₀)` and `A₁` at `(p₁, q₁)` on the line, the identity of the sum space is a continuous
linear map `[X₀, X₁]_θ → S(θ; q₀, q₁)` of norm at most `e max(A₀, A₁)`. -/
def toMeanSpace (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀) (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) :
    C.ComplexMethodSpace θ →L[ℂ] C.MeanSpace θ q₀ q₁ :=
  LinearMap.mkContinuous
    { toFun u := MeanSpace.mk (toSum u) (toSum_mem_secondMeanDomain hA₀ hA₁ hθ.out u)
      map_add' u v := by ext; simp
      map_smul' a u := by ext; simp }
    (Real.exp 1 * max A₀ A₁) fun u => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, MeanSpace.norm_mk]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (secondMean_toSum_le hA₀ hA₁ hθ.out u)

variable (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀) (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁)

/-- `toMeanSpace` lies over the identity of the sum space. -/
@[simp]
theorem toSumₗ_toMeanSpace (u : C.ComplexMethodSpace θ) :
    MeanSpace.toSumₗ (toMeanSpace hA₀ hA₁ u) = toSum u := by
  simp [toMeanSpace]

theorem norm_toMeanSpace_le (u : C.ComplexMethodSpace θ) :
    ‖toMeanSpace hA₀ hA₁ u‖ ≤ Real.exp 1 * max A₀ A₁ * ‖u‖ := by
  rw [MeanSpace.norm_def, toSumₗ_toMeanSpace]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (secondMean_toSum_le hA₀ hA₁ hθ.out u)

theorem opNorm_toMeanSpace_le : ‖toMeanSpace (C := C) (θ := θ) hA₀ hA₁‖ ≤ Real.exp 1 * max A₀ A₁ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_toMeanSpace_le hA₀ hA₁)

theorem toMeanSpace_injective : Function.Injective (toMeanSpace (C := C) (θ := θ) hA₀ hA₁) :=
  fun u v huv => toSum_injective (by simpa using congrArg MeanSpace.toSumₗ huv)

/-- `toMeanSpace` is compatible with the inclusions of the intersection. -/
@[simp]
theorem toMeanSpace_ofInter (x : C.inter) :
    toMeanSpace hA₀ hA₁ (ofInter θ x) = MeanSpace.ofInter θ q₀ q₁ x := by
  ext
  simp [toSum_ofInter (Ioo_subset_Icc_self hθ.out)]

section KMethod

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Peetre's embedding into the real interpolation space.** If `X₀` and `X₁` have the Fourier
bounds `A₀` at `(p₀, q₀)` and `A₁` at `(p₁, q₁)` on the line and
`1 / q = (1 - θ) / q₀ + θ / q₁`, the identity of the sum space is a continuous linear map
`[X₀, X₁]_θ → (X₀, X₁)_{θ,q}` of norm at most `4 max(1 / θ, 1 / (1 - θ)) e max(A₀, A₁)`
(`ComplexMethodSpace.norm_toKMethodSpace_le`). It is `toMeanSpace` followed by the identification
`MeanSpace.equivKMethodSpace` of the second mean space with `(X₀, X₁)_{θ,q}`. For conjugate
exponents `qⱼ = pⱼ'` the exponent `q` is the conjugate `p'` of the exponent `p` with
`1 / p = (1 - θ) / p₀ + θ / p₁` (`TauCeti.inv_conjExponent_eq_of_inv_eq`). -/
def toKMethodSpace (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀) (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) :
    C.ComplexMethodSpace θ →L[ℂ] C.KMethodSpace θ q :=
  (MeanSpace.equivKMethodSpace C θ hq : C.MeanSpace θ q₀ q₁ →L[ℂ] C.KMethodSpace θ q).comp
    (toMeanSpace hA₀ hA₁)

variable (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)

/-- `toKMethodSpace` lies over the identity of the sum space. -/
@[simp]
theorem toSumₗ_toKMethodSpace (u : C.ComplexMethodSpace θ) :
    KMethodSpace.toSumₗ (toKMethodSpace hA₀ hA₁ hq u) = toSum u := by
  simp [toKMethodSpace]

/-- The norm of `(X₀, X₁)_{θ,q}` is at most `4 max(1 / θ, 1 / (1 - θ)) e max(A₀, A₁)` times the
complex interpolation norm. -/
theorem norm_toKMethodSpace_le (u : C.ComplexMethodSpace θ) :
    ‖toKMethodSpace hA₀ hA₁ hq u‖ ≤
      4 * max θ⁻¹ (1 - θ)⁻¹ * (Real.exp 1 * max A₀ A₁) * ‖u‖ := by
  have hc : 0 ≤ 4 * max θ⁻¹ (1 - θ)⁻¹ := by
    have := hθ.out.1
    positivity
  rw [mul_assoc]
  exact (MeanSpace.norm_equivKMethodSpace_le hq _).trans
    (mul_le_mul_of_nonneg_left (norm_toMeanSpace_le hA₀ hA₁ u) hc)

/-- `toKMethodSpace` has norm at most `4 max(1 / θ, 1 / (1 - θ)) e max(A₀, A₁)`. -/
theorem opNorm_toKMethodSpace_le : ‖toKMethodSpace (C := C) (θ := θ) hA₀ hA₁ hq‖ ≤
    4 * max θ⁻¹ (1 - θ)⁻¹ * (Real.exp 1 * max A₀ A₁) :=
  ContinuousLinearMap.opNorm_le_bound _ (by have := hθ.out.1; positivity)
    (norm_toKMethodSpace_le hA₀ hA₁ hq)

/-- `toKMethodSpace` is injective, since it lies over the identity of the sum space. -/
theorem toKMethodSpace_injective :
    Function.Injective (toKMethodSpace (C := C) (θ := θ) hA₀ hA₁ hq) :=
  fun u v huv => toSum_injective (by simpa using congrArg KMethodSpace.toSumₗ huv)

/-- `toKMethodSpace` is compatible with the inclusions of the intersection. -/
@[simp]
theorem toKMethodSpace_ofInter (x : C.inter) :
    toKMethodSpace hA₀ hA₁ hq (ofInter θ x) = KMethodSpace.ofInter θ q hθ.out x :=
  KMethodSpace.ext <| by simp [toSum_ofInter (Ioo_subset_Icc_self hθ.out)]

end KMethod

end ComplexMethodSpace

end CompatibleCouple

end TauCeti
