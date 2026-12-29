/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Poisson dilation on the circle

`poissonDilation ρ` convolves Banach-valued functions on the period-one circle with the
Poisson kernel, using normalized Haar measure. At radius one it is the identity; at
radius zero it is averaging. Constants are preserved for every radius in `[0, 1]`.

The operator contracts every extended `Lᵖ` seminorm for `1 ≤ p ≤ ∞`. It is monotone on
integrable real functions, and its norm is dominated pointwise by the same operator applied to the
norm. These facts allow scalar estimates for Poisson dilation to pass to Banach-valued functions,
and include the averaging endpoint of hypercontractivity. On a nonzero Banach space the admissible
seminorm bounds are exactly the scalar ones. The contraction uses
`MeasureTheory.eLpNorm_convolution_le` and the kernel normalization
`integral_poissonKernel_toCircle`.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.6.3, p. 50.
-/

public noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Poisson dilation on the period-one circle with normalized Haar measure.
At radius one this is the identity. For radii in `[0, 1)` it is convolution with
the nonnegative Poisson kernel of integral one. -/
def poissonDilation (ρ : ℝ) (f : UnitAddCircle → E) : UnitAddCircle → E :=
  if ρ = 1 then f else
    (fun t ↦ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t))
      ⋆[lsmul ℝ ℝ, AddCircle.haarAddCircle] f

/-- Away from radius one, Poisson dilation is convolution with the circle Poisson kernel. -/
theorem poissonDilation_eq_convolution {ρ : ℝ} (hρ : ρ ≠ 1) (f : UnitAddCircle → E) :
    poissonDilation ρ f =
      (fun t ↦ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t))
        ⋆[lsmul ℝ ℝ, AddCircle.haarAddCircle] f := by
  simp [poissonDilation, hρ]

/-- Away from radius one, Poisson dilation is the integral against the circle Poisson kernel. -/
theorem poissonDilation_apply {ρ : ℝ} (hρ : ρ ≠ 1) (f : UnitAddCircle → E)
    (x : UnitAddCircle) :
    poissonDilation ρ f x =
      ∫ t, poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) • f (x - t)
        ∂AddCircle.haarAddCircle := by
  rw [poissonDilation_eq_convolution hρ, convolution_lsmul]

/-- At radius one Poisson dilation is the identity, including on arbitrary representatives. -/
@[simp] theorem poissonDilation_one (f : UnitAddCircle → E) : poissonDilation 1 f = f := by
  simp [poissonDilation]

/-- At radius zero Poisson dilation is the constant Haar average. -/
@[simp] theorem poissonDilation_zero (f : UnitAddCircle → E) :
    poissonDilation 0 f = fun _ ↦ ∫ t, f t ∂AddCircle.haarAddCircle := by
  ext x
  simp [poissonDilation_apply (by norm_num : (0 : ℝ) ≠ 1), poissonKernel_def,
    integral_sub_left_eq_self]

/-- Poisson dilation preserves zero. -/
@[simp] theorem poissonDilation_zero_right (ρ : ℝ) :
    poissonDilation ρ (0 : UnitAddCircle → E) = 0 := by
  by_cases hρ : ρ = 1 <;> simp [poissonDilation, hρ]

/-- Poisson dilation commutes with real scalar multiplication. -/
theorem poissonDilation_smul (ρ c : ℝ) (f : UnitAddCircle → E) :
    poissonDilation ρ (c • f) = c • poissonDilation ρ f := by
  by_cases hρ : ρ = 1 <;> simp [poissonDilation, hρ, convolution_smul]

/-- Multiplying scalar data by a fixed vector commutes with Poisson dilation. -/
theorem poissonDilation_smul_const [CompleteSpace E] (ρ : ℝ) (f : UnitAddCircle → ℝ)
    (v : E) :
    poissonDilation ρ (fun t ↦ f t • v) = fun x ↦ poissonDilation ρ f x • v := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  ext x
  simp only [poissonDilation_apply hρ, smul_smul,
    smul_eq_mul, integral_smul_const]

/-- Changing a representative on a Haar null set changes the dilated function only on a
null set. -/
theorem poissonDilation_congr_ae (ρ : ℝ) {f g : UnitAddCircle → E}
    (h : f =ᵐ[AddCircle.haarAddCircle] g) :
    poissonDilation ρ f =ᵐ[AddCircle.haarAddCircle] poissonDilation ρ g := by
  by_cases hρ : ρ = 1
  · simpa [hρ] using h
  rw [poissonDilation_eq_convolution hρ, poissonDilation_eq_convolution hρ,
    convolution_congr (lsmul ℝ ℝ) Filter.EventuallyEq.rfl h]

/-- Poisson dilation preserves constants at every radius in the closed unit interval. -/
@[simp] theorem poissonDilation_const [CompleteSpace E] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (v : E) :
    poissonDilation ρ (fun _ : UnitAddCircle ↦ v) = fun _ ↦ v := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 := (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  ext x
  simp only [poissonDilation_apply hρ, integral_smul_const, integral_poissonKernel_toCircle hr,
    one_smul]

/-- Poisson dilation preserves strict positivity of integrable real data at all radii in
the closed unit interval. -/
theorem poissonDilation_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : UnitAddCircle → ℝ} (hf : Integrable f AddCircle.haarAddCircle) (hpos : ∀ x, 0 < f x)
    (x : UnitAddCircle) : 0 < poissonDilation ρ f x := by
  by_cases hρ : ρ = 1
  · simpa [hρ] using hpos x
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  have hk := continuous_poissonKernel_toCircle (T := (1 : ℝ)) hr
  have hk0 (t : UnitAddCircle) : 0 ≤ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) :=
    poissonKernel_nonneg (by simpa using hr.le)
  have hsupp : Function.support (fun t : UnitAddCircle ↦
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) * f (x - t)) =
      Function.support fun t : UnitAddCircle ↦ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) := by
    ext t
    simp [(hpos (x - t)).ne']
  simp only [poissonDilation_apply hρ, smul_eq_mul]
  rw [integral_pos_iff_support_of_nonneg (fun t ↦ mul_nonneg (hk0 t) (hpos (x - t)).le)
    ((HasCompactSupport.of_compactSpace _).convolutionExists_left (lsmul ℝ ℝ) hk
      hf.locallyIntegrable x).integrable, hsupp,
    ← integral_pos_iff_support_of_nonneg hk0
      (hk.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_poissonKernel_toCircle hr]
  exact one_pos

/-- Poisson dilation is almost everywhere strongly measurable for radii in `[0, 1]`. -/
theorem aestronglyMeasurable_poissonDilation {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : UnitAddCircle → E} (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) :
    AEStronglyMeasurable (poissonDilation ρ f) AddCircle.haarAddCircle := by
  by_cases hρ : ρ = 1
  · simpa [hρ] using hf
  have hr : ‖(ρ : ℂ)‖ < 1 := (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  rw [poissonDilation_eq_convolution hρ]
  exact (continuous_poissonKernel_toCircle hr).aestronglyMeasurable.convolution (lsmul ℝ ℝ) hf

/-- Poisson dilation contracts every `Lᵖ` seminorm for `1 ≤ p ≤ ∞`, without a finite-moment
assumption on the input. -/
theorem eLpNorm_poissonDilation_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : UnitAddCircle → E} (hf : AEStronglyMeasurable f AddCircle.haarAddCircle)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (poissonDilation ρ f) p AddCircle.haarAddCircle ≤
      eLpNorm f p AddCircle.haarAddCircle := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 := (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  let k : UnitAddCircle → ℝ :=
    fun t ↦ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t)
  have hk : Integrable k AddCircle.haarAddCircle :=
    (continuous_poissonKernel_toCircle hr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmass : eLpNorm k 1 AddCircle.haarAddCircle = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hk]
    simp only [k, norm_poissonKernel_toCircle hr.le, integral_poissonKernel_toCircle hr,
      ENNReal.ofReal_one]
  have hsmul : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖ₑ ≤ 1 := opENorm_lsmul_le
  rw [poissonDilation_eq_convolution hρ]
  exact (eLpNorm_convolution_le (lsmul ℝ ℝ) hk.aestronglyMeasurable hf hp).trans
    (by simpa only [hmass, mul_one, one_mul] using
      mul_le_mul' hsmul (le_refl (eLpNorm f p AddCircle.haarAddCircle)))

/-- Poisson dilation preserves `Lᵖ` membership for every `1 ≤ p ≤ ∞`. -/
theorem memLp_poissonDilation {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : UnitAddCircle → E} {p : ℝ≥0∞} (hf : MemLp f p AddCircle.haarAddCircle)
    (hp : 1 ≤ p) : MemLp (poissonDilation ρ f) p AddCircle.haarAddCircle := by
  apply (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
  exact (eLpNorm_poissonDilation_le hρ0 hρ1 hf.aestronglyMeasurable hp).trans_lt
    hf.eLpNorm_lt_top

/-- Below radius one, Poisson dilation sends integrable data to a continuous function. -/
theorem continuous_poissonDilation {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : UnitAddCircle → E} (hf : Integrable f AddCircle.haarAddCircle) :
    Continuous (poissonDilation ρ f) := by
  have hr : ‖(ρ : ℂ)‖ < 1 := (Complex.norm_of_nonneg hρ0).trans_lt hρ1
  rw [poissonDilation_eq_convolution hρ1.ne]
  exact (HasCompactSupport.of_compactSpace _).continuous_convolution_left (lsmul ℝ ℝ)
    (continuous_poissonKernel_toCircle hr) hf.locallyIntegrable

/-- Below radius one, the Poisson kernel convolves with every integrable function. -/
private theorem convolutionExists_poissonKernel {ρ : ℝ} (hr : ‖(ρ : ℂ)‖ < 1)
    {u : UnitAddCircle → E} (hu : Integrable u AddCircle.haarAddCircle) :
    ConvolutionExists (fun t ↦ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t)) u (lsmul ℝ ℝ)
      AddCircle.haarAddCircle :=
  (HasCompactSupport.of_compactSpace _).convolutionExists_left (lsmul ℝ ℝ)
    (continuous_poissonKernel_toCircle hr) hu.locallyIntegrable

/-- Poisson dilation is additive on integrable functions at radii in `[0, 1]`. -/
theorem poissonDilation_add {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f g : UnitAddCircle → E} (hf : Integrable f AddCircle.haarAddCircle)
    (hg : Integrable g AddCircle.haarAddCircle) :
    poissonDilation ρ (f + g) = poissonDilation ρ f + poissonDilation ρ g := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 := (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  simp only [poissonDilation_eq_convolution hρ]
  exact (convolutionExists_poissonKernel hr hf).distrib_add (convolutionExists_poissonKernel hr hg)

/-- The norm of a Poisson average is bounded by the Poisson average of the norm.
No integrability assumption is needed for this pointwise inequality. -/
theorem norm_poissonDilation_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : UnitAddCircle → E) (x : UnitAddCircle) :
    ‖poissonDilation ρ f x‖ ≤ poissonDilation ρ (fun t ↦ ‖f t‖) x := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  rw [poissonDilation_apply hρ, poissonDilation_apply hρ]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with t
  rw [norm_smul, norm_poissonKernel_toCircle ((Complex.norm_of_nonneg hρ0).trans_le hρ1),
    smul_eq_mul]

/-- Poisson dilation is monotone on integrable real functions at radii in `[0, 1]`. -/
theorem poissonDilation_mono {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f g : UnitAddCircle → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (hg : Integrable g AddCircle.haarAddCircle)
    (hfg : f ≤ g) : poissonDilation ρ f ≤ poissonDilation ρ g := by
  by_cases hρ : ρ = 1
  · simpa [hρ] using hfg
  have hr : ‖(ρ : ℂ)‖ < 1 := (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  intro x
  rw [poissonDilation_eq_convolution hρ, poissonDilation_eq_convolution hρ]
  exact convolution_mono_right (convolutionExists_poissonKernel hr hf x)
    (convolutionExists_poissonKernel hr hg x)
    (fun t ↦ poissonKernel_nonneg (by simpa using hr.le)) hfg

/-- At radius zero, Poisson dilation contracts from every `Lᵖ`, `p ≥ 1`, into every
positive moment space, including `L∞`. -/
theorem eLpNorm_poissonDilation_zero_le {f : UnitAddCircle → E}
    (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : q ≠ 0) :
    eLpNorm (poissonDilation 0 f) q AddCircle.haarAddCircle ≤
      eLpNorm f p AddCircle.haarAddCircle := by
  rw [poissonDilation_zero, eLpNorm_const _ hq (NeZero.ne _)]
  simp only [measure_univ, ENNReal.one_rpow, mul_one]
  exact (eNorm_integral_le_lintegral_eNorm f).trans <|
    (eLpNorm_one_eq_lintegral_eNorm hf ▸
      eLpNorm_le_eLpNorm_of_exponent_le hp)

/-- Every scalar seminorm bound for Poisson dilation passes to vector-valued functions
with the same constant. The exponents and the bound may be extended nonnegative reals. -/
theorem eLpNorm_poissonDilation_le_of_scalar {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {p q K : ℝ≥0∞}
    (h : ∀ g : UnitAddCircle → ℝ, AEStronglyMeasurable g AddCircle.haarAddCircle →
      eLpNorm (poissonDilation ρ g) q AddCircle.haarAddCircle ≤
        K * eLpNorm g p AddCircle.haarAddCircle)
    {f : UnitAddCircle → E} (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) :
    eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤
      K * eLpNorm f p AddCircle.haarAddCircle := by
  calc
    _ ≤ eLpNorm (poissonDilation ρ (fun t ↦ ‖f t‖)) q AddCircle.haarAddCircle :=
      eLpNorm_mono_real (aestronglyMeasurable_poissonDilation hρ0 hρ1 hf)
        (norm_poissonDilation_le hρ0 hρ1 f)
    _ ≤ K * eLpNorm (fun t ↦ ‖f t‖) p AddCircle.haarAddCircle := h _ hf.norm
    _ = _ := by rw [eLpNorm_norm _ hf]

/-- On every nonzero real Banach space, the admissible seminorm bounds for Poisson
dilation are exactly the scalar ones. Complex Banach spaces use their real scalar action. -/
theorem eLpNorm_poissonDilation_le_iff_scalar [CompleteSpace E] [Nontrivial E]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (p q K : ℝ≥0∞) :
    (∀ f : UnitAddCircle → E, AEStronglyMeasurable f AddCircle.haarAddCircle →
      eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤
        K * eLpNorm f p AddCircle.haarAddCircle) ↔
    (∀ g : UnitAddCircle → ℝ, AEStronglyMeasurable g AddCircle.haarAddCircle →
      eLpNorm (poissonDilation ρ g) q AddCircle.haarAddCircle ≤
        K * eLpNorm g p AddCircle.haarAddCircle) := by
  constructor
  · intro h g hg
    obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
    have hv' : ‖v‖ₑ = 1 := by rw [← ofReal_norm, hv]; simp
    have hgv := h (fun t ↦ g t • v) (hg.smul_const v)
    simpa only [poissonDilation_smul_const, hg.eLpNorm_smul_const,
      (aestronglyMeasurable_poissonDilation hρ0 hρ1 hg).eLpNorm_smul_const,
      hv', mul_one] using hgv
  · exact fun h _ hf ↦ eLpNorm_poissonDilation_le_of_scalar hρ0 hρ1 h hf

end TauCeti

namespace ContinuousLinearMap

/-- A continuous real linear map commutes with Poisson dilation of integrable
Banach-valued data, including at the identity radius. -/
theorem poissonDilation_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : UnitAddCircle → E} (hf : Integrable f AddCircle.haarAddCircle) :
    TauCeti.poissonDilation ρ (L ∘ f) = L ∘ TauCeti.poissonDilation ρ f := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  have hk := TauCeti.continuous_poissonKernel_toCircle (T := (1 : ℝ)) hr
  rw [TauCeti.poissonDilation_eq_convolution hρ, TauCeti.poissonDilation_eq_convolution hρ]
  exact funext fun x ↦ L.convolution_lsmul_comp_comm
    ((HasCompactSupport.of_compactSpace _).convolutionExists_left _ hk hf.locallyIntegrable x)

end ContinuousLinearMap
