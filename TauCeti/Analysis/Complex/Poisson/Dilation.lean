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
import TauCeti.MeasureTheory.Integral.Bochner.Support

/-!
# Poisson dilation on the circle

`poissonDilation ρ` convolves Banach-valued functions on the period-one circle with the
Poisson kernel, using normalized Haar measure. At radius one it is the identity; at
radius zero it is averaging. Constants are preserved for every radius in `[0, 1]`.
At interior radii the averages of nonnegative integrable data are strictly positive unless the
data vanish almost everywhere.

The operator contracts every extended `Lᵖ` seminorm for `1 ≤ p ≤ ∞`. Its norm is
dominated pointwise by the same operator applied to the norm. These facts allow scalar
estimates for Poisson dilation to pass to Banach-valued functions, and include the
averaging endpoint of hypercontractivity. On a nonzero Banach space the admissible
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

/-- At any interior radius the Poisson average of almost everywhere nonnegative integrable data
is positive at each point exactly when the data do not vanish almost everywhere. -/
theorem poissonDilation_pos_iff {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : UnitAddCircle → ℝ} (hf : Integrable f AddCircle.haarAddCircle)
    (hf₀ : 0 ≤ᵐ[AddCircle.haarAddCircle] f) (x : UnitAddCircle) :
    0 < poissonDilation ρ f x ↔ ¬ f =ᵐ[AddCircle.haarAddCircle] 0 := by
  have hr : ‖(ρ : ℂ)‖ < 1 := (Complex.norm_of_nonneg hρ0).trans_lt hρ1
  have hK (t : UnitAddCircle) : 0 < poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) := by
    have ht : ‖(AddCircle.toCircle t : ℂ)‖ = 1 := Circle.norm_coe _
    have hne := sub_ne_zero.mpr (ne_of_apply_ne norm (ht.trans_ne hr.ne'))
    rw [poissonKernel_def, sub_zero, sub_zero, ht]
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hr (norm_nonneg _) two_ne_zero))
      (pow_pos (norm_pos_iff.mpr hne) 2)
  have hi : Integrable (fun t ↦ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (x - t)) * f t)
      AddCircle.haarAddCircle :=
    ((HasCompactSupport.of_compactSpace _).convolutionExists_left (lsmul ℝ ℝ)
      (continuous_poissonKernel_toCircle hr) hf.locallyIntegrable x).integrable_swap
  simp only [poissonDilation_eq_convolution hρ1.ne, convolution_lsmul_swap, smul_eq_mul]
  refine ⟨fun h h₀ ↦ h.ne' (integral_eq_zero_of_ae ?_), fun h ↦
    integral_mul_pos_of_ae_pos hf₀ h hi (.of_forall fun t _ ↦ hK (x - t))⟩
  filter_upwards [h₀] with t ht
  simp [ht]

/-- Poisson dilation preserves strict positivity of integrable real data at all radii in
the closed unit interval. -/
theorem poissonDilation_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : UnitAddCircle → ℝ} (hf : Integrable f AddCircle.haarAddCircle) (hpos : ∀ x, 0 < f x)
    (x : UnitAddCircle) : 0 < poissonDilation ρ f x := by
  obtain rfl | hρ := hρ1.eq_or_lt
  · simpa using hpos x
  refine (poissonDilation_pos_iff hρ0 hρ hf (.of_forall fun t ↦ (hpos t).le) x).mpr fun h ↦ ?_
  obtain ⟨t, ht⟩ := h.exists
  exact (hpos t).ne' ht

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

/-- Poisson dilation is additive on integrable functions at radii in `[0, 1]`. -/
theorem poissonDilation_add {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f g : UnitAddCircle → E} (hf : Integrable f AddCircle.haarAddCircle)
    (hg : Integrable g AddCircle.haarAddCircle) :
    poissonDilation ρ (f + g) = poissonDilation ρ f + poissonDilation ρ g := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 := (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  let k : UnitAddCircle → ℝ :=
    fun t ↦ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t)
  have hk : Continuous k := continuous_poissonKernel_toCircle hr
  obtain ⟨M, hM⟩ := (isCompact_range hk).isBounded.exists_norm_le
  have hex {u : UnitAddCircle → E} (hu : Integrable u AddCircle.haarAddCircle) :
      ConvolutionExists k u (lsmul ℝ ℝ) AddCircle.haarAddCircle :=
    convolutionExists_of_ae_norm_le_of_integrable (lsmul ℝ ℝ) hk.aestronglyMeasurable
      (.of_forall fun t ↦ hM _ ⟨t, rfl⟩) hu
  simp only [poissonDilation_eq_convolution hρ]
  exact (hex hf).distrib_add (hex hg)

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
