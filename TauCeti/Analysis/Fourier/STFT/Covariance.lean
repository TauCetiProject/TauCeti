/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Star
public import TauCeti.MeasureTheory.Group.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace.Modulation
import TauCeti.Analysis.InnerProductSpace.L2.Star
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.HasLaw

/-!
# Covariance of the short-time Fourier transform

The coefficient `V_g f(z) = ⟪π(z) g, f⟫` of a signal against an arbitrary window transforms
simply under the basic symmetries of time-frequency analysis applied to the signal.

* **Time-frequency shifts.** Covariance `|V_g (π(z) f)(w)| = |V_g f(w - z)|` and translation
  invariance of volume show that `π(z)` preserves integrability of coefficients and their `L¹`
  norms. The coefficients `V_g (π(z) f)` are dominated by translates of `|V_g f|` and converge
  pointwise as `z` moves, by strong continuity of the shifts on `L²`, so dominated convergence
  with translated bounds gives continuity of `z ↦ V_g (π(z) f)` in `L¹` when `V_g f` is
  integrable.
* **Dilation.** The normalized dilation `D_r f(t) = r^(-d/2) f(r⁻¹ t)` carries `π(x, ω)` to
  `π(r x, r⁻¹ ω)`, which gives `V_(D_r g) (D_r f)(x, ω) = V_g f(r⁻¹ x, r ω)`.
* **Parity.** Reflection `P f(t) = f(-t)` conjugates `π(z)` into `π(-z)`, which gives
  `V_g (P f)(z) = V_(P g) f(-z)`.
* **Conjugation.** Complex conjugation carries `π(x, ω)` to `π(x, -ω)`, which gives
  `V_g (conj f)(x, ω) = conj (V_(conj g) f(x, -ω))`.
* **The Fourier transform.** The `L²` Fourier transform carries `π(x, ω)` to `π(ω, -x)` up to the
  phase `e(x·ω)`, and Plancherel gives `V_ĝ f̂(x, ω) = e(-x·ω) V_g f(-ω, x)`.

In the last four cases the modulus of the new coefficient is the modulus of a coefficient
composed with a volume-preserving map of phase space, so integrability and the `L¹` norm carry
over between the two coefficients.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.integrable_stft_shift_iff` and
  `TauCeti.TimeFrequencyAnalysis.integral_norm_stft_shift`: shifting the signal preserves
  integrability and the `L¹` norm of a coefficient.
* `TauCeti.TimeFrequencyAnalysis.tendsto_integral_norm_stft_shift_sub`: the coefficients of the
  shifted signals depend continuously on the shift in `L¹`.
* `TauCeti.TimeFrequencyAnalysis.dilateLp_shift` and
  `TauCeti.TimeFrequencyAnalysis.stft_dilateLp`: dilation of the time-frequency shifts, and the
  coefficient of a dilated signal against the dilated window.
* `TauCeti.TimeFrequencyAnalysis.negLpₗᵢ_shift`, `TauCeti.TimeFrequencyAnalysis.star_shift` and
  `TauCeti.TimeFrequencyAnalysis.fourier_shift`: how reflection, conjugation and the Fourier
  transform intertwine the time-frequency shifts.
* `TauCeti.TimeFrequencyAnalysis.stft_negLpₗᵢ`, `TauCeti.TimeFrequencyAnalysis.stft_star` and
  `TauCeti.TimeFrequencyAnalysis.stft_fourier`: the coefficients of the reflected, the conjugated
  and the Fourier transformed signal.
* `TauCeti.TimeFrequencyAnalysis.integrable_stft_negLpₗᵢ_iff`,
  `TauCeti.TimeFrequencyAnalysis.integrable_stft_star_iff` and
  `TauCeti.TimeFrequencyAnalysis.integrable_stft_fourier_iff`, with the `L¹` norm identities
  `TauCeti.TimeFrequencyAnalysis.integral_norm_stft_negLpₗᵢ`,
  `TauCeti.TimeFrequencyAnalysis.integral_norm_stft_star` and
  `TauCeti.TimeFrequencyAnalysis.integral_norm_stft_fourier`.

## References

* Karlheinz Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser (2001), Chapter 3.
* Mads S. Jakobsen, *On a (no longer) new Segal algebra*, J. Fourier Anal. Appl. 24 (2018), §4.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace ComplexConjugate FourierTransform

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

/-! ### Time-frequency shifts of the signal -/

/-- Shifting the signal preserves integrability of its coefficient against any window. -/
@[simp]
theorem integrable_stft_shift_iff {g f : H} (z : E × E) :
    Integrable (stft g (shift z f)) ↔ Integrable (stft g f) := by
  rw [← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable,
    ← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable]
  simp only [norm_stft_shift]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_sub_right z⟩
  simpa using h.comp_sub_right (-z)

/-- Shifting the signal preserves the `L¹` norm of its coefficient against any window. -/
theorem integral_norm_stft_shift (g f : H) (z : E × E) :
    ∫ w, ‖stft g (shift z f) w‖ = ∫ w, ‖stft g f w‖ := by
  simp only [norm_stft_shift]
  exact integral_sub_right_eq_self (fun w ↦ ‖stft g f w‖) z

/-- **Strong continuity of shifts for integrable coefficients.** If `V_g f` is integrable, then
`V_g (π(z) f)` tends to `V_g (π(z₀) f)` in `L¹` as `z` tends to `z₀`. -/
theorem tendsto_integral_norm_stft_shift_sub {g f : H} (hgf : Integrable (stft g f))
    (z₀ : E × E) :
    Tendsto (fun z ↦ ∫ w, ‖stft g (shift z f) w - stft g (shift z₀ f) w‖) (𝓝 z₀) (𝓝 0) := by
  -- The coefficients are dominated by the translates `|V_g f(· - z)|`, and converge pointwise
  -- by strong continuity of the shifts on `L²`.
  have h := hgf.norm.tendsto_setIntegral_norm_sub_of_norm_le_comp_sub (s := Set.univ)
    (f := fun z w ↦ stft g (shift z f) w) (g := stft g (shift z₀ f)) tendsto_id
    (.of_forall fun _ ↦ (continuous_stft g f).norm.continuousAt)
    (.of_forall fun _ ↦ (continuous_stft _ _).aestronglyMeasurable)
    (continuous_stft _ _).aestronglyMeasurable
    (.of_forall fun z ↦ .of_forall fun w ↦ (norm_stft_shift g f z w).le)
    (.of_forall fun w ↦ (norm_stft_shift g f z₀ w).le)
    (.of_forall fun w ↦
      by simpa only [stft_apply] using
        ((continuous_const (y := shift w g)).inner (𝕜 := ℂ) (continuous_shift f)).tendsto z₀)
  simpa only [Measure.restrict_univ] using h

/-! ### Dilation -/

/-- The normalized dilation `D_r f(t) = r^(-d/2) f(r⁻¹ t)` conjugates the time-frequency shift at
`(x, ω)` into the shift at `(r x, r⁻¹ ω)`. -/
theorem dilateLp_shift {r : ℝ} (hr : 0 < r) (z : E × E) (g : H) :
    Measure.dilateLp volume ℂ 2 r hr (shift z g) =
      shift (r • z.1, r⁻¹ • z.2) (Measure.dilateLp volume ℂ 2 r hr g) := by
  refine Lp.ext ?_
  filter_upwards [Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℂ) hr (coeFn_shift z g),
    coeFn_shift (r • z.1, r⁻¹ • z.2) (Measure.dilateLp volume ℂ 2 r hr g),
    (measurePreserving_sub_right volume (r • z.1)).quasiMeasurePreserving.ae_eq_comp
      (Measure.coeFn_dilateLp (𝕜 := ℂ) hr g)] with t h₁ h₂ h₃
  simp only [Function.comp_apply] at h₃
  rw [h₁, h₂, h₃, mul_smul_comm, smul_sub, inv_smul_smul₀ hr.ne', real_inner_smul_left,
    real_inner_smul_right]

/-- **Coefficient of a dilated signal against the dilated window.** For the normalized dilation
`D_r f(t) = r^(-d/2) f(r⁻¹ t)`, `V_(D_r g) (D_r f)(x, ω) = V_g f(r⁻¹ x, r ω)`. -/
theorem stft_dilateLp {r : ℝ} (hr : 0 < r) (g f : H) (z : E × E) :
    stft (Measure.dilateLp volume ℂ 2 r hr g) (Measure.dilateLp volume ℂ 2 r hr f) z =
      stft g f (r⁻¹ • z.1, r • z.2) := by
  rw [stft_apply, stft_apply,
    ← (Measure.dilateLp volume ℂ 2 r hr).inner_map_map (shift (r⁻¹ • z.1, r • z.2) g),
    dilateLp_shift, smul_inv_smul₀ hr.ne', inv_smul_smul₀ hr.ne']

/-! ### Parity -/

/-- Reflection conjugates the time-frequency shift at `z` into the shift at `-z`. -/
theorem negLpₗᵢ_shift (z : E × E) (g : H) :
    negLpₗᵢ ℂ (shift z g) = shift (-z) (negLpₗᵢ ℂ g) := by
  have hneg : QuasiMeasurePreserving (Neg.neg : E → E) volume volume :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hadd : QuasiMeasurePreserving (· + z.1 : E → E) volume volume :=
    (measurePreserving_add_right volume z.1).quasiMeasurePreserving
  refine Lp.ext ?_
  filter_upwards [coeFn_negLpₗᵢ (𝕜 := ℂ) (shift z g), coeFn_shift (-z) (negLpₗᵢ ℂ g),
    hneg.ae_eq_comp (coeFn_shift z g), hadd.ae_eq_comp (coeFn_negLpₗᵢ (𝕜 := ℂ) g)]
    with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply, Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add] at h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  -- The phases agree, `⟪-t, ω⟫ = ⟪t, -ω⟫`, and so do the arguments, `-t - x = -(t + x)`.
  simp only [inner_neg_left, inner_neg_right, neg_add']

/-- **Coefficient of a reflected signal.** `V_g (P f)(z) = V_(P g) f(-z)`, where `P` is the
reflection `P f(t) = f(-t)`. -/
theorem stft_negLpₗᵢ (g f : H) (z : E × E) :
    stft g (negLpₗᵢ ℂ f) z = stft (negLpₗᵢ ℂ g) f (-z) := by
  rw [stft_apply, stft_apply, ← (negLpₗᵢ ℂ).inner_map_map, negLpₗᵢ_negLpₗᵢ, negLpₗᵢ_shift]

/-! ### Conjugation -/

/-- Complex conjugation carries the time-frequency shift at `(x, ω)` to the shift at `(x, -ω)`. -/
theorem star_shift (z : E × E) (g : H) : star (shift z g) = shift (z.1, -z.2) (star g) := by
  have hsub : QuasiMeasurePreserving (· - z.1 : E → E) volume volume :=
    (measurePreserving_sub_right volume z.1).quasiMeasurePreserving
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (shift z g), coeFn_shift z g, coeFn_shift (z.1, -z.2) (star g),
    hsub.ae_eq_comp (Lp.coeFn_star g)] with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₄
  rw [h₁, Pi.star_apply, h₂, h₃, h₄]
  -- The conjugate of the phase `e(⟪t, ω⟫)` is `e(⟪t, -ω⟫)`.
  simp [AddChar.map_neg_eq_inv]

/-- **Coefficient of a conjugated signal.** `V_g (conj f)(x, ω) = conj (V_(conj g) f(x, -ω))`. -/
theorem stft_star (g f : H) (z : E × E) :
    stft g (star f) z = conj (stft (star g) f (z.1, -z.2)) := by
  rw [stft_apply, stft_apply, ← star_shift, ← inner_conj_symm, Lp.inner_star_comm]

/-! ### The Fourier transform -/

/-- The `L²` Fourier transform carries the shift at `(x, ω)` to the shift at `(ω, -x)`, with the
phase `e(x·ω)`. -/
theorem fourier_shift (z : E × E) (g : H) :
    𝓕 (shift z g) = (Real.fourierChar ⟪z.1, z.2⟫_ℝ : ℂ) • shift (z.2, -z.1) (𝓕 g) := by
  -- Modulation by `ω` becomes translation by `ω`, and translation by `x` becomes modulation
  -- by `-x`.
  have hmod : 𝓕 (shift z g) =
      (volume : Measure E).translateLp 2 (-z.2) (𝓕 ((volume : Measure E).translateLp 2 (-z.1) g)) :=
    Lp.fourier_eq_translateLp_of_ae_eq_fourierChar_smul (by
      filter_upwards [coeFn_shift z g, Measure.coeFn_translateLp (mu := volume) (-z.1) g]
        with t h₁ h₂
      rw [h₁, h₂, Function.comp_apply, smul_eq_mul, real_inner_comm, sub_eq_add_neg])
  have hadd : QuasiMeasurePreserving (· + -z.2 : E → E) volume volume :=
    (measurePreserving_add_right volume (-z.2)).quasiMeasurePreserving
  rw [hmod]
  refine Lp.ext ?_
  filter_upwards [Measure.coeFn_translateLp (mu := volume) (-z.2)
      (𝓕 ((volume : Measure E).translateLp 2 (-z.1) g)),
    hadd.ae_eq_comp (Lp.coeFn_fourier_translateLp (-z.1) g),
    Lp.coeFn_smul (Real.fourierChar ⟪z.1, z.2⟫_ℝ : ℂ) (shift (z.2, -z.1) (𝓕 g)),
    coeFn_shift (z.2, -z.1) (𝓕 g)] with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄]
  -- The two phases combine: `⟪-x, t - ω⟫ = ⟪x, ω⟫ + ⟪t, -x⟫`.
  have hphase : ⟪-z.1, t + -z.2⟫_ℝ = ⟪z.1, z.2⟫_ℝ + ⟪t, -z.1⟫_ℝ := by
    simp only [inner_neg_left, inner_neg_right, inner_add_right, real_inner_comm t]
    ring
  rw [hphase, AddChar.map_add_eq_mul, Circle.coe_mul, ← sub_eq_add_neg, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- **Coefficient of Fourier transforms.** `V_ĝ f̂(x, ω) = e(-x·ω) V_g f(-ω, x)`. -/
theorem stft_fourier (g f : H) (z : E × E) :
    stft (𝓕 g) (𝓕 f) z = (Real.fourierChar (-⟪z.1, z.2⟫_ℝ) : ℂ) * stft g f (-z.2, z.1) := by
  have hs := fourier_shift (-z.2, z.1) g
  simp only [neg_neg, Prod.mk.eta] at hs
  -- Plancherel moves the Fourier transform onto both entries of the inner product.
  have h : stft g f (-z.2, z.1) =
      conj ((Real.fourierChar ⟪-z.2, z.1⟫_ℝ : ℂ)) * stft (𝓕 g) (𝓕 f) z := by
    rw [stft_apply, ← Lp.inner_fourier_eq, hs, inner_smul_left, ← stft_apply]
  -- The phases cancel: `conj e(⟪-ω, x⟫) = e(⟪x, ω⟫)` and `e(-a) e(a) = 1`.
  have hphase :
      (Real.fourierChar (-⟪z.1, z.2⟫_ℝ) : ℂ) * conj ((Real.fourierChar ⟪-z.2, z.1⟫_ℝ : ℂ)) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul]
    simp [inner_neg_left, real_inner_comm]
  rw [h, ← mul_assoc, hphase, one_mul]

/-- **Modulus of the coefficient of Fourier transforms.** `|V_ĝ f̂(x, ω)| = |V_g f(-ω, x)|`. -/
theorem norm_stft_fourier (g f : H) (z : E × E) :
    ‖stft (𝓕 g) (𝓕 f) z‖ = ‖stft g f (-z.2, z.1)‖ := by
  rw [stft_fourier, norm_mul, Circle.norm_coe, one_mul]

/-! ### Integrability and `L¹` norms -/

/-- If `|V_g' f'|` is `|V_g f|` composed with a volume-preserving map of phase space, then `V_g' f'`
is integrable if and only if `V_g f` is. -/
private theorem integrable_stft_iff_of_norm_eq {e : E × E → E × E}
    (he : MeasurePreserving e volume volume) {g' f' g f : H}
    (h : ∀ z, ‖stft g' f' z‖ = ‖stft g f (e z)‖) :
    Integrable (stft g' f') ↔ Integrable (stft g f) := by
  rw [← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable,
    ← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable]
  exact (integrable_congr (.of_forall h)).trans
    (he.integrable_comp (continuous_stft g f).norm.aestronglyMeasurable)

/-- If `|V_g' f'|` is `|V_g f|` composed with a volume-preserving map of phase space, then the two
coefficients have the same `L¹` norm. -/
private theorem integral_norm_stft_eq_of_norm_eq {e : E × E → E × E}
    (he : MeasurePreserving e volume volume) {g' f' g f : H}
    (h : ∀ z, ‖stft g' f' z‖ = ‖stft g f (e z)‖) :
    ∫ z, ‖stft g' f' z‖ = ∫ z, ‖stft g f z‖ :=
  (integral_congr_ae (.of_forall h)).trans
    (he.hasLaw.integral_comp (continuous_stft g f).norm.aestronglyMeasurable)

/-- Reflecting the signal and reflecting the window have the same effect on integrability of the
coefficient. -/
theorem integrable_stft_negLpₗᵢ_iff {g f : H} :
    Integrable (stft g (negLpₗᵢ ℂ f)) ↔ Integrable (stft (negLpₗᵢ ℂ g) f) := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  exact integrable_stft_iff_of_norm_eq (Measure.measurePreserving_neg volume) fun z ↦ by
    rw [stft_negLpₗᵢ]

/-- Conjugating the signal and conjugating the window have the same effect on integrability of the
coefficient. -/
theorem integrable_stft_star_iff {g f : H} :
    Integrable (stft g (star f)) ↔ Integrable (stft (star g) f) :=
  integrable_stft_iff_of_norm_eq (measurePreserving_prodMap_id_neg (μ := volume) (ν := volume))
    fun z ↦ by rw [stft_star, Complex.norm_conj, Prod.map_apply, id]

/-- Taking the Fourier transform of both the window and the signal preserves integrability of the
coefficient. -/
@[simp]
theorem integrable_stft_fourier_iff {g f : H} :
    Integrable (stft (𝓕 g) (𝓕 f)) ↔ Integrable (stft g f) :=
  integrable_stft_iff_of_norm_eq
    (measurePreserving_prodMap_neg_id_comp_swap (μ := volume) (ν := volume)) (norm_stft_fourier g f)

/-- Reflecting the signal and reflecting the window have the same effect on the `L¹` norm of the
coefficient. -/
theorem integral_norm_stft_negLpₗᵢ (g f : H) :
    ∫ z, ‖stft g (negLpₗᵢ ℂ f) z‖ = ∫ z, ‖stft (negLpₗᵢ ℂ g) f z‖ := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  exact integral_norm_stft_eq_of_norm_eq (Measure.measurePreserving_neg volume) fun z ↦ by
    rw [stft_negLpₗᵢ]

/-- Conjugating the signal and conjugating the window have the same effect on the `L¹` norm of the
coefficient. -/
theorem integral_norm_stft_star (g f : H) :
    ∫ z, ‖stft g (star f) z‖ = ∫ z, ‖stft (star g) f z‖ :=
  integral_norm_stft_eq_of_norm_eq (measurePreserving_prodMap_id_neg (μ := volume) (ν := volume))
    fun z ↦ by rw [stft_star, Complex.norm_conj, Prod.map_apply, id]

/-- Taking the Fourier transform of both the window and the signal preserves the `L¹` norm of the
coefficient. -/
theorem integral_norm_stft_fourier (g f : H) :
    ∫ z, ‖stft (𝓕 g) (𝓕 f) z‖ = ∫ z, ‖stft g f z‖ :=
  integral_norm_stft_eq_of_norm_eq
    (measurePreserving_prodMap_neg_id_comp_swap (μ := volume) (ν := volume)) (norm_stft_fourier g f)

end TauCeti.TimeFrequencyAnalysis
