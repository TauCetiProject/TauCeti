/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Moyal
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Lp
import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.Tactic.Module

/-!
# Centered shifts and the cross-ambiguity function

The symmetric Schrödinger action gives the centered shift. Its coefficient, linear in
the signal, differs from the STFT by a phase which cancels in mixed orthogonality.
We use the negative Fourier sign as in Faulhuber, *Time-Frequency Analysis*,
Definition 3.2, p. 25.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

local notation "χ" => Circle.coeHom.compAddChar Real.fourierChar
local notation "χ_unit" => (fun s ↦ (Circle.norm_coe (Real.fourierChar s) : ‖χ s‖ = 1))
attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- The time-frequency convention uses the negative of `TauCeti.stdSymplecticForm`. -/
def sigma (z w : E × E) : ℝ := -stdSymplecticForm z w

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sigma_eq_neg_stdSymplecticForm (z w : E × E) :
    sigma z w = -stdSymplecticForm z w := (rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sigma_apply (z w : E × E) :
    sigma z w = ⟪z.2, w.1⟫_ℝ - ⟪z.1, w.2⟫_ℝ := by
  rw [sigma_eq_neg_stdSymplecticForm, stdSymplecticForm_apply, neg_sub]

/-- The centered shift, the symmetric Schrödinger representation at central coordinate zero. -/
def centeredShift (z : E × E) : H →ₗᵢ[ℂ] H where
  toLinearMap := (innerₗ E).schroedingerLp χ ℂ volume 2
    χ_unit aestronglyMeasurable_modulation
    ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩
  norm_map' := LinearMap.norm_schroedingerLp_apply (B := innerₗ E) (ψ := χ) _ _ _

/-- Passing from polarized to symmetric coordinates contributes half the phase. -/
theorem centeredShift_apply (z : E × E) (f : H) :
    centeredShift z f = (Real.fourierChar (-⟪z.1, z.2⟫_ℝ / 2) : ℂ) • shift z f := by
  apply Lp.ext
  refine (LinearMap.coeFn_schroedingerLp (B := innerₗ E) (ψ := χ)
    χ_unit aestronglyMeasurable_modulation
    ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩ f).trans ?_
  filter_upwards [Lp.coeFn_smul (Real.fourierChar (-⟪z.1, z.2⟫_ℝ / 2) : ℂ) (shift z f),
    coeFn_shift z f] with t ht hf
  rw [ht, Pi.smul_apply, hf]
  have hχ (s : ℝ) : χ s = (Real.fourierChar s : ℂ) := by
    rw [MonoidHom.coe_compAddChar, Function.comp_apply]
    exact Circle.coeHom_apply _
  simp [LinearMap.schroedinger_apply, hχ, sub_eq_add_neg, invOf_eq_inv,
    div_eq_mul_inv, mul_comm, mul_left_comm, AddChar.map_add_eq_mul]

@[simp] theorem centeredShift_zero_apply (f : H) :
    centeredShift (0 : E × E) f = f := by simp [centeredShift_apply]

/-- The centered shifts compose with the alternating cocycle. -/
theorem centeredShift_centeredShift (z w : E × E) (f : H) :
    centeredShift z (centeredShift w f) =
      (Real.fourierChar (sigma z w / 2) : ℂ) • centeredShift (z + w) f := by
  simp only [centeredShift_apply, map_smul, shift_shift, smul_smul,
    ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 3
  simp only [sigma_apply, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
    real_inner_comm w.1 z.2]
  ring

@[simp] theorem centeredShift_neg_centeredShift (z : E × E) (f : H) :
    centeredShift (-z) (centeredShift z f) = f := by
  simp [centeredShift_centeredShift, sigma_apply, real_inner_comm z.2 z.1]

/-- A centered shift is unitary, with inverse given by negating the phase point. -/
theorem surjective_centeredShift (z : E × E) : Function.Surjective (centeredShift z) :=
  fun f ↦ ⟨centeredShift (-z) f, by simpa using centeredShift_neg_centeredShift (-z) f⟩

/-- The adjoint of a centered shift is the shift at the opposite point. -/
@[simp] theorem adjoint_centeredShift (z : E × E) :
    (centeredShift z).toContinuousLinearMap.adjoint =
      (centeredShift (-z)).toContinuousLinearMap := by
  ext f : 1
  apply ext_inner_left ℂ
  intro k
  rw [ContinuousLinearMap.adjoint_inner_right]
  simpa using ((centeredShift (-z)).inner_map_map (centeredShift z k) f).symm

/-- Cross-ambiguity with signal first and window second. -/
def ambiguity (f g : H) (z : E × E) : ℂ := ⟪centeredShift z g, f⟫_ℂ

theorem ambiguity_apply (f g : H) (z : E × E) :
    ambiguity f g z = ⟪centeredShift z g, f⟫_ℂ := (rfl)

/-- The phase relating the ambiguity function to the STFT. -/
theorem ambiguity_eq_stft (f g : H) (z : E × E) :
    ambiguity f g z = (Real.fourierChar (⟪z.1, z.2⟫_ℝ / 2) : ℂ) * stft g f z := by
  rw [ambiguity_apply, centeredShift_apply, inner_smul_left, stft_apply,
    neg_div, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj, inv_inv]

@[simp] theorem ambiguity_zero (f g : H) : ambiguity f g 0 = ⟪g, f⟫_ℂ := by
  simp [ambiguity_apply]

theorem ambiguity_add_left (f k g : H) (z : E × E) :
    ambiguity (f + k) g z = ambiguity f g z + ambiguity k g z := by
  simp [ambiguity_apply, inner_add_right]

theorem ambiguity_add_right (f g h : H) (z : E × E) :
    ambiguity f (g + h) z = ambiguity f g z + ambiguity f h z := by
  simp [ambiguity_apply, inner_add_left]

@[simp] theorem ambiguity_smul_left (c : ℂ) (f g : H) (z : E × E) :
    ambiguity (c • f) g z = c * ambiguity f g z := by
  simp [ambiguity_apply, inner_smul_right]

@[simp] theorem ambiguity_smul_right (c : ℂ) (f g : H) (z : E × E) :
    ambiguity f (c • g) z = conj c * ambiguity f g z := by
  simp [ambiguity_apply, inner_smul_left]

/-- Swapping the inputs conjugates and reflects the coefficient. -/
theorem conj_ambiguity (f g : H) (z : E × E) :
    conj (ambiguity f g z) = ambiguity g f (-z) := by
  rw [ambiguity_apply, inner_conj_symm, ambiguity_apply]
  simpa using (centeredShift (-z)).inner_map_map f (centeredShift z g) |>.symm

theorem continuous_ambiguity (f g : H) : Continuous (ambiguity f g) := by
  rw [funext (ambiguity_eq_stft f g)]
  exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
    ((continuous_fst.inner continuous_snd).div_const 2))).mul (continuous_stft g f)

/-- Every position slice of the centered product is integrable. -/
theorem integrable_ambiguity_slice (f g : H) (x : E) :
    Integrable (fun t ↦ f (t + (2 : ℝ)⁻¹ • x) * conj (g (t - (2 : ℝ)⁻¹ • x))) :=
  ((Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume _)).integrable_mul
    (((Lp.memLp g).comp_measurePreserving (measurePreserving_sub_right volume _)).star)

/-- Fourier slice formula for the centered coefficient. -/
theorem ambiguity_eq_fourier (f g : H) (x ω : E) :
    ambiguity f g (x, ω) =
      𝓕 (fun t ↦ f (t + (2 : ℝ)⁻¹ • x) * conj (g (t - (2 : ℝ)⁻¹ • x))) ω := by
  have h (t : E) : t + (2 : ℝ)⁻¹ • x - x = t - (2 : ℝ)⁻¹ • x := by module
  have ht := fourier_comp_sub_const (fun t ↦ f t * conj (g (t - x))) (-((2 : ℝ)⁻¹ • x)) ω
  simp only [h, sub_neg_eq_add, inner_neg_left, neg_neg, real_inner_smul_left,
    Circle.smul_def, smul_eq_mul] at ht
  rw [ambiguity_eq_stft, stft_eq_fourier, ht]
  simp [div_eq_mul_inv, mul_comm]

@[simp] theorem norm_ambiguity (f g : H) (z : E × E) : ‖ambiguity f g z‖ = ‖stft g f z‖ := by
  simp [ambiguity_eq_stft]

theorem memLp_ambiguity (f g : H) : MemLp (ambiguity f g) 2 :=
  (memLp_stft g f).mono (continuous_ambiguity f g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ (norm_ambiguity f g z).le)

/-- The ambiguity function as a phase-space L² class. -/
def ambiguityL2 (f g : H) : K := (memLp_ambiguity f g).toLp _

theorem coeFn_ambiguityL2 (f g : H) : ⇑(ambiguityL2 f g) =ᵐ[volume] ambiguity f g :=
  (memLp_ambiguity f g).coeFn_toLp

/-- Mixed orthogonality for ambiguity functions. -/
theorem inner_ambiguityL2 (k h f g : H) :
    ⟪ambiguityL2 k h, ambiguityL2 f g⟫_ℂ = ⟪k, f⟫_ℂ * ⟪g, h⟫_ℂ := by
  rw [L2.inner_def, ← integral_inner_stft]
  apply integral_congr_ae
  filter_upwards [coeFn_ambiguityL2 k h, coeFn_ambiguityL2 f g] with z hk hf
  rw [hk, hf, ambiguity_eq_stft, ambiguity_eq_stft, ← smul_eq_mul, ← smul_eq_mul]
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← Circle.coe_inv_eq_conj]
  simp

@[simp] theorem norm_ambiguityL2 (f g : H) : ‖ambiguityL2 f g‖ = ‖g‖ * ‖f‖ := by
  rw [← norm_analysis]
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [coeFn_ambiguityL2 f g, coeFn_analysis g f] with z hf hg
  simp [hf, hg]

theorem continuous_ambiguityL2_left (g : H) : Continuous (fun f ↦ ambiguityL2 f g) := by
  suffices LipschitzWith ‖g‖₊ (fun f ↦ ambiguityL2 f g) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro f k
  have h : ambiguityL2 f g - ambiguityL2 k g = ambiguityL2 (f - k) g := by
    apply Lp.ext
    refine (Lp.coeFn_sub_ae_eq_of_ae_eq (coeFn_ambiguityL2 f g)
      (coeFn_ambiguityL2 k g)).trans ?_
    refine Filter.EventuallyEq.trans ?_ (coeFn_ambiguityL2 (f - k) g).symm
    exact Filter.Eventually.of_forall fun z ↦ by simp [ambiguity_apply, inner_sub_right]
  simp [dist_eq_norm, h]

theorem continuous_ambiguityL2_right (f : H) : Continuous (ambiguityL2 f) := by
  suffices LipschitzWith ‖f‖₊ (ambiguityL2 f) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro g h
  have he : ambiguityL2 f g - ambiguityL2 f h = ambiguityL2 f (g - h) := by
    apply Lp.ext
    refine (Lp.coeFn_sub_ae_eq_of_ae_eq (coeFn_ambiguityL2 f g)
      (coeFn_ambiguityL2 f h)).trans ?_
    refine Filter.EventuallyEq.trans ?_ (coeFn_ambiguityL2 f (g - h)).symm
    exact Filter.Eventually.of_forall fun z ↦ by simp [ambiguity_apply, inner_sub_left]
  simp [dist_eq_norm, he, mul_comm]

end TauCeti.TimeFrequencyAnalysis
