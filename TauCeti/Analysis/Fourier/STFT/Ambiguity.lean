/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Moyal
public import TauCeti.Analysis.Fourier.STFT.PhaseSpace
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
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
  simp [centeredShift_centeredShift]

@[simp] theorem centeredShift_centeredShift_neg (z : E × E) (f : H) :
    centeredShift z (centeredShift (-z) f) = f := by
  simpa only [neg_neg] using centeredShift_neg_centeredShift (-z) f

/-- The inverse of the centered shift is the shift at the opposite phase point. -/
@[simp] theorem centeredShift_symm (z : E × E) :
    (centeredShift z).symm = centeredShift (-z) := by
  ext f : 1
  exact (centeredShift z).symm_apply_eq.mpr (centeredShift_centeredShift_neg z f).symm

/-- The adjoint of a centered shift is the shift at the opposite point. -/
theorem adjoint_centeredShift (z : E × E) :
    (centeredShift z : H →L[ℂ] H).adjoint = (centeredShift (-z) : H →L[ℂ] H) := by
  rw [LinearIsometryEquiv.adjoint_eq_symm, centeredShift_symm]

/-- A centered shift is unitary. -/
@[simp] theorem centeredShift_mem_unitary (z : E × E) :
    (centeredShift z : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) :=
  (Unitary.linearIsometryEquiv.symm (centeredShift z)).property

/-- Shifting both arguments of the STFT gives modulation by the symplectic character. -/
theorem stft_shift_shift (g f : H) (z w : E × E) :
    stft (shift z g) (shift z f) w = (Real.fourierChar (sigma z w) : ℂ) * stft g f w := by
  have h : shift w (shift z g) = (Real.fourierChar (-sigma z w) : ℂ) •
      shift z (shift w g) := by
    rw [shift_shift, shift_shift, add_comm w, smul_smul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, sigma_apply, real_inner_comm z.2 w.1]
    ring_nf
  rw [stft_apply, h, inner_smul_left, LinearIsometry.inner_map_map, stft_apply,
    AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj, inv_inv]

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

@[simp] theorem ambiguity_zero_left (g : H) (z : E × E) : ambiguity 0 g z = 0 := by
  simp [ambiguity_apply]

@[simp] theorem ambiguity_zero_right (f : H) (z : E × E) : ambiguity f 0 z = 0 := by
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

theorem continuous_ambiguity (f g : H) : Continuous (ambiguity f g) :=
  (continuous_centeredShift g).inner continuous_const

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

/-- The phases relating centered and uncentered coefficients cancel in a mixed product. -/
theorem ambiguity_mul_conj_ambiguity (f h g k : H) (z : E × E) :
    ambiguity f h z * conj (ambiguity g k z) = stft h f z * conj (stft k g z) := by
  rw [← RCLike.inner_apply, ← RCLike.inner_apply, ambiguity_eq_stft, ambiguity_eq_stft,
    ← smul_eq_mul, ← smul_eq_mul]
  exact inner_smul_smul_of_norm_eq_one (Circle.norm_coe _) _ _

/-- Exchanging the window and the signal reflects the modulus of the coefficient:
`|V_g f(-z)| = |V_f g(z)|`. -/
theorem norm_stft_neg (g f : H) (z : E × E) : ‖stft g f (-z)‖ = ‖stft f g z‖ := by
  rw [← norm_ambiguity, ← conj_ambiguity, Complex.norm_conj, norm_ambiguity]

/-- The coefficient `V_g f` is integrable if and only if `V_f g` is. -/
theorem integrable_stft_comm {g f : H} : Integrable (stft g f) ↔ Integrable (stft f g) := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  -- One direction suffices, by symmetry.
  have key (g f : H) (h : Integrable (stft g f)) : Integrable (stft f g) :=
    h.norm.comp_neg.mono' (continuous_stft f g).aestronglyMeasurable
      (.of_forall fun z ↦ (norm_stft_neg g f z).ge)
  exact ⟨key g f, key f g⟩

/-- The coefficients `V_g f` and `V_f g` have the same `L¹` norm. -/
theorem integral_norm_stft_comm (g f : H) : ∫ z, ‖stft g f z‖ = ∫ z, ‖stft f g z‖ := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  rw [← integral_neg_eq_self (fun z ↦ ‖stft g f z‖) volume]
  simp only [norm_stft_neg]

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
  exact inner_smul_smul_of_norm_eq_one (Circle.norm_coe _) _ _

@[simp] theorem norm_ambiguityL2 (f g : H) : ‖ambiguityL2 f g‖ = ‖g‖ * ‖f‖ := by
  rw [← norm_analysis]
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [coeFn_ambiguityL2 f g, coeFn_analysis g f] with z hf hg
  simp [hf, hg]

theorem ambiguityL2_add_left (f k g : H) :
    ambiguityL2 (f + k) g = ambiguityL2 f g + ambiguityL2 k g := by
  simp only [ambiguityL2, ← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (ambiguity_add_left f k g))

theorem ambiguityL2_add_right (f g h : H) :
    ambiguityL2 f (g + h) = ambiguityL2 f g + ambiguityL2 f h := by
  simp only [ambiguityL2, ← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (ambiguity_add_right f g h))

@[simp] theorem ambiguityL2_smul_left (c : ℂ) (f g : H) :
    ambiguityL2 (c • f) g = c • ambiguityL2 f g := by
  simp only [ambiguityL2, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (ambiguity_smul_left c f g))

@[simp] theorem ambiguityL2_smul_right (c : ℂ) (f g : H) :
    ambiguityL2 f (c • g) = conj c • ambiguityL2 f g := by
  simp only [ambiguityL2, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (ambiguity_smul_right c f g))

@[simp] theorem ambiguityL2_zero_left (g : H) : ambiguityL2 0 g = 0 := by
  simp [← norm_eq_zero]

@[simp] theorem ambiguityL2_zero_right (f : H) : ambiguityL2 f 0 = 0 := by
  simp [← norm_eq_zero]

/-- The L² ambiguity map, linear in the signal and conjugate-linear in the window. -/
def ambiguityCLM : H →L[ℂ] H →L⋆[ℂ] K :=
  (LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (ambiguityL2 (E := E))
    ambiguityL2_add_left ambiguityL2_smul_left
    ambiguityL2_add_right ambiguityL2_smul_right).mkContinuous₂ 1 fun f g ↦ by simp [mul_comm]

@[simp] theorem ambiguityCLM_apply (f g : H) : ambiguityCLM f g = ambiguityL2 f g := by
  rw [ambiguityCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂'ₛₗ_apply]

/-- The cross-ambiguity function depends jointly continuously on both L² inputs. -/
theorem continuous_ambiguityL2 : Continuous (fun p : H × H ↦ ambiguityL2 p.1 p.2) := by
  simpa using ((ambiguityCLM (E := E)).flip.continuous.comp continuous_snd).clm_apply
    continuous_fst

end TauCeti.TimeFrequencyAnalysis
