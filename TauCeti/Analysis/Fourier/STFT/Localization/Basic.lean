/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Moyal
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Mixed-window localization operators

A bounded mask acts on the STFT with analysis window `g`. Synthesis uses the
adjoint of analysis with window `h`. The weak formula also characterizes
localization for integrable masks, for which the multiplier need not be bounded.

See Luef–Skrettingland, *Convolutions for localization operators*, §2.7, p. 8,
and Abreu–Gröchenig–Romero, *Harmonic analysis in phase space and finite
Weyl-Heisenberg ensembles*, (2.14)–(2.15). The inner product here is linear
in the second argument.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped InnerProductSpace ComplexConjugate ENNReal ComplexOrder

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "M" => Lp ℂ ∞ (volume : Measure (E × E))

/-- Weak localization with analysis window `g` and synthesis window `h`.
Absolute convergence is a separate conclusion for each class of masks. -/
def IsLocalization (g h : H) (m : E × E → ℂ) (T : H →L[ℂ] H) : Prop :=
  ∀ k f, ⟪k, T f⟫_ℂ = ∫ z, m z * stft g f z * conj (stft h k z)

theorem isLocalization_iff {g h : H} {m : E × E → ℂ} {T : H →L[ℂ] H} :
    IsLocalization g h m T ↔ ∀ k f, ⟪k, T f⟫_ℂ = ∫ z, m z * stft g f z * conj (stft h k z) :=
  Iff.rfl

/-- The weak formula determines the operator uniquely. -/
theorem IsLocalization.unique {g h : H} {m : E × E → ℂ} {S T : H →L[ℂ] H}
    (hS : IsLocalization g h m S) (hT : IsLocalization g h m T) : S = T := by
  ext f : 1
  exact ext_inner_left ℂ fun k ↦ (hS k f).trans (hT k f).symm

/-- The weak formula is independent of the representative of the mask. -/
theorem IsLocalization.congr {g h : H} {m n : E × E → ℂ} {T : H →L[ℂ] H}
    (hT : IsLocalization g h m T) (hm : m =ᵐ[volume] n) :
    IsLocalization g h n T := by
  intro k f
  rw [hT k f]
  exact integral_congr_ae (hm.mono fun z hz ↦ by simp only [hz])

/-- A nonnegative mask and equal windows give a positive operator. -/
theorem IsLocalization.isPositive {g : H} {m : E × E → ℂ} {T : H →L[ℂ] H}
    (hT : IsLocalization g g m T) (hm : ∀ᵐ z, 0 ≤ m z) :
    T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro f
  have hp : 0 ≤ ⟪T f, f⟫_ℂ := by
    rw [← inner_conj_symm, ← Complex.star_def, star_nonneg_iff, hT f f]
    apply integral_nonneg_of_ae
    filter_upwards [hm] with z hz
    rw [Pi.zero_apply, mul_assoc, Complex.mul_conj]
    exact mul_nonneg hz (Complex.zero_le_real.mpr (Complex.normSq_nonneg _))
  exact ⟨(Complex.eq_re_of_ofReal_le hp).symm, (RCLike.nonneg_iff.mp hp).1⟩

/-- Localization by a bounded mask, as STFT analysis, multiplication and synthesis. -/
def localization (g h : H) (m : M) : H →L[ℂ] H :=
  (analysis h).adjoint ∘L Lp.multiplicationOperator m ∘L analysis g

theorem localization_def (g h : H) (m : M) :
    localization g h m = (analysis h).adjoint ∘L Lp.multiplicationOperator m ∘L analysis g :=
  (rfl)

theorem localization_apply (g h : H) (m : M) (f : H) :
    localization g h m f =
      (analysis h).adjoint (Lp.multiplicationOperator m (analysis g f)) := (rfl)

/-- Absolute convergence of the weak integral for an essentially bounded mask. -/
theorem integrable_mul_stft_mul_conj_stft_of_memLp_top {m : E × E → ℂ} (hm : MemLp m ∞)
    (g h k f : H) : Integrable (fun z ↦ m z * stft g f z * conj (stft h k z)) :=
  (hm.mul (memLp_stft g f) (r := 2)).integrable_mul (memLp_stft h k).star

/-- The weak integral is absolutely convergent for every integrable mask. -/
theorem integrable_mul_stft_mul_conj_stft_of_integrable {m : E × E → ℂ} (hm : Integrable m)
    (g h k f : H) : Integrable (fun z ↦ m z * stft g f z * conj (stft h k z)) := by
  have hg := hm.mul_bdd (continuous_stft g f).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_stft_le g f))
  exact hg.mul_bdd (continuous_stft h k).star.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by simpa using norm_stft_le h k z)

/-- The compression satisfies the weak localization formula. -/
theorem isLocalization_localization (g h : H) (m : M) :
    IsLocalization g h m (localization g h m) := by
  intro k f
  rw [localization_apply, inner_adjoint_analysis]
  apply integral_congr_ae
  filter_upwards [Lp.multiplicationOperator_ae m (analysis g f), coeFn_analysis g f]
    with z hz hf
  simp [hz, hf, RCLike.inner_apply]

/-- The norm bound uses both window norms, with no normalization hypothesis. -/
theorem norm_localization_le (g h : H) (m : M) :
    ‖localization g h m‖ ≤ ‖m‖ * ‖g‖ * ‖h‖ := by
  have ha (u : H) : ‖analysis u‖ ≤ ‖u‖ :=
    (analysis u).opNorm_le_bound (norm_nonneg _) fun f ↦ (norm_analysis u f).le
  rw [localization_def]
  refine (ContinuousLinearMap.opNorm_comp_comp_le _ _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map, mul_rotate]
  gcongr
  · exact Lp.norm_multiplicationOperator_le m
  · exact ha g
  · exact ha h

@[simp] theorem localization_zero_mask (g h : H) : localization g h 0 = 0 :=
  norm_le_zero_iff.mp ((norm_localization_le g h 0).trans (by simp))

@[simp] theorem localization_zero_left (h : H) (m : M) : localization 0 h m = 0 :=
  norm_le_zero_iff.mp ((norm_localization_le 0 h m).trans (by simp))

@[simp] theorem localization_zero_right (g : H) (m : M) : localization g 0 m = 0 :=
  norm_le_zero_iff.mp ((norm_localization_le g 0 m).trans (by simp))

@[simp] theorem localization_add_mask (g h : H) (m n : M) :
    localization g h (m + n) = localization g h m + localization g h n := by
  ext f : 1
  simp [localization_apply, Lp.multiplicationOperator_add]

@[simp] theorem localization_smul_mask (g h : H) (c : ℂ) (m : M) :
    localization g h (c • m) = c • localization g h m := by
  ext f : 1
  simp [localization_apply, Lp.multiplicationOperator_smul]

@[simp] theorem localization_add_left (g g' h : H) (m : M) :
    localization (g + g') h m = localization g h m + localization g' h m := by
  ext f : 1
  simp [localization_apply, analysis_add]

@[simp] theorem localization_add_right (g h h' : H) (m : M) :
    localization g (h + h') m = localization g h m + localization g h' m := by
  ext f : 1
  simp [localization_apply, analysis_add]

@[simp] theorem localization_smul_left (c : ℂ) (g h : H) (m : M) :
    localization (c • g) h m = conj c • localization g h m := by
  ext f : 1
  simp [localization_apply]

@[simp] theorem localization_smul_right (c : ℂ) (g h : H) (m : M) :
    localization g (c • h) m = c • localization g h m := by
  ext f : 1
  simp [localization_apply, map_smulₛₗ]

/-- Taking the adjoint exchanges the windows and conjugates the mask. -/
@[simp] theorem adjoint_localization (g h : H) (m : M) :
    (localization g h m).adjoint = localization h g (star m) := by
  simp only [localization, ContinuousLinearMap.adjoint_comp, Lp.adjoint_multiplicationOperator,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- The constant mask recovers mixed-window reconstruction. -/
@[simp] theorem localization_one (g h : H) :
    localization g h 1 = ⟪g, h⟫_ℂ • (1 : H →L[ℂ] H) := by
  ext f : 1
  simp [localization_apply, Lp.multiplicationOperator_one, adjoint_analysis_analysis]

end TauCeti.TimeFrequencyAnalysis
