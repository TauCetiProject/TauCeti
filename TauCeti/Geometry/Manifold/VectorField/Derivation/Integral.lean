/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Derivation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.CompactSupport
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Integrating a finite sum of directional derivatives of smooth functions

A directional derivative of a compactly supported smooth function still has compact support.
Each finite sum of such derivatives has zero integral against a translation-invariant
measure finite on compact sets. Measurability of the open sets suffices. For example,
the measure can live on a completion of the Borel σ-algebra.
The constant directions may be linearly dependent. This form of integration by parts lets
one integrate a divergence in the algebra of smooth functions before choosing coordinates.
-/

public section

open Manifold MeasureTheory
open scoped ContDiff Manifold Distributions

namespace TauCeti

/-- A divergence in the smooth function algebra, written in any finite family of
constant directions, is integrable and has zero integral for compactly supported data. -/
theorem integral_sum_lineDerivation_eq_zero {E ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [mE : MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (v : ι → E) {f : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
    (hf : ∀ i, HasCompactSupport (f i)) :
    Integrable (⇑(∑ i, lineDerivation ℝ (v i) (f i))) μ ∧
      (∫ x, (∑ i, lineDerivation ℝ (v i) (f i)) x ∂μ) = 0 := by
  have hi (i : ι) : Integrable (lineDerivation ℝ (v i) (f i)) μ :=
    (lineDerivation ℝ (v i) (f i)).contMDiff.continuous.integrable_of_hasCompactSupport
      ((hf i).lineDerivation (v i))
  rw [ContMDiffMap.coe_sum]
  refine ⟨integrable_finsetSum' _ fun i _ ↦ hi i, ?_⟩
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
    ⟨f i, (f i).contMDiff.contDiff, hf i, Set.subset_univ _⟩
  have hφ : ⇑φ = ⇑(f i) := rfl
  have hm := OpensMeasurableSpace.borel_le (X := E)
  have hs : MeasurableSingletonClass E := inferInstance
  have hr : μ.IsAddRightInvariant := inferInstance
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  -- Push along the identity into the Borel space. The larger σ-algebra need
  -- not make all translations measurable.
  have : (μ.trim hm).IsAddRightInvariant := by
    rw [trim_eq_map]
    exact @Measure.isAddRightInvariant_map_of_measurableSingletonClass E E _ mE hs _ (borel E)
      _ μ hr (AddHom.id E) (measurable_id'' hm) Function.surjective_id
  have : (μ.trim hm).IsAddLeftInvariant := by
    refine ⟨fun x ↦ ?_⟩
    rw [show (x + ·) = (· + x) from funext (add_comm x), map_add_right_eq_self]
  have h := φ.integral_lineDeriv_eq_zero (μ := μ.trim hm) (by simp) (v i)
  simp_rw [(φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv] at h
  rw [hφ] at h
  rw [integral_trim hm (lineDerivation ℝ (v i) (f i)).contMDiff.continuous.stronglyMeasurable]
  simp only [lineDerivation_apply_apply]
  exact h

/-- Subtracting a divergence with compactly supported components leaves the integral
unchanged. No integrability of `F` is needed for the totalized Bochner integral. -/
theorem integral_sub_sum_lineDerivation {E ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [μ.IsAddLeftInvariant]
    (v : ι → E) (F : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) {B : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
    (hB : ∀ i, HasCompactSupport (B i)) :
    (∫ x, (F - ∑ i, lineDerivation ℝ (v i) (B i)) x ∂μ) = ∫ x, F x ∂μ := by
  by_cases hμ : IsFiniteMeasureOnCompacts μ
  case neg =>
    exact (integral_eq_zero_of_not_isFiniteMeasureOnCompacts_of_isAddLeftInvariant hμ
      (ContMDiffMap.contMDiff _).continuous).trans
      (integral_eq_zero_of_not_isFiniteMeasureOnCompacts_of_isAddLeftInvariant hμ
        F.contMDiff.continuous).symm
  obtain ⟨hd, hz⟩ := integral_sum_lineDerivation_eq_zero (μ := μ) v hB
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply]
  by_cases hi : Integrable F μ
  · rw [integral_sub hi hd, hz, sub_zero]
  · have hn : ¬Integrable (fun x ↦ F x - (∑ i, lineDerivation ℝ (v i) (B i)) x) μ :=
      fun h ↦ hi (by simpa only [Pi.add_def, sub_add_cancel] using h.add hd)
    rw [integral_undef hi, integral_undef hn]

end TauCeti
