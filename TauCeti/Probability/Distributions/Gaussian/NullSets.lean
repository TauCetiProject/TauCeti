/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian null sets under affine changes of variables

The standard Gaussian and Lebesgue measure on a finite-dimensional real inner product space have
the same null sets, hence the same null measurable sets. In particular, translations and nonzero
scalar dilations preserve Gaussian null sets. This allows almost-everywhere properties of a
function to be transported to the integrands defining Gaussian smoothing, including in dimension
zero. Nonzero dilations also preserve full Gaussian outer measure.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Pointwise

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Standard Gaussian measure is absolutely continuous with respect to Lebesgue measure. -/
theorem stdGaussian_absolutelyContinuous_volume : stdGaussian E ≪ (volume : Measure E) := by
  rw [stdGaussian_eq_withDensity_norm E]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure is absolutely continuous with respect to standard Gaussian measure. -/
theorem volume_absolutelyContinuous_stdGaussian : (volume : Measure E) ≪ stdGaussian E := by
  rw [stdGaussian_eq_withDensity_norm E]
  exact absolutelyContinuous_withDensity_ofReal (by fun_prop)
    (Filter.Eventually.of_forall fun x => by positivity)

/-- A set is null measurable for the standard Gaussian measure exactly when it is Lebesgue
measurable. -/
theorem nullMeasurableSet_stdGaussian_iff {s : Set E} :
    NullMeasurableSet s (stdGaussian E) ↔ NullMeasurableSet s volume :=
  ⟨fun h ↦ h.mono_ac volume_absolutelyContinuous_stdGaussian,
    fun h ↦ h.mono_ac stdGaussian_absolutelyContinuous_volume⟩

/-- An affine map with nonzero scalar linear part preserves Gaussian null sets. -/
theorem quasiMeasurePreserving_add_smul_stdGaussian (x : E) {σ : ℝ} (hσ : σ ≠ 0) :
    QuasiMeasurePreserving (fun z => x + σ • z) (stdGaussian E) (stdGaussian E) := by
  exact ((quasiMeasurePreserving_add_left (volume : Measure E) x).comp
    (Measure.quasiMeasurePreserving_smul volume hσ)).mono
      stdGaussian_absolutelyContinuous_volume volume_absolutelyContinuous_stdGaussian

/-- An almost-everywhere assertion holds after a nondegenerate affine change of Gaussian
variables exactly when it holds before the change. No measurability of the assertion is needed. -/
theorem ae_add_smul_stdGaussian_iff (x : E) {σ : ℝ} (hσ : σ ≠ 0) {p : E → Prop} :
    (∀ᵐ z ∂stdGaussian E, p (x + σ • z)) ↔ ∀ᵐ z ∂stdGaussian E, p z := by
  refine ⟨fun h => ?_, (quasiMeasurePreserving_add_smul_stdGaussian x hσ).ae⟩
  have h' := (quasiMeasurePreserving_add_smul_stdGaussian (-σ⁻¹ • x)
    (inv_ne_zero hσ)).ae h
  simpa [smul_add, smul_smul, hσ] using h'

/-- A nonzero dilation preserves Gaussian null sets in both directions. No measurability of
the set is needed. -/
@[simp] theorem stdGaussian_smul_eq_zero_iff {t : ℝ} (ht : t ≠ 0) (C : Set E) :
    stdGaussian E (t • C) = 0 ↔ stdGaussian E C = 0 := by
  rw [measure_eq_zero_iff_ae_notMem, ← ae_add_smul_stdGaussian_iff 0 ht,
    measure_eq_zero_iff_ae_notMem]
  simp only [zero_add, Set.smul_mem_smul_set_iff₀ ht]

/-- A nonzero dilation preserves full Gaussian outer measure in both directions.
For a nonmeasurable set, having full outer measure need not mean being conull. -/
@[simp] theorem stdGaussian_smul_eq_one_iff {t : ℝ} (ht : t ≠ 0) (C : Set E) :
    stdGaussian E (t • C) = 1 ↔ stdGaussian E C = 1 := by
  have aux {r : ℝ} (hr : r ≠ 0) {S : Set E} (h : stdGaussian E S = 1) :
      stdGaussian E (r • S) = 1 := by
    let T := toMeasurable (stdGaussian E) (r • S)
    have hT : MeasurableSet T := measurableSet_toMeasurable _ _
    have hpre : S ⊆ (fun z ↦ (0 : E) + r • z) ⁻¹' T := fun z hz ↦ by
      rw [Set.mem_preimage, zero_add]
      exact subset_toMeasurable _ _ (Set.smul_mem_smul_set hz)
    rw [← measure_toMeasurable (r • S), ← mem_ae_iff_prob_eq_one hT,
      ← Filter.eventually_mem_set, ← ae_add_smul_stdGaussian_iff 0 hr]
    exact (mem_ae_iff_prob_eq_one (hT.preimage (by fun_prop))).2
      (le_antisymm prob_le_one (h.ge.trans (measure_mono hpre)))
  exact ⟨fun h ↦ by simpa only [inv_smul_smul₀ ht] using aux (inv_ne_zero ht) h, aux ht⟩

end TauCeti.Probability
