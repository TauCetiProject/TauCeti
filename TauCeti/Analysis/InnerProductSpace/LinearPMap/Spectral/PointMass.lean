/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectrumParts
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.PpSpectrum
public import TauCeti.Analysis.Normed.Operator.LinearPMap.ApproximatePointSpectrum
public import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Bounded
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Eigenbasis

/-!
# Approximate eigenvectors, eigenvalues and atoms of the spectral measure

Let `A` be a self-adjoint partial linear map on a Hilbert space. Its spectrum is its approximate
point spectrum: `z ∈ σ(A)` exactly when there are unit vectors `x n` in the domain of `A` with
`A (x n) - z • x n → 0` (`IsSelfAdjoint.spectrum_eq_approximatePointSpectrum`).

Over `ℂ`, let `P_A` be the spectral measure of `A`. A real `t` lies in the spectrum exactly when
`P_A` charges every neighbourhood of `t` (`IsSelfAdjoint.ofReal_mem_spectrum_iff`). This file shows
that the eigenvalues are the atoms of `P_A`: the range of `P_A({t})` is the eigenspace
`ker (A - t I)`, so `t` is an eigenvalue exactly when `P_A({t}) ≠ 0`, and `t` lies in the continuous
spectrum exactly when `P_A({t}) = 0` while `P_A` charges every neighbourhood of `t`.

## Main results

* `IsSelfAdjoint.spectrum_eq_approximatePointSpectrum`: the spectrum of a self-adjoint operator is
  its approximate point spectrum.
* `IsSelfAdjoint.range_spectralPVM_proj_singleton`: `P_A({t})` projects onto the eigenspace of `t`.
* `IsSelfAdjoint.ofReal_mem_pointSpectrum_iff`, `IsSelfAdjoint.ofReal_mem_continuousSpectrum_iff`:
  the point and continuous spectra in terms of `P_A`.
* `IsSelfAdjoint.ofReal_image_ppSpectrum_eq_closure_pointSpectrum`: the pure point spectrum of
  `P_A` is the closure of the set of eigenvalues.
* `TauCeti.ProjValMeasure.ofReal_mem_pointSpectrum_spectralIntegral_iff`,
  `TauCeti.ProjValMeasure.ofReal_mem_spectrum_spectralIntegral_iff`: the eigenvalues and the
  spectrum of `∫ f dP` for a real Borel function `f`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Lemma 2.16, Theorem 3.8 and Problem 3.10.
-/

public section

open TauCeti MeasureTheory LinearPMap Set

namespace IsSelfAdjoint

/-! ### Approximate eigenvectors -/

/-- **The spectrum of a self-adjoint operator is its approximate point spectrum**: `z` lies in the
spectrum of `A` exactly when there are unit vectors `x n` in the domain of `A` with
`A (x n) - z • x n → 0`. -/
theorem spectrum_eq_approximatePointSpectrum {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {A : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A) :
    A.spectrum = A.approximatePointSpectrum := by
  refine Subset.antisymm (fun z hz ↦ ?_) approximatePointSpectrum_subset_spectrum
  by_contra h
  obtain ⟨c, hc, hle⟩ := notMem_approximatePointSpectrum_iff.1 h
  exact (A.mem_spectrum_iff z).1 hz (hA.mem_continuousResolventSet_of_norm_le hc hle)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-! ### Eigenvalues are atoms -/

/-- The spectral projection of a point `t` fixes exactly the vectors of the eigenspace
`ker (A - t I)`. -/
theorem spectralPVM_proj_singleton_apply_eq_self_iff (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    (A.spectralPVM hA).proj {t} (measurableSet_singleton t) x = x ↔
      x ∈ (A.subScalar (t : ℂ)).ker := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `A - t` cut down to `{t}` is zero.
    have hcr : ∀ s ∈ ({t} : Set ℝ), |s - t| ≤ 0 := by simp
    have hcut : A.spectralCut hA {t} (measurableSet_singleton t) t 0 le_rfl hcr = 0 :=
      norm_le_zero_iff.1 (hA.norm_spectralCut_le _ _ _ _ _ _)
    have hg := hA.mem_graph_spectralCut {t} (measurableSet_singleton t) t 0 le_rfl hcr x
    rw [hcut, _root_.zero_apply, zero_add, h] at hg
    exact mem_ker_subScalar_iff_mem_graph.2 hg
  · obtain ⟨hx, hAx⟩ := mem_ker_subScalar_iff.1 h
    simpa using spectralPVM_proj_apply_of_apply_eq_smul hA (measurableSet_singleton t) ⟨x, hx⟩ hAx

/-- **The spectral projection of a point is the projection onto its eigenspace**: the range of
`P_A({t})` is `ker (A - t I)`. -/
theorem range_spectralPVM_proj_singleton (hA : IsSelfAdjoint A) (t : ℝ) :
    ((A.spectralPVM hA).proj {t} (measurableSet_singleton t)).range =
      (A.subScalar (t : ℂ)).ker := by
  ext x
  rw [← hA.spectralPVM_proj_singleton_apply_eq_self_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ⟨x, h⟩⟩
  rw [← hy]
  exact (A.spectralPVM hA).proj_apply_proj _ _ y

/-- **Eigenvalues are the atoms of the spectral measure**: a real `t` is an eigenvalue of a
self-adjoint operator exactly when `P_A({t}) ≠ 0`. -/
theorem ofReal_mem_pointSpectrum_iff (hA : IsSelfAdjoint A) (t : ℝ) :
    (t : ℂ) ∈ A.pointSpectrum ↔
      (A.spectralPVM hA).proj {t} (measurableSet_singleton t) ≠ 0 := by
  rw [ne_eq, ProjValMeasure.proj_eq_zero_iff_range_eq_bot, ← ne_eq, Submodule.ne_bot_iff,
    mem_pointSpectrum_iff_exists]
  change _ ↔ ∃ x ∈ ((A.spectralPVM hA).proj {t} (measurableSet_singleton t)).range, x ≠ 0
  simp only [hA.range_spectralPVM_proj_singleton, mem_ker_subScalar_iff]
  exact ⟨fun ⟨x, hx, hAx⟩ ↦ ⟨x, ⟨x.property, hAx⟩, hx⟩, fun ⟨x, ⟨hx, hAx⟩, h0⟩ ↦ ⟨⟨x, hx⟩, h0, hAx⟩⟩

/-- The set of eigenvalues of a self-adjoint operator is the set of atoms of its spectral
measure. -/
theorem pointSpectrum_eq_image (hA : IsSelfAdjoint A) :
    A.pointSpectrum =
      ((↑) : ℝ → ℂ) '' {t | (A.spectralPVM hA).proj {t} (measurableSet_singleton t) ≠ 0} := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have him : z.im = 0 := hA.spectrum_subset_im_eq_zero (pointSpectrum_subset_spectrum hz)
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    exact ⟨z.re, (hA.ofReal_mem_pointSpectrum_iff _).1 (hz' ▸ hz), hz'.symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact (hA.ofReal_mem_pointSpectrum_iff t).2 ht

/-- **The continuous spectrum in terms of the spectral measure**: a real `t` lies in the continuous
spectrum of a self-adjoint operator exactly when `P_A({t}) = 0` and `P_A((t - ε, t + ε)) ≠ 0` for
every `ε > 0`. -/
theorem ofReal_mem_continuousSpectrum_iff (hA : IsSelfAdjoint A) (t : ℝ) :
    (t : ℂ) ∈ A.continuousSpectrum ↔
      (A.spectralPVM hA).proj {t} (measurableSet_singleton t) = 0 ∧
        ∀ ε > 0, (A.spectralPVM hA).proj (Ioo (t - ε) (t + ε)) measurableSet_Ioo ≠ 0 := by
  have hp := hA.ofReal_mem_pointSpectrum_iff t
  rw [← hA.ofReal_mem_spectrum_iff, hA.spectrum_eq_union, mem_union]
  have h : (t : ℂ) ∈ A.pointSpectrum → (t : ℂ) ∉ A.continuousSpectrum :=
    fun h ↦ disjoint_left.1 A.disjoint_pointSpectrum_continuousSpectrum h
  tauto

/-- The pure point spectrum of the spectral measure of a self-adjoint operator is the closure of
its set of eigenvalues. -/
theorem ofReal_image_ppSpectrum_eq_closure_pointSpectrum (hA : IsSelfAdjoint A) :
    ((↑) : ℝ → ℂ) '' (A.spectralPVM hA).ppSpectrum = closure A.pointSpectrum := by
  rw [ProjValMeasure.ppSpectrum_eq_closure, hA.pointSpectrum_eq_image]
  exact (Complex.isUniformEmbedding_ofReal.isClosedEmbedding.closure_image_eq _).symm

end IsSelfAdjoint

/-! ### Functions of a self-adjoint operator -/

namespace TauCeti.ProjValMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure ℝ H) {f : ℝ → ℝ}

/-- For a real Borel function `f`, a real `t` is an eigenvalue of the self-adjoint operator
`∫ f dP` exactly when `P` charges the level set `f ⁻¹' {t}`. -/
theorem ofReal_mem_pointSpectrum_spectralIntegral_iff (hf : Measurable f) (t : ℝ) :
    (t : ℂ) ∈ (P.spectralIntegral (fun s ↦ (f s : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)).pointSpectrum ↔
        P.proj (f ⁻¹' {t}) (hf (measurableSet_singleton t)) ≠ 0 := by
  have hA := P.isSelfAdjoint_spectralIntegral_ofReal hf
  rw [hA.ofReal_mem_pointSpectrum_iff, hA.spectralPVM_eq_map_of_spectralIntegral_ofReal_eq P hf rfl]
  simp only [map_proj]

/-- A real `t` outside the range of a real Borel function `f` is not an eigenvalue of `∫ f dP`,
though it may lie in its spectrum. -/
theorem ofReal_notMem_pointSpectrum_spectralIntegral_of_notMem_range (hf : Measurable f) {t : ℝ}
    (ht : t ∉ range f) :
    (t : ℂ) ∉ (P.spectralIntegral (fun s ↦ (f s : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)).pointSpectrum := by
  rw [P.ofReal_mem_pointSpectrum_spectralIntegral_iff hf, not_not]
  simp only [preimage_singleton_eq_empty.2 ht, proj_empty]

/-- For a real Borel function `f`, a real `t` lies in the spectrum of the self-adjoint operator
`∫ f dP` exactly when `P` charges `f ⁻¹' (t - ε, t + ε)` for every `ε > 0`. -/
theorem ofReal_mem_spectrum_spectralIntegral_iff (hf : Measurable f) (t : ℝ) :
    (t : ℂ) ∈ (P.spectralIntegral (fun s ↦ (f s : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)).spectrum ↔
        ∀ ε > 0, P.proj (f ⁻¹' Ioo (t - ε) (t + ε)) (hf measurableSet_Ioo) ≠ 0 := by
  have hA := P.isSelfAdjoint_spectralIntegral_ofReal hf
  rw [hA.ofReal_mem_spectrum_iff, hA.spectralPVM_eq_map_of_spectralIntegral_ofReal_eq P hf rfl]
  simp only [map_proj]

end TauCeti.ProjValMeasure
