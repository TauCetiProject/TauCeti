/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralSubspace
public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.Basic
public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.ProjValMeasure
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Conj
import TauCeti.MeasureTheory.Measure.Haar.Submersion

/-!
# The spectral measure and the spectral type of the free Hamiltonian

The free Hamiltonian `H₀ = -Δ / (2m)` on `L²(E; F)` is multiplication by `4π² ‖ξ‖² / (2m)` on the
Fourier side. So its spectral projection for a Borel set `B` cuts off the Fourier transform to the
set of the `ξ` with `4π² ‖ξ‖² / (2m) ∈ B`, and its diagonal measure at `ψ` is the image of
`‖𝓕 ψ‖² dξ` under `ξ ↦ 4π² ‖ξ‖² / (2m)`.

For `m ≠ 0` and `E ≠ 0` this map pulls Lebesgue null sets back to null sets, since its derivative
vanishes only at `0`. So the spectrum of `H₀` is purely absolutely continuous. For `E = 0` or
`m = 0` the operator is zero, and every vector is an eigenvector.

## Main results

* `TauCeti.spectralPVM_freeHamiltonian_diag`, `TauCeti.fourier_spectralPVM_freeHamiltonian_proj`:
  the diagonal measures and the spectral projections of `H₀`.
* `TauCeti.acSubspace_spectralPVM_freeHamiltonian`: every vector is of absolutely continuous type.
* `TauCeti.acSpectrum_spectralPVM_freeHamiltonian`,
  `TauCeti.ppSpectrum_spectralPVM_freeHamiltonian`,
  `TauCeti.scSpectrum_spectralPVM_freeHamiltonian`: for `m > 0` the absolutely continuous spectrum
  is `[0, ∞)`, and the pure point and the singular continuous spectra are empty.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 7.2.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set
open scoped ENNReal FourierTransform

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {m : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem measurable_symbol (m : ℝ) :
    Measurable fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) := by
  fun_prop

/-! ### The spectral measure -/

private theorem spectralPVM_freeHamiltonian (m : ℝ) :
    (freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m) =
      ((Lp.indicatorPVM (volume : Measure E) F).map _ (measurable_symbol m)).conj
        (Lp.fourierTransformₗᵢ E F).symm := by
  have hA : IsSelfAdjoint (Lp.maximalMultiplication (E := F) 2 (volume : Measure E)
      fun ξ ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ)) :=
    Lp.isSelfAdjoint_maximalMultiplication (by fun_prop) (ae_of_all _ fun _ ↦ Complex.conj_ofReal _)
  have hcongr {A B : Lp F 2 (volume : Measure E) →ₗ.[ℂ] Lp F 2 (volume : Measure E)}
      (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (h : A = B) :
      A.spectralPVM hA = B.spectralPVM hB := by
    subst h
    rfl
  rw [← Lp.spectralPVM_maximalMultiplication (measurable_symbol m) hA,
    ← LinearPMap.spectralPVM_conj hA]
  exact hcongr _ _ (freeHamiltonian_def m)

/-- The diagonal measure of the free Hamiltonian at `ψ` is the image of `‖𝓕 ψ‖² dξ` under the
multiplier `ξ ↦ 4π² ‖ξ‖² / (2m)`. -/
theorem spectralPVM_freeHamiltonian_diag (ψ : Lp F 2 (volume : Measure E)) :
    ((freeHamiltonian F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).diag ψ =
      ((volume : Measure E).withDensity fun ξ ↦
        ‖(𝓕 ψ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2).map
          fun ξ ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) := by
  rw [spectralPVM_freeHamiltonian, ProjValMeasure.conj_diag, ProjValMeasure.map_diag,
    Lp.indicatorPVM_diag, LinearIsometryEquiv.symm_symm, Lp.fourierTransformₗᵢ_apply]

/-- On the Fourier side, the spectral projection of the free Hamiltonian for a Borel set `B` is
multiplication by the indicator of the set of the `ξ` with `4π² ‖ξ‖² / (2m) ∈ B`. -/
theorem fourier_spectralPVM_freeHamiltonian_proj {B : Set ℝ} (hB : MeasurableSet B)
    (ψ : Lp F 2 (volume : Measure E)) :
    (𝓕 (((freeHamiltonian F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).proj B hB ψ) :
        Lp F 2 (volume : Measure E)) =ᵐ[volume]
      {ξ | 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) ∈ B}.indicator
        (𝓕 ψ : Lp F 2 (volume : Measure E)) := by
  rw [spectralPVM_freeHamiltonian, ProjValMeasure.conj_proj, ProjValMeasure.map_proj,
    Lp.indicatorPVM_proj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, ← Lp.fourierTransformₗᵢ_apply,
    LinearIsometryEquiv.apply_symm_apply, Lp.fourierTransformₗᵢ_apply]
  exact Lp.indicatorMultiplication_ae _ _

/-! ### Absolute continuity -/

section Nontrivial

variable [Nontrivial E]

/-- For `m ≠ 0` the image of Lebesgue measure under the multiplier `4π² ‖ξ‖² / (2m)` of the free
Hamiltonian is absolutely continuous. -/
private theorem map_symbol_absolutelyContinuous (hm : m ≠ 0) :
    (volume : Measure E).map (fun ξ ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m)) ≪ volume := by
  have hder (ξ : E) : HasFDerivAt (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m))
      ((4 * Real.pi ^ 2 / (2 * m)) • (2 • innerSL ℝ ξ)) ξ := by
    refine ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_mul (4 * Real.pi ^ 2 / (2 * m)))
      |>.congr_of_eventuallyEq (.of_forall fun η ↦ ?_)
    ring
  have h := TauCeti.quasiMeasurePreserving_restrict_of_surjective_fderiv
    (volume : Measure E) (volume : Measure ℝ) (A := {0}ᶜ) (Ω := univ)
    (θ := fun ξ ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m))
    (fun ξ _ ↦ ((contDiff_norm_sq ℝ).contDiffAt.const_smul (4 * Real.pi ^ 2)).div_const _)
    (fun ξ hξ ↦ ?_) (mapsTo_univ _ _)
  · simpa only [Measure.restrict_univ, restrict_compl_singleton] using h.absolutelyContinuous
  · rw [(hder ξ).fderiv]
    refine LinearMap.surjective_iff_ne_zero.2 fun h₀ ↦ ?_
    have := DFunLike.congr_fun h₀ ξ
    have hξ' : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
    simp [hm, hξ', Real.pi_ne_zero] at this

/-- **The free Hamiltonian is purely absolutely continuous**: for `m ≠ 0` and `E ≠ 0`, every vector
is of absolutely continuous type. -/
theorem acSubspace_spectralPVM_freeHamiltonian (hm : m ≠ 0) :
    ((freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).acSubspace
      volume = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun ψ ↦ ProjValMeasure.mem_acSubspace_iff.2 ?_
  rw [spectralPVM_freeHamiltonian_diag]
  exact ((withDensity_absolutelyContinuous _ _).map (measurable_symbol m)).trans
    (map_symbol_absolutelyContinuous hm)

/-- The free Hamiltonian has no pure point part, so it has no eigenvectors. -/
theorem ppSubspace_spectralPVM_freeHamiltonian (hm : m ≠ 0) :
    ((freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).ppSubspace =
      ⊥ := by
  simpa [acSubspace_spectralPVM_freeHamiltonian hm] using
    ProjValMeasure.isOrtho_ppSubspace_acSubspace
      ((freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)) volume

/-- The free Hamiltonian has no singular continuous part. -/
theorem scSubspace_spectralPVM_freeHamiltonian (hm : m ≠ 0) :
    ((freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).scSubspace
      volume = ⊥ := by
  simpa [acSubspace_spectralPVM_freeHamiltonian hm] using
    ProjValMeasure.isOrtho_acSubspace_scSubspace
      ((freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)) volume

/-- The pure point spectrum of the free Hamiltonian is empty. -/
theorem ppSpectrum_spectralPVM_freeHamiltonian (hm : m ≠ 0) :
    ((freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).ppSpectrum =
      ∅ := by
  rw [← ProjValMeasure.spectrumOf_mem_ppSubspace, ppSubspace_spectralPVM_freeHamiltonian hm,
    ProjValMeasure.spectrumOf_eq_empty_iff]
  simp

/-- The singular continuous spectrum of the free Hamiltonian is empty. -/
theorem scSpectrum_spectralPVM_freeHamiltonian (hm : m ≠ 0) :
    ((freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).scSpectrum
      volume = ∅ := by
  rw [← ProjValMeasure.spectrumOf_mem_scSubspace, scSubspace_spectralPVM_freeHamiltonian hm,
    ProjValMeasure.spectrumOf_eq_empty_iff]
  simp

/-- **The absolutely continuous spectrum of the free Hamiltonian is `[0, ∞)`.** -/
theorem acSpectrum_spectralPVM_freeHamiltonian [Nontrivial F] (hm : 0 < m) :
    ((freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).acSpectrum
      volume = Ici 0 := by
  have h := (isSelfAdjoint_freeHamiltonian (E := E) (F := F) m).spectrum_eq_union_spectrum_restrict
    volume
  rw [IsSelfAdjoint.spectrum_restrict_ppSubspace, IsSelfAdjoint.spectrum_restrict_acSubspace,
    IsSelfAdjoint.spectrum_restrict_scSubspace, ppSpectrum_spectralPVM_freeHamiltonian hm.ne',
    scSpectrum_spectralPVM_freeHamiltonian hm.ne', image_empty, empty_union, union_empty,
    spectrum_freeHamiltonian hm] at h
  exact (Complex.ofReal_injective.image_injective h).symm

end Nontrivial

/-- For `E = 0` the free Hamiltonian is zero, so every vector is an eigenvector and of pure point
type: the hypothesis `E ≠ 0` is needed for absolute continuity. -/
theorem ppSubspace_spectralPVM_freeHamiltonian_of_subsingleton [Subsingleton E] (m : ℝ) :
    ((freeHamiltonian (E := E) F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).ppSubspace =
      ⊤ := by
  refine Submodule.eq_top_iff'.2 fun ψ ↦ ?_
  have hgraph : (ψ, (0 : Lp F 2 (volume : Measure E))) ∈ (freeHamiltonian F m).graph := by
    simp [freeHamiltonian_of_subsingleton, LinearPMap.mem_graph_iff]
  obtain ⟨x, hx, hAx⟩ := (LinearPMap.mem_graph_iff _).1 hgraph
  have hx' : (x : Lp F 2 (volume : Measure E)) = ψ := hx
  exact hx' ▸ (isSelfAdjoint_freeHamiltonian m).mem_ppSubspace_of_apply_eq_smul x (r := 0)
    (by simpa using hAx)

end TauCeti
