/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectrumParts
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.PpSpectrum
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace
public import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Bounded
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Eigenbasis
import TauCeti.LinearAlgebra.End.Idempotent

/-!
# Eigenvalues and atoms of the spectral measure

Let `A` be a self-adjoint partial linear map on a complex Hilbert space, with spectral measure
`P_A`. A real `t` lies in the spectrum exactly when
`P_A` charges every neighbourhood of `t` (`IsSelfAdjoint.ofReal_mem_spectrum_iff`). This file shows
that the eigenvalues are the atoms of `P_A`: the range of `P_A({t})` is the eigenspace
`ker (A - t I)`, so `t` is an eigenvalue exactly when `P_A({t}) ≠ 0`, and `t` lies in the continuous
spectrum exactly when `P_A({t}) = 0` while `P_A` charges every neighbourhood of `t`.

## Main results

* `IsSelfAdjoint.range_spectralPVM_proj_singleton`: `P_A({t})` projects onto the eigenspace of `t`.
* `IsSelfAdjoint.ofReal_mem_pointSpectrum_iff`, `IsSelfAdjoint.ofReal_mem_continuousSpectrum_iff`:
  the point and continuous spectra in terms of `P_A`.
* `IsSelfAdjoint.ofReal_image_ppSpectrum_eq_closure_pointSpectrum`: the pure point spectrum of
  `P_A` is the closure of the set of eigenvalues.
* `IsSelfAdjoint.range_spectralPVM_proj_eq_pointSpectralSubspace`: if `B` contains only finitely
  many spectral points, `P_A(B)` projects onto the sum of the eigenspaces at the eigenvalues in `B`.
* `IsSelfAdjoint.rank_range_spectralPVM_proj_Iic`: the rank of `P_A((-∞, t])` is that of
  `P_A((-∞, t))` plus the multiplicity of `t`.
* `TauCeti.ProjValMeasure.ofReal_mem_pointSpectrum_spectralIntegral_iff`,
  `TauCeti.ProjValMeasure.ofReal_mem_spectrum_spectralIntegral_iff`: the eigenvalues and the
  spectrum of `∫ f dP` for a real Borel function `f`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Theorem 3.8 and Problem 3.10.
-/

public section

open TauCeti MeasureTheory LinearPMap Set

namespace IsSelfAdjoint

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
  rw [mem_pointSpectrum_iff_exists]
  refine ⟨fun ⟨x, hx, hAx⟩ h0 ↦ hx ?_, fun h ↦ ?_⟩
  · have h := (hA.spectralPVM_proj_singleton_apply_eq_self_iff t x).2
      (mem_ker_subScalar_iff.2 ⟨x.property, hAx⟩)
    rwa [h0, _root_.zero_apply, eq_comm] at h
  · obtain ⟨y, hy⟩ := ContinuousLinearMap.exists_ne_zero h
    obtain ⟨hx, hAx⟩ := mem_ker_subScalar_iff.1
      ((hA.spectralPVM_proj_singleton_apply_eq_self_iff t _).1
        ((A.spectralPVM hA).proj_apply_proj _ _ y))
    exact ⟨⟨_, hx⟩, hy, hAx⟩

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

/-! ### Spectral subspaces and eigenspaces -/

/-- If `B` contains only finitely many points of the spectrum, then the spectral subspace of `B` is
the sum of the eigenspaces of `A` at the eigenvalues in `B`. -/
theorem range_spectralPVM_proj_eq_pointSpectralSubspace (hA : IsSelfAdjoint A) {B : Set ℝ}
    (hB : MeasurableSet B) (hfin : {t ∈ B | (t : ℂ) ∈ A.spectrum}.Finite) :
    ((A.spectralPVM hA).proj B hB).range = A.pointSpectralSubspace B := by
  let P := A.spectralPVM hA
  set F : Set ℝ := {t ∈ B | (t : ℂ) ∈ A.spectrum}
  have hFB : F ⊆ B := fun _ ht ↦ ht.1
  -- On finite sets the spectral subspace is a finite sum of eigenspaces.
  have hle (s : Set ℝ) (hs : s.Finite) :
      (P.proj s hs.measurableSet).range ≤ A.pointSpectralSubspace s := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      rw [(P.proj_eq_zero_iff_range_eq_bot MeasurableSet.empty).1 P.proj_empty]
      exact bot_le
    | @insert a s _ hs ih =>
      refine (P.range_proj_mono (insert_eq a s).subset _
        ((measurableSet_singleton a).union hs.measurableSet)).trans ?_
      rw [P.range_proj_union (measurableSet_singleton a) hs.measurableSet]
      exact sup_le (((hA.range_spectralPVM_proj_singleton a).le.trans
        pointSpectralSubspace_singleton.ge).trans
          (pointSpectralSubspace_mono (singleton_subset_iff.2 (mem_insert a s))))
        (ih.trans (pointSpectralSubspace_mono (subset_insert a s)))
  refine le_antisymm ?_ ?_
  · have hzero : P.proj (B \ F) (hB.diff hfin.measurableSet) = 0 :=
      hA.spectralPVM_proj_eq_zero_of_forall_mem_continuousResolventSet _ fun s hs ↦
        not_not.1 fun h ↦ hs.2 ⟨hs.1, (A.mem_spectrum_iff _).2 h⟩
    refine (P.range_proj_mono (sdiff_union_of_subset hFB).symm.subset hB
      ((hB.diff hfin.measurableSet).union hfin.measurableSet)).trans ?_
    rw [P.range_proj_union (hB.diff hfin.measurableSet) hfin.measurableSet,
      (P.proj_eq_zero_iff_range_eq_bot _).1 hzero, bot_sup_eq]
    exact (hle F hfin).trans (pointSpectralSubspace_mono hFB)
  · rw [pointSpectralSubspace_eq_iSup]
    exact iSup₂_le fun t ht ↦ (hA.range_spectralPVM_proj_singleton t).ge.trans
      (P.range_proj_mono (singleton_subset_iff.2 ht) _ hB)

/-- The rank of `P_A((-∞, t])` is that of `P_A((-∞, t))` plus the multiplicity of `t` as an
eigenvalue, as cardinal numbers. -/
theorem rank_range_spectralPVM_proj_Iic (hA : IsSelfAdjoint A) (t : ℝ) :
    Module.rank ℂ ((A.spectralPVM hA).proj (Iic t) measurableSet_Iic).range =
      Module.rank ℂ ((A.spectralPVM hA).proj (Iio t) measurableSet_Iio).range +
        Module.rank ℂ (A.subScalar (t : ℂ)).ker := by
  let P := A.spectralPVM hA
  have hsup : (P.proj (Iio t) measurableSet_Iio).range ⊔
      (P.proj {t} (measurableSet_singleton t)).range =
        (P.proj (Iic t) measurableSet_Iic).range := by
    rw [← P.range_proj_union measurableSet_Iio (measurableSet_singleton t)]
    exact le_antisymm (P.range_proj_mono (Iio_union_right (a := t)).subset _ _)
      (P.range_proj_mono (Iio_union_right (a := t)).symm.subset _ _)
  have hinf : (P.proj (Iio t) measurableSet_Iio).range ⊓
      (P.proj {t} (measurableSet_singleton t)).range = ⊥ := by
    have h0 := P.proj_mul_eq_zero_of_disjoint measurableSet_Iio (measurableSet_singleton t)
      (disjoint_singleton_right.2 (lt_irrefl t))
    exact (IsIdempotentElem.disjoint_range_of_mul_eq_zero
      (IsIdempotentElem.map (P.proj_idem (Iio t) measurableSet_Iio)
        ContinuousLinearMap.toLinearMapRingHom)
      (congrArg ContinuousLinearMap.toLinearMap h0)).eq_bot
  have h := Submodule.rank_sup_add_rank_inf_eq (P.proj (Iio t) measurableSet_Iio).range
    (P.proj {t} (measurableSet_singleton t)).range
  rw [hinf, rank_bot, add_zero, hsup] at h
  exact h.trans (congrArg (fun V : Submodule ℂ H ↦
    Module.rank ℂ (P.proj (Iio t) measurableSet_Iio).range + Module.rank ℂ V)
      (hA.range_spectralPVM_proj_singleton t))

/-- If `P_A((-∞, t])` has finite rank, then its rank is that of `P_A((-∞, t))` plus the multiplicity
of `t` as an eigenvalue. -/
theorem finrank_range_spectralPVM_proj_Iic (hA : IsSelfAdjoint A) {t : ℝ}
    (hfin : FiniteDimensional ℂ ((A.spectralPVM hA).proj (Iic t) measurableSet_Iic).range) :
    Module.finrank ℂ ((A.spectralPVM hA).proj (Iic t) measurableSet_Iic).range =
      Module.finrank ℂ ((A.spectralPVM hA).proj (Iio t) measurableSet_Iio).range +
        Module.finrank ℂ (A.subScalar (t : ℂ)).ker := by
  have h := hA.rank_range_spectralPVM_proj_Iic t
  have hlt := Module.rank_lt_aleph0_iff.2 hfin
  rw [h, Cardinal.add_lt_aleph0_iff] at hlt
  rw [Module.finrank, h, Cardinal.toNat_add hlt.1 hlt.2, ← Module.finrank, ← Module.finrank]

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
