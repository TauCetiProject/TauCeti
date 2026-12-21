/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Reducing
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralSubspace
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Eigenbasis

/-!
# Spectral types of a self-adjoint operator

Let `A` be a self-adjoint partial linear map on a complex Hilbert space `H` with spectral measure
`P_A`, and let `ν` be a reference measure on `ℝ`, for instance Lebesgue measure. The pure point,
absolutely continuous and singular continuous subspaces `H_pp`, `H_ac` and `H_sc` of `P_A` reduce
`A`. The spectra of the three reduced restrictions are the pure point, absolutely continuous and
singular continuous spectra of `P_A`; if one of the subspaces is zero, its restriction has empty
spectrum. The spectrum of `A` is the union of the three spectra, which can overlap. If `ν` has no
point masses, a vector lies in the domain of `A` exactly when its three components do, and `A` acts
componentwise.

The Hilbert space need not be separable. The pure point spectrum is closed, so it can be larger
than the set of eigenvalues, and pure point type does not exclude continuous spectrum in the
topological sense: an operator with a Hilbert basis of eigenvectors has `H_pp = H`
(`IsSelfAdjoint.ppSubspace_spectralPVM_eq_top_of_hilbertBasis`), whatever its eigenvalues.

## Main results

* `IsSelfAdjoint.isReducing_ppSubspace`, `IsSelfAdjoint.isReducing_acSubspace`,
  `IsSelfAdjoint.isReducing_scSubspace`: the three subspaces reduce `A`. The reduced restrictions
  are self-adjoint by `LinearPMap.IsReducing.isSelfAdjoint_restrict`.
* `IsSelfAdjoint.spectrum_restrict_ppSubspace`, `IsSelfAdjoint.spectrum_restrict_acSubspace`,
  `IsSelfAdjoint.spectrum_restrict_scSubspace`: the spectra of the reduced restrictions.
* `IsSelfAdjoint.mem_domain_iff_starProjection_mem_domain`,
  `IsSelfAdjoint.apply_eq_add_add_starProjection`: `A` is the direct sum of its three parts.
* `IsSelfAdjoint.spectrum_eq_union_spectrum_restrict`: the spectrum of `A` is the union of the
  spectra of the three parts.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, Theorem 3.17, (3.83) to (3.85) and Lemma 3.19.
-/

public section

open TauCeti MeasureTheory LinearPMap

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-! ### The reducing subspaces -/

/-- The pure point subspace of the spectral measure of a self-adjoint operator reduces it. -/
theorem isReducing_ppSubspace (hA : IsSelfAdjoint A) :
    A.IsReducing (A.spectralPVM hA).ppSubspace :=
  (hA.isReducing_iff_forall_commute_spectralPVM_proj _).2
    (A.spectralPVM hA).commute_proj_starProjection_ppSubspace

/-- The absolutely continuous subspace of the spectral measure of a self-adjoint operator reduces
it. -/
theorem isReducing_acSubspace (hA : IsSelfAdjoint A) (ν : Measure ℝ) :
    A.IsReducing ((A.spectralPVM hA).acSubspace ν) :=
  (hA.isReducing_iff_forall_commute_spectralPVM_proj _).2
    ((A.spectralPVM hA).commute_proj_starProjection_acSubspace ν)

/-- The singular continuous subspace of the spectral measure of a self-adjoint operator reduces
it. -/
theorem isReducing_scSubspace (hA : IsSelfAdjoint A) (ν : Measure ℝ) :
    A.IsReducing ((A.spectralPVM hA).scSubspace ν) :=
  (hA.isReducing_iff_forall_commute_spectralPVM_proj _).2
    ((A.spectralPVM hA).commute_proj_starProjection_scSubspace ν)

/-! ### Spectra of the parts -/

/-- **The pure point spectrum** of a self-adjoint operator is the spectrum of its restriction to
the pure point subspace. -/
theorem spectrum_restrict_ppSubspace (hA : IsSelfAdjoint A) :
    (A.restrict hA.isReducing_ppSubspace.isInvariant.apply_mem).spectrum =
      ((↑) : ℝ → ℂ) '' (A.spectralPVM hA).ppSpectrum := by
  rw [hA.spectrum_restrict_eq_image_spectrumOf hA.isReducing_ppSubspace,
    ProjValMeasure.spectrumOf_mem_ppSubspace]

/-- **The absolutely continuous spectrum** of a self-adjoint operator is the spectrum of its
restriction to the absolutely continuous subspace. -/
theorem spectrum_restrict_acSubspace (hA : IsSelfAdjoint A) (ν : Measure ℝ) :
    (A.restrict (hA.isReducing_acSubspace ν).isInvariant.apply_mem).spectrum =
      ((↑) : ℝ → ℂ) '' (A.spectralPVM hA).acSpectrum ν := by
  rw [hA.spectrum_restrict_eq_image_spectrumOf (hA.isReducing_acSubspace ν),
    ProjValMeasure.spectrumOf_mem_acSubspace]

/-- **The singular continuous spectrum** of a self-adjoint operator is the spectrum of its
restriction to the singular continuous subspace. -/
theorem spectrum_restrict_scSubspace (hA : IsSelfAdjoint A) (ν : Measure ℝ) :
    (A.restrict (hA.isReducing_scSubspace ν).isInvariant.apply_mem).spectrum =
      ((↑) : ℝ → ℂ) '' (A.spectralPVM hA).scSpectrum ν := by
  rw [hA.spectrum_restrict_eq_image_spectrumOf (hA.isReducing_scSubspace ν),
    ProjValMeasure.spectrumOf_mem_scSubspace]

/-- The spectrum of a self-adjoint operator is the support of its spectral measure. -/
theorem spectrum_eq_image_spectrumOf (hA : IsSelfAdjoint A) :
    A.spectrum = ((↑) : ℝ → ℂ) '' (A.spectralPVM hA).spectrumOf fun _ ↦ True := by
  have hreal (t : ℝ) :
      (t : ℂ) ∈ A.spectrum ↔ t ∈ (A.spectralPVM hA).spectrumOf fun _ ↦ True := by
    have h := ProjValMeasure.mem_spectrumOf_mem_iff_forall_Ioo (P := A.spectralPVM hA) (U := ⊤)
      (t := t)
    simp only [Submodule.mem_top, Submodule.starProjection_top, ← ContinuousLinearMap.one_def,
      mul_one] at h
    rw [h, hA.ofReal_mem_spectrum_iff]
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have him : z.im = 0 := hA.spectrum_subset_im_eq_zero hz
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    exact ⟨z.re, (hreal _).1 (hz' ▸ hz), hz'.symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact (hreal t).2 ht

/-! ### The direct sum decomposition of the operator -/

section Decomposition

variable (ν : Measure ℝ) [NullSingletonClass ν]

/-- A vector lies in the domain of a self-adjoint operator exactly when its pure point, absolutely
continuous and singular continuous components do. -/
theorem mem_domain_iff_starProjection_mem_domain (hA : IsSelfAdjoint A) (x : H) :
    x ∈ A.domain ↔ (A.spectralPVM hA).ppSubspace.starProjection x ∈ A.domain ∧
      ((A.spectralPVM hA).acSubspace ν).starProjection x ∈ A.domain ∧
      ((A.spectralPVM hA).scSubspace ν).starProjection x ∈ A.domain := by
  refine ⟨fun hx ↦ ⟨hA.isReducing_ppSubspace.starProjection_mem_domain hx,
    (hA.isReducing_acSubspace ν).starProjection_mem_domain hx,
    (hA.isReducing_scSubspace ν).starProjection_mem_domain hx⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  rw [← (A.spectralPVM hA).starProjection_add_starProjection_add_starProjection ν x]
  exact add_mem (add_mem h1 h2) h3

/-- A self-adjoint operator acts componentwise on the pure point, absolutely continuous and
singular continuous components of a vector of its domain. -/
theorem apply_eq_add_add_starProjection (hA : IsSelfAdjoint A) (x : A.domain) :
    A x = A ⟨_, hA.isReducing_ppSubspace.starProjection_mem_domain x.property⟩ +
      A ⟨_, (hA.isReducing_acSubspace ν).starProjection_mem_domain x.property⟩ +
      A ⟨_, (hA.isReducing_scSubspace ν).starProjection_mem_domain x.property⟩ := by
  rw [← LinearPMap.map_add, ← LinearPMap.map_add]
  exact congrArg A (Subtype.ext
    ((A.spectralPVM hA).starProjection_add_starProjection_add_starProjection ν (x : H)).symm)

end Decomposition

/-- **The spectrum of a self-adjoint operator is the union of the spectra of its pure point,
absolutely continuous and singular continuous parts.** The three spectra can overlap. -/
theorem spectrum_eq_union_spectrum_restrict (hA : IsSelfAdjoint A) (ν : Measure ℝ) :
    A.spectrum =
      (A.restrict hA.isReducing_ppSubspace.isInvariant.apply_mem).spectrum ∪
        (A.restrict (hA.isReducing_acSubspace ν).isInvariant.apply_mem).spectrum ∪
        (A.restrict (hA.isReducing_scSubspace ν).isInvariant.apply_mem).spectrum := by
  rw [hA.spectrum_restrict_ppSubspace, hA.spectrum_restrict_acSubspace,
    hA.spectrum_restrict_scSubspace, ← Set.image_union, ← Set.image_union,
    ← ProjValMeasure.spectrumOf_true_eq_union, hA.spectrum_eq_image_spectrumOf]

/-! ### Operators with a Hilbert basis of eigenvectors -/

/-- An eigenvector of a self-adjoint operator lies in the pure point subspace. -/
theorem mem_ppSubspace_of_apply_eq_smul (hA : IsSelfAdjoint A) (x : A.domain) {r : ℝ}
    (hx : A x = (r : ℂ) • (x : H)) : (x : H) ∈ (A.spectralPVM hA).ppSubspace := by
  refine ProjValMeasure.mem_ppSubspace_iff.2 ⟨{r}, Set.countable_singleton r, ?_⟩
  rw [← ProjValMeasure.proj_apply_eq_self_iff _ (measurableSet_singleton r),
    spectralPVM_proj_apply_of_apply_eq_smul hA _ x hx]
  simp

/-- A self-adjoint operator with a Hilbert basis of eigenvectors has pure point type: its pure
point subspace is the whole space. The eigenvalues may repeat and may accumulate, so its spectrum
can contain points that are not eigenvalues. -/
theorem ppSubspace_spectralPVM_eq_top_of_hilbertBasis (hA : IsSelfAdjoint A) {ι : Type*}
    (b : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : ℂ) • b i) :
    (A.spectralPVM hA).ppSubspace = ⊤ := by
  rw [eq_top_iff, ← b.dense_span]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (A.spectralPVM hA).isClosed_ppSubspace
  rintro _ ⟨i, rfl⟩
  obtain ⟨hi, hAi⟩ := hb i
  exact hA.mem_ppSubspace_of_apply_eq_smul ⟨b i, hi⟩ hAi

end IsSelfAdjoint
