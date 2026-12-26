/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralSubspace
public import TauCeti.MeasureTheory.Measure.Support.EssentialClosure
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Maximal spectral vectors

A maximal spectral vector of a projection-valued measure is a vector whose diagonal measure
has the same null sets as the entire projection-valued measure. A countable family with dense span
gives such a vector, so one exists on every separable Hilbert space, including the zero space.

The pure point, absolutely continuous and singular continuous components of a maximal spectral
vector dominate the diagonal measures of their respective spectral subspaces.

If a maximal vector's diagonal measure admits a Lebesgue decomposition relative to `ν`, the
absolutely continuous spectrum is the support of the absolutely continuous part of that measure.
Equivalently, it is the essential closure of the positive set of its Radon–Nikodym derivative; on
the real line, `TauCeti.ProjValMeasure.IsMaximalSpectralVector.mem_acSpectrum_iff_forall_Ioo`
spells this out with intervals `(t - ε, t + ε)`. Similarly, the pure point and singular continuous
spectra are the supports of the atomic and singular continuous parts of that measure.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, first edition, AMS, 2009,
  Section 3.3, (3.79), Lemma 3.15, Lemma 3.16 and (3.85).
-/

public section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure X H)

/-- A vector is maximal spectral if every diagonal measure is absolutely continuous with
respect to its diagonal measure. -/
def IsMaximalSpectralVector (ψ : H) : Prop := ∀ f : H, P.diag f ≪ P.diag ψ

/-- The defining domination property of maximal spectral vectors. -/
theorem isMaximalSpectralVector_iff (ψ : H) :
    P.IsMaximalSpectralVector ψ ↔ ∀ f : H, P.diag f ≪ P.diag ψ := Iff.rfl

/-- Maximality is equivalent to the diagonal measure having the same almost-everywhere filter
as the projection-valued measure. -/
theorem isMaximalSpectralVector_iff_ae_diag_eq_ae (ψ : H) :
    P.IsMaximalSpectralVector ψ ↔ MeasureTheory.ae (P.diag ψ) = P.ae := by
  constructor
  · intro h
    refine le_antisymm (P.ae_diag_le_ae ψ) fun s hs ↦ ?_
    exact (P.eventually_ae_iff (· ∈ s)).2 fun f ↦ (h f).ae_le hs
  · intro h f
    exact ((P.ae_diag_le_ae f).trans h.ge).absolutelyContinuous_of_ae

/-- A vector is a maximal spectral vector exactly when every measurable set that its diagonal
measure does not charge has zero spectral projection. -/
theorem isMaximalSpectralVector_iff_forall_proj_eq_zero (ψ : H) :
    P.IsMaximalSpectralVector ψ ↔
      ∀ (B : Set X) (hB : MeasurableSet B), P.diag ψ B = 0 → P.proj B hB = 0 := by
  refine ⟨fun hψ B hB h0 ↦ (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).2 fun f ↦
      hψ f h0, fun h f ↦ AbsolutelyContinuous.mk fun B hB h0 ↦ ?_⟩
  exact (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).1 (h B hB h0) f

/-- A countable densely spanning family of vectors yields a maximal spectral vector. -/
theorem exists_isMaximalSpectralVector_of_dense_span {ι : Type*} [Countable ι] (g : ι → H)
    (htotal : (Submodule.span ℂ (range g)).topologicalClosure = ⊤) :
    ∃ ψ : H, P.IsMaximalSpectralVector ψ := by
  obtain ⟨ψ, hψ⟩ := P.exists_ae_diag_eq_ae_sum g
  exact ⟨ψ, (P.isMaximalSpectralVector_iff_ae_diag_eq_ae ψ).2
    (hψ.trans (P.ae_diag_sum_eq_ae_of_dense_span g htotal))⟩

/-- Every projection-valued measure on a separable Hilbert space has a maximal spectral vector. -/
theorem exists_isMaximalSpectralVector [TopologicalSpace.SeparableSpace H] :
    ∃ ψ : H, P.IsMaximalSpectralVector ψ := by
  let g : ℕ → H := TopologicalSpace.denseSeq H
  have hspan : Dense (Submodule.span ℂ (range g) : Set H) :=
    (TopologicalSpace.denseRange_denseSeq H).mono Submodule.subset_span
  exact P.exists_isMaximalSpectralVector_of_dense_span g
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hspan)

variable {P} {ψ : H}

/-- The diagonal measure of every vector is absolutely continuous with respect to that of a
maximal spectral vector. -/
theorem IsMaximalSpectralVector.absolutelyContinuous (hψ : P.IsMaximalSpectralVector ψ) (f : H) :
    P.diag f ≪ P.diag ψ :=
  hψ f

/-- If a subspace is closed under domination of diagonal measures, the orthogonal projection
of a maximal spectral vector onto it dominates the diagonal measures of every vector in the
subspace. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection
    (hψ : P.IsMaximalSpectralVector ψ) (U : Submodule ℂ H) [U.HasOrthogonalProjection]
    (hU : ∀ {x y : H}, x ∈ U → P.diag y ≪ P.diag x → y ∈ U)
    {x : H} (hx : x ∈ U) : P.diag x ≪ P.diag (U.starProjection ψ) :=
  P.absolutelyContinuous_diag_starProjection (hψ x) U hU hx

variable {ν : Measure X}

/-- The pure point component of a maximal spectral vector dominates the measures of all
pure point vectors. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_ppSubspace
    (hψ : P.IsMaximalSpectralVector ψ) {x : H} (hx : x ∈ P.ppSubspace) :
    P.diag x ≪ P.diag (P.ppSubspace.starProjection ψ) := by
  refine hψ.absolutelyContinuous_diag_starProjection _ (fun hy hzy ↦ ?_) hx
  obtain ⟨S, hS, h⟩ := mem_ppSubspace_iff.1 hy
  exact mem_ppSubspace_iff.2 ⟨S, hS, hzy h⟩

/-- The absolutely continuous component of a maximal spectral vector dominates the measures of
all vectors of absolutely continuous type. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_acSubspace
    (hψ : P.IsMaximalSpectralVector ψ) {x : H} (hx : x ∈ P.acSubspace ν) :
    P.diag x ≪ P.diag ((P.acSubspace ν).starProjection ψ) :=
  hψ.absolutelyContinuous_diag_starProjection _
    (fun hy hzy ↦ mem_acSubspace_iff.2 (hzy.trans (mem_acSubspace_iff.1 hy))) hx

/-- The singular continuous component of a maximal spectral vector dominates the measures of
all vectors of singular continuous type. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_scSubspace
    (hψ : P.IsMaximalSpectralVector ψ) {x : H} (hx : x ∈ P.scSubspace ν) :
    P.diag x ≪ P.diag ((P.scSubspace ν).starProjection ψ) := by
  refine hψ.absolutelyContinuous_diag_starProjection _ (fun hy hzy ↦ ?_) hx
  obtain ⟨hsing, hnull⟩ := mem_scSubspace_iff.1 hy
  let := hnull
  exact mem_scSubspace_iff.2
    ⟨hsing.mono_ac hzy .rfl, NullSingletonClass.of_absolutelyContinuous hzy⟩

/-- The absolutely continuous spectrum is the support of the absolutely continuous part of a
maximal vector's diagonal measure. -/
theorem IsMaximalSpectralVector.acSpectrum_eq_support_withDensity_rnDeriv
    [TopologicalSpace X] [(P.diag ψ).HaveLebesgueDecomposition ν]
    (hψ : P.IsMaximalSpectralVector ψ) :
    P.acSpectrum ν = (ν.withDensity ((P.diag ψ).rnDeriv ν)).support :=
  P.acSpectrum_eq_support_withDensity_rnDeriv fun x _ ↦ hψ x

/-- The absolutely continuous spectrum is the essential closure of the positive set of any
version of the Radon–Nikodym derivative of a maximal spectral vector's diagonal measure. -/
theorem IsMaximalSpectralVector.acSpectrum_eq_essentialClosure
    [TopologicalSpace X] [(P.diag ψ).HaveLebesgueDecomposition ν]
    (hψ : P.IsMaximalSpectralVector ψ) {h : X → ℝ≥0∞}
    (hh : h =ᵐ[ν] (P.diag ψ).rnDeriv ν) :
    P.acSpectrum ν = ν.essentialClosure {x | 0 < h x} :=
  P.acSpectrum_eq_essentialClosure (fun x _ ↦ hψ x) hh

/-- On the real line, if `ψ` is a maximal spectral vector and `h` is a version of the density
`μ_ψ.rnDeriv ν`, then `t` lies in the absolutely continuous spectrum exactly when every interval
`(t - ε, t + ε)` meets the positive set of `h` in positive `ν`-measure. -/
theorem IsMaximalSpectralVector.mem_acSpectrum_iff_forall_Ioo {P : ProjValMeasure ℝ H}
    {ν : Measure ℝ} [(P.diag ψ).HaveLebesgueDecomposition ν]
    (hψ : P.IsMaximalSpectralVector ψ) {h : ℝ → ℝ≥0∞}
    (hh : h =ᵐ[ν] (P.diag ψ).rnDeriv ν) {t : ℝ} :
    t ∈ P.acSpectrum ν ↔ ∀ ε > 0, 0 < ν (Ioo (t - ε) (t + ε) ∩ {x | 0 < h x}) := by
  rw [hψ.acSpectrum_eq_essentialClosure hh, mem_essentialClosure_iff_forall_Ioo]

variable [TopologicalSpace X] [MeasurableSingletonClass X]

/-- If `ψ` is a maximal spectral vector, the pure point spectrum is the support of the atomic part
of `μ_ψ`. -/
theorem IsMaximalSpectralVector.ppSpectrum_eq_support_atomicPart
    (hψ : P.IsMaximalSpectralVector ψ) : P.ppSpectrum = (atomicPart (P.diag ψ)).support :=
  (spectrumOf_subset_support fun f ⟨_, hS, hf⟩ ↦ (hψ f).atomicPart hS hf).antisymm
    (support_atomicPart_diag_subset_ppSpectrum ψ)

/-- If `ψ` is a maximal spectral vector, the singular continuous spectrum is the support of the
singular continuous part of `μ_ψ`. -/
theorem IsMaximalSpectralVector.scSpectrum_eq_support_singularContinuousPart [SigmaFinite ν]
    (hψ : P.IsMaximalSpectralVector ψ) :
    P.scSpectrum ν = (singularContinuousPart (P.diag ψ) ν).support := by
  refine (spectrumOf_subset_support fun f ⟨hf, _⟩ ↦ ?_).antisymm
    (support_singularContinuousPart_diag_subset_scSpectrum ψ)
  exact (hψ f).singularContinuousPart hf

end TauCeti.ProjValMeasure
