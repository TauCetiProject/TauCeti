/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.ControlMeasure
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralSubspace
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Maximal spectral vectors

Let `P` be a projection-valued measure on a measurable space `X`, for instance the spectral
measure of a self-adjoint operator on `ℝ`. A vector `ψ` is a *maximal spectral vector* of `P` when
the diagonal measure `μ_f = P.diag f` of every vector `f` is absolutely continuous with respect to
`μ_ψ`; equivalently, `μ_ψ` has exactly the null sets of `P`. On a separable Hilbert space such a
vector exists. It need not be cyclic: for the zero operator on `ℂ²` every nonzero vector is
maximal.

A maximal spectral vector computes the three spectral parts of `P` from a single measure. Relative
to a `σ`-finite reference measure `ν`, for instance Lebesgue measure on `ℝ`, the absolutely
continuous, pure point and singular continuous spectra of `P` are the supports of the absolutely
continuous, atomic and singular continuous parts of `μ_ψ`, the last two when singletons are
measurable. If `h` is a version of the density
`μ_ψ.rnDeriv ν`, the first of these is the support of `ν` restricted to `{h ≠ 0}`, the
*essential closure* `{h > 0}^ess` of the set where `h` is positive: the points every
neighbourhood of which meets that set in positive `ν`-measure. The essential closure of a set `N`
is Mathlib's `(ν.restrict N).support`; it is closed (`MeasureTheory.Measure.isClosed_support`),
lies in the closure of `N` (`MeasureTheory.Measure.support_restrict_subset`) and depends only on
`N` up to `ν`-null sets (`MeasureTheory.Measure.restrict_congr_set`).

The component of `ψ` in each spectral type subspace is in turn maximal on that subspace: the
diagonal measure of every vector of that type is absolutely continuous with respect to the
diagonal measure of the component.

## Main definitions

* `TauCeti.ProjValMeasure.IsMaximalSpectralVector`: `μ_f ≪ μ_ψ` for every vector `f`.

## Main results

* `TauCeti.ProjValMeasure.isMaximalSpectralVector_iff_ae_eq`,
  `TauCeti.ProjValMeasure.isMaximalSpectralVector_iff_forall_proj_eq_zero`: `ψ` is maximal exactly
  when `μ_ψ` and `P` have the same null sets.
* `TauCeti.ProjValMeasure.exists_isMaximalSpectralVector`: on a separable Hilbert space a maximal
  spectral vector exists.
* `IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_acSubspace` and its pure
  point and singular continuous analogues, in the namespace `TauCeti.ProjValMeasure`: the
  component of a maximal spectral vector in each type subspace is maximal there.
* `TauCeti.ProjValMeasure.IsMaximalSpectralVector.acSpectrum_eq_support_restrict`: the absolutely
  continuous spectrum is the essential closure of the set where the density of `μ_ψ` is positive;
  `TauCeti.ProjValMeasure.IsMaximalSpectralVector.mem_acSpectrum_iff_forall_Ioo` spells this out
  on the real line with intervals `(t - ε, t + ε)`.
* `TauCeti.ProjValMeasure.IsMaximalSpectralVector.acSpectrum_eq_support_withDensity_rnDeriv`,
  `TauCeti.ProjValMeasure.IsMaximalSpectralVector.ppSpectrum_eq_support_atomicPart`,
  `TauCeti.ProjValMeasure.IsMaximalSpectralVector.scSpectrum_eq_support_singularContinuousPart`:
  the three spectral parts are the supports of the three parts of `μ_ψ`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, (3.79), Lemma 3.15, Lemma 3.16 and (3.85).
-/

public section

open MeasureTheory Measure Filter Set Function Topology
open scoped ENNReal

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A vector `ψ` is a **maximal spectral vector** of a projection-valued measure `P` when the
diagonal measure of every vector is absolutely continuous with respect to the diagonal measure of
`ψ`. For the spectral measure of a self-adjoint operator `A` these are the maximal spectral vectors
of `A`. -/
def IsMaximalSpectralVector (P : ProjValMeasure X H) (ψ : H) : Prop :=
  ∀ f : H, P.diag f ≪ P.diag ψ

variable {P : ProjValMeasure X H} {ψ f : H}

/-- Unfolding lemma for `TauCeti.ProjValMeasure.IsMaximalSpectralVector`. -/
theorem isMaximalSpectralVector_iff :
    P.IsMaximalSpectralVector ψ ↔ ∀ f : H, P.diag f ≪ P.diag ψ :=
  Iff.rfl

/-- The diagonal measure of every vector is absolutely continuous with respect to that of a
maximal spectral vector. -/
theorem IsMaximalSpectralVector.absolutelyContinuous (hψ : P.IsMaximalSpectralVector ψ) (f : H) :
    P.diag f ≪ P.diag ψ :=
  hψ f

/-- A vector is a maximal spectral vector exactly when its diagonal measure has the
almost-everywhere filter of the projection-valued measure. -/
theorem isMaximalSpectralVector_iff_ae_eq :
    P.IsMaximalSpectralVector ψ ↔ MeasureTheory.ae (P.diag ψ) = P.ae := by
  refine ⟨fun hψ ↦ Filter.ext fun s ↦ ?_, fun h f ↦ ?_⟩
  · rw [MeasureTheory.mem_ae_iff, P.mem_ae_iff]
    exact ⟨fun hs f ↦ hψ f hs, fun hs ↦ hs ψ⟩
  · exact ae_le_iff_absolutelyContinuous.1 (h ▸ P.ae_diag_le_ae f)

/-- A vector is a maximal spectral vector exactly when every measurable set that its diagonal
measure does not charge has zero spectral projection. -/
theorem isMaximalSpectralVector_iff_forall_proj_eq_zero :
    P.IsMaximalSpectralVector ψ ↔
      ∀ (B : Set X) (hB : MeasurableSet B), P.diag ψ B = 0 → P.proj B hB = 0 := by
  refine ⟨fun hψ B hB h0 ↦ (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).2 fun f ↦
      hψ f h0, fun h f ↦ AbsolutelyContinuous.mk fun B hB h0 ↦ ?_⟩
  exact (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).1 (h B hB h0) f

/-! ### Existence on separable spaces -/

/-- **Existence of maximal spectral vectors.** A projection-valued measure on a separable Hilbert
space has a maximal spectral vector. -/
theorem exists_isMaximalSpectralVector [TopologicalSpace.SeparableSpace H]
    (P : ProjValMeasure X H) : ∃ ψ : H, P.IsMaximalSpectralVector ψ := by
  -- A finite measure `ν` with the null sets of `P`, and a sequence `u` with dense span.
  obtain ⟨ν, _, hνP⟩ := P.exists_isFiniteMeasure_ae_eq
  set u : ℕ → H := TopologicalSpace.denseSeq H
  have htotal : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.1 <|
      (TopologicalSpace.denseRange_denseSeq H).mono Submodule.subset_span
  have hac : ∀ ξ : H, P.diag ξ ≪ ν := fun ξ ↦
    ae_le_iff_absolutelyContinuous.1 (hνP ▸ P.ae_diag_le_ae ξ)
  have hnull : ∀ C (hC : MeasurableSet C), P.proj C hC = 0 → ν C = 0 := fun C hC h ↦ by
    rw [← MeasureTheory.compl_mem_ae_iff, hνP, ← P.proj_eq_zero_iff_compl_mem_ae C hC]
    exact h
  -- `μ_{u n}` lives on the set `E n` where its density does not vanish; disjointify the `E n`.
  set E : ℕ → Set X := fun n ↦ {x | (P.diag (u n)).rnDeriv ν x ≠ 0}
  have hE : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurable_rnDeriv _ _) (measurableSet_singleton 0).compl
  have hdiag : ∀ n (B : Set X), P.diag (u n) B = 0 ↔ ν (E n ∩ B) = 0 := fun n B ↦ by
    rw [← withDensity_rnDeriv_eq _ _ (hac (u n)),
      withDensity_apply_eq_zero' (measurable_rnDeriv _ _).aemeasurable]
  -- Glue the pieces of the `u n` on the disjointed sets into one vector `ψ`.
  obtain ⟨ψ, -, hψ⟩ := P.exists_mem_topologicalClosure_span_forall_proj_apply_eq_smul
    (MeasurableSet.disjointed hE) (disjoint_disjointed E) u
  refine ⟨ψ, isMaximalSpectralVector_iff_forall_proj_eq_zero.2 fun B hB h0 ↦ ?_⟩
  refine (P.proj_eq_zero_iff_compl_mem_ae B hB).2 ?_
  rw [← hνP, MeasureTheory.compl_mem_ae_iff]
  -- `B` meets each disjointed piece in a `ν`-null set.
  have hpiece : ∀ n, ν (B ∩ disjointed E n) = 0 := fun n ↦ by
    obtain ⟨c, hc, hcn⟩ := hψ n
    have h1 : P.diag (P.proj _ (MeasurableSet.disjointed hE n) ψ) B = 0 := by
      rw [P.diag_proj, restrict_apply hB]
      exact measure_mono_null inter_subset_left h0
    rw [hcn, P.diag_smul, smul_apply, P.diag_proj, restrict_apply hB, smul_eq_mul,
      mul_eq_zero] at h1
    have h2 := (hdiag n _).1 (h1.resolve_left (by simpa using hc))
    refine measure_mono_null (fun x hx ↦ ?_) h2
    exact ⟨disjointed_subset E n hx.2, hx⟩
  -- The complement of the `E n` is null for every `μ_{u n}`, hence for `P` and for `ν`.
  have hrest : ν (⋃ n, E n)ᶜ = 0 := by
    refine hnull _ (MeasurableSet.iUnion hE).compl ?_
    refine (P.proj_eq_zero_iff_forall_diag_apply_eq_zero_of_dense_span u htotal _).2 fun n ↦ ?_
    refine (hdiag n _).2 (measure_mono_null (fun x hx ↦ ?_) measure_empty)
    exact (hx.2 (mem_iUnion.2 ⟨n, hx.1⟩)).elim
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (measure_iUnion_null hpiece) hrest)
  by_cases hxE : x ∈ ⋃ n, E n
  · rw [← iUnion_disjointed, mem_iUnion] at hxE
    obtain ⟨n, hn⟩ := hxE
    exact Or.inl (mem_iUnion.2 ⟨n, hx, hn⟩)
  · exact Or.inr hxE

/-! ### Domination of the parts of the diagonal measures -/

/-- If `ψ` is a maximal spectral vector, the diagonal measure of every vector of pure point type is
absolutely continuous with respect to the atomic part of `μ_ψ`. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_atomicPart [MeasurableSingletonClass X]
    (hψ : P.IsMaximalSpectralVector ψ) {S : Set X} (hS : S.Countable) (hf : P.diag f Sᶜ = 0) :
    P.diag f ≪ atomicPart (P.diag ψ) := by
  refine absolutelyContinuous_of_add_of_mutuallySingular (ν₂ := diffusePart (P.diag ψ)) ?_
    (.of_countable hS hf)
  rw [atomicPart_add_diffusePart]
  exact hψ f

/-- If `ψ` is a maximal spectral vector, the diagonal measure of every vector of singular continuous
type relative to `ν` is absolutely continuous with respect to the singular continuous part of
`μ_ψ`. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_singularContinuousPart
    [MeasurableSingletonClass X] {ν : Measure X} [SigmaFinite ν] (hψ : P.IsMaximalSpectralVector ψ)
    (hf : P.diag f ⟂ₘ ν) [NullSingletonClass (P.diag f)] :
    P.diag f ≪ singularContinuousPart (P.diag ψ) ν := by
  -- First discard the atomic part of `μ_ψ`, then the absolutely continuous part of the rest.
  have hdiff : P.diag f ≪ diffusePart (P.diag ψ) := by
    refine absolutelyContinuous_of_add_of_mutuallySingular (ν₂ := atomicPart (P.diag ψ)) ?_
      (mutuallySingular_atomicPart _ _).symm
    rw [add_comm, atomicPart_add_diffusePart]
    exact hψ f
  refine absolutelyContinuous_of_add_of_mutuallySingular
    (ν₂ := ν.withDensity ((diffusePart (P.diag ψ)).rnDeriv ν)) ?_
    (hf.mono_ac .rfl (withDensity_absolutelyContinuous _ _))
  rwa [singularContinuousPart_def, singularPart_add_rnDeriv]

section Subspace

variable [MeasurableSingletonClass X] {ν : Measure X} [NullSingletonClass ν]

/-- The absolutely continuous component of a maximal spectral vector is maximal on the absolutely
continuous subspace. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_acSubspace
    [SigmaFinite ν] (hψ : P.IsMaximalSpectralVector ψ) (hf : f ∈ P.acSubspace ν) :
    P.diag f ≪ P.diag ((P.acSubspace ν).starProjection ψ) := by
  rw [diag_starProjection_acSubspace]
  exact (hψ f).withDensity_rnDeriv (mem_acSubspace_iff.1 hf)

omit [NullSingletonClass ν] in
/-- The pure point component of a maximal spectral vector is maximal on the pure point
subspace. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_ppSubspace
    (hψ : P.IsMaximalSpectralVector ψ) (hf : f ∈ P.ppSubspace) :
    P.diag f ≪ P.diag (P.ppSubspace.starProjection ψ) := by
  obtain ⟨S, hS, hf⟩ := mem_ppSubspace_iff.1 hf
  rw [diag_starProjection_ppSubspace]
  exact hψ.absolutelyContinuous_atomicPart hS hf

/-- The singular continuous component of a maximal spectral vector is maximal on the singular
continuous subspace. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_scSubspace
    [SigmaFinite ν] (hψ : P.IsMaximalSpectralVector ψ) (hf : f ∈ P.scSubspace ν) :
    P.diag f ≪ P.diag ((P.scSubspace ν).starProjection ψ) := by
  obtain ⟨hf, _⟩ := mem_scSubspace_iff.1 hf
  rw [diag_starProjection_scSubspace]
  exact hψ.absolutelyContinuous_singularContinuousPart hf

end Subspace

/-! ### The spectral parts as supports -/

variable [TopologicalSpace X] {ν : Measure X}

/-- If `ψ` is a maximal spectral vector, the absolutely continuous spectrum is the support of the
absolutely continuous part of `μ_ψ`. -/
theorem IsMaximalSpectralVector.acSpectrum_eq_support_withDensity_rnDeriv [SigmaFinite ν]
    (hψ : P.IsMaximalSpectralVector ψ) :
    P.acSpectrum ν = (ν.withDensity ((P.diag ψ).rnDeriv ν)).support :=
  (spectrumOf_subset_support fun f hf ↦ (hψ f).withDensity_rnDeriv hf).antisymm
    (support_withDensity_rnDeriv_diag_subset_acSpectrum ψ)

/-- **The absolutely continuous spectrum as an essential closure.** If `ψ` is a maximal spectral
vector and `h` is a version of the density `μ_ψ.rnDeriv ν`, the absolutely continuous spectrum is
the essential closure of the set where `h` does not vanish: the support of `ν` restricted to it,
that is, the points every neighbourhood of which meets `{h ≠ 0}` in positive `ν`-measure. -/
theorem IsMaximalSpectralVector.acSpectrum_eq_support_restrict [SigmaFinite ν]
    (hψ : P.IsMaximalSpectralVector ψ) {h : X → ℝ≥0∞} (hh : h =ᵐ[ν] (P.diag ψ).rnDeriv ν) :
    P.acSpectrum ν = (ν.restrict {x | h x ≠ 0}).support := by
  rw [hψ.acSpectrum_eq_support_withDensity_rnDeriv, ← withDensity_congr_ae hh,
    support_withDensity ((measurable_rnDeriv _ _).aemeasurable.congr hh.symm)]

/-- **The absolutely continuous spectrum on the real line.** If `ψ` is a maximal spectral vector
and `h` is a version of the density `μ_ψ.rnDeriv ν`, then `t` lies in the absolutely continuous
spectrum exactly when every interval `(t - ε, t + ε)` meets `{h ≠ 0}` in positive `ν`-measure. -/
theorem IsMaximalSpectralVector.mem_acSpectrum_iff_forall_Ioo {P : ProjValMeasure ℝ H}
    {ν : Measure ℝ} [SigmaFinite ν] (hψ : P.IsMaximalSpectralVector ψ) {h : ℝ → ℝ≥0∞}
    (hh : h =ᵐ[ν] (P.diag ψ).rnDeriv ν) {t : ℝ} :
    t ∈ P.acSpectrum ν ↔ ∀ ε > 0, 0 < ν (Ioo (t - ε) (t + ε) ∩ {x | h x ≠ 0}) := by
  rw [hψ.acSpectrum_eq_support_restrict hh, mem_support_restrict_iff_forall_Ioo]

variable [MeasurableSingletonClass X]

/-- If `ψ` is a maximal spectral vector, the pure point spectrum is the support of the atomic part
of `μ_ψ`. -/
theorem IsMaximalSpectralVector.ppSpectrum_eq_support_atomicPart
    (hψ : P.IsMaximalSpectralVector ψ) : P.ppSpectrum = (atomicPart (P.diag ψ)).support :=
  (spectrumOf_subset_support fun _ ⟨_, hS, hf⟩ ↦ hψ.absolutelyContinuous_atomicPart hS hf).antisymm
    (support_atomicPart_diag_subset_ppSpectrum ψ)

/-- If `ψ` is a maximal spectral vector, the singular continuous spectrum is the support of the
singular continuous part of `μ_ψ`. -/
theorem IsMaximalSpectralVector.scSpectrum_eq_support_singularContinuousPart [SigmaFinite ν]
    (hψ : P.IsMaximalSpectralVector ψ) :
    P.scSpectrum ν = (singularContinuousPart (P.diag ψ) ν).support := by
  refine (spectrumOf_subset_support fun _ ⟨hf, _⟩ ↦ ?_).antisymm
    (support_singularContinuousPart_diag_subset_scSpectrum ψ)
  exact hψ.absolutelyContinuous_singularContinuousPart hf

end ProjValMeasure
end TauCeti
