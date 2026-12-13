/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectrumOf

/-!
# The singular continuous spectrum of a projection-valued measure

Let `P` be a projection-valued measure on a topological measurable space `X`, for instance the
spectral measure of a self-adjoint operator on `ℝ`, and let `ν` be a reference measure, for
instance Lebesgue measure. A vector `f` is of singular continuous type when its diagonal measure
`μ_f = P.diag f` is mutually singular to `ν` and gives zero mass to every singleton. The
*singular continuous spectrum* `σ_sc(P)` is the support of `P` on these vectors: `t ∈ σ_sc(P)`
when every neighbourhood of `t` is charged by `μ_f` for some `f` of singular continuous type. For
the spectral measure of a self-adjoint operator `A` and `ν` Lebesgue measure, this is expected to
be the spectrum of the singular continuous part of `A`; that identification is not proved here.

No separability of the Hilbert space is assumed. The vectors of singular continuous type need not
be the range of a spectral projection, and the definition quantifies over them directly.

## Main results

* `TauCeti.ProjValMeasure.scSpectrum`: the singular continuous spectrum, an instance of
  `TauCeti.ProjValMeasure.spectrumOf`. Its closedness, emptiness criterion and neighbourhood
  basis tests are the general `TauCeti.ProjValMeasure.isClosed_spectrumOf`,
  `TauCeti.ProjValMeasure.spectrumOf_eq_empty_iff`, `Filter.HasBasis.mem_spectrumOf_iff` and
  `TauCeti.ProjValMeasure.mem_spectrumOf_iff_forall_Ioo`.
* `TauCeti.ProjValMeasure.mem_scSpectrum_iff_forall_exists_singularContinuousPart`: with
  measurable singletons, `t ∈ σ_sc(P)` exactly when every neighbourhood of `t` carries mass of the
  singular continuous part `singularContinuousPart μ_f ν` of some diagonal measure.
* `TauCeti.ProjValMeasure.perfect_scSpectrum`: on a hereditarily Lindelöf space, `σ_sc(P)` is
  closed with no isolated points, whatever the reference measure.
* `TauCeti.ProjValMeasure.mem_scSpectrum_iff_exists_mem_support` and
  `TauCeti.ProjValMeasure.mem_scSpectrum_iff_exists_mem_support_singularContinuousPart`: on a
  first countable `T₁` opens-measurable space a single vector witnesses membership, and `σ_sc(P)`
  is the union of the supports of the singular continuous parts of the diagonal measures.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, (3.85).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VII.2.
-/

public section

open MeasureTheory Measure Filter Set Topology

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **singular continuous spectrum** of a projection-valued measure `P` relative to a
reference measure `ν`: the points `t` every neighbourhood of which is charged by the diagonal
measure `P.diag f` of some vector `f` whose diagonal measure is mutually singular to `ν` and gives
zero mass to every singleton. -/
abbrev scSpectrum (P : ProjValMeasure X H) (ν : Measure X) : Set X :=
  P.spectrumOf fun f ↦ P.diag f ⟂ₘ ν ∧ NullSingletonClass (P.diag f)

variable {P : ProjValMeasure X H} {ν : Measure X} {t : X}

/-! ### Singular continuous parts -/

section MeasurableSingletonClass

variable [MeasurableSingletonClass X]

omit [TopologicalSpace X] in
/-- The singular continuous part of a diagonal measure is the diagonal measure of a vector of
singular continuous type. -/
private theorem exists_diag_eq_singularContinuousPart' (f : H) :
    ∃ g : H, (P.diag g ⟂ₘ ν ∧ NullSingletonClass (P.diag g)) ∧
      P.diag g = singularContinuousPart (P.diag f) ν := by
  obtain ⟨g, hg⟩ := P.exists_diag_eq_singularContinuousPart ν f
  exact ⟨g, by rw [hg]; exact ⟨mutuallySingular_singularContinuousPart _ _, inferInstance⟩, hg⟩

/-- With measurable singletons, the support of the singular continuous part of any diagonal
measure lies in the singular continuous spectrum. -/
theorem support_singularContinuousPart_diag_subset_scSpectrum (f : H) :
    (singularContinuousPart (P.diag f) ν).support ⊆ P.scSpectrum ν := by
  obtain ⟨g, hsc, hg⟩ := exists_diag_eq_singularContinuousPart' (P := P) (ν := ν) f
  exact hg ▸ support_diag_subset_spectrumOf hsc

/-- With measurable singletons, a point lies in the singular continuous spectrum exactly when
every neighbourhood of it carries mass of the singular continuous part of some diagonal
measure. -/
theorem mem_scSpectrum_iff_forall_exists_singularContinuousPart :
    t ∈ P.scSpectrum ν ↔ ∀ U ∈ 𝓝 t, ∃ f : H, 0 < singularContinuousPart (P.diag f) ν U := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ mem_spectrumOf_iff.2 fun U hU ↦ ?_⟩
  · obtain ⟨f, hf, hpos⟩ := mem_spectrumOf_iff.1 h U hU
    exact ⟨f, by rwa [singularContinuousPart_eq_self.2 hf]⟩
  · obtain ⟨f, hpos⟩ := h U hU
    obtain ⟨g, hsc, hg⟩ := exists_diag_eq_singularContinuousPart' (P := P) (ν := ν) f
    exact ⟨g, hsc, hg ▸ hpos⟩

end MeasurableSingletonClass

/-! ### Perfectness -/

/-- On a hereditarily Lindelöf space, the singular continuous spectrum is a perfect set: it is
closed and has no isolated points. No assumption on the reference measure is needed. -/
theorem perfect_scSpectrum [HereditarilyLindelofSpace X] : Perfect (P.scSpectrum ν) :=
  perfect_spectrumOf fun _ hf x ↦ hf.2.measure_singleton x

/-! ### A single witnessing vector -/

section SingleVector

variable [OpensMeasurableSpace X] [FirstCountableTopology X] [T1Space X]

/-- On a first countable `T₁` opens-measurable space a single vector witnesses membership in the
singular continuous spectrum: `t ∈ σ_sc(P)` exactly when `t` lies in the support of `P.diag f` for
some `f` whose diagonal measure is mutually singular to `ν` and gives zero mass to every
singleton. -/
theorem mem_scSpectrum_iff_exists_mem_support :
    t ∈ P.scSpectrum ν ↔
      ∃ f : H, (P.diag f ⟂ₘ ν ∧ NullSingletonClass (P.diag f)) ∧ t ∈ (P.diag f).support := by
  refine mem_spectrumOf_iff_exists_mem_support fun g f hg hf ↦
    ⟨(MutuallySingular.sum_left.2 fun n ↦ (hg n).1).mono_ac hf .rfl, ⟨fun x ↦ hf ?_⟩⟩
  exact sum_apply_eq_zero.2 fun n ↦ (hg n).2.measure_singleton x

/-- On a first countable `T₁` opens-measurable space, `t ∈ σ_sc(P)` exactly when `t` lies in the
support of the singular continuous part `singularContinuousPart μ_f ν` of a single diagonal
measure. -/
theorem mem_scSpectrum_iff_exists_mem_support_singularContinuousPart :
    t ∈ P.scSpectrum ν ↔ ∃ f : H, t ∈ (singularContinuousPart (P.diag f) ν).support := by
  refine ⟨fun ht ↦ ?_, fun ⟨f, hf⟩ ↦ support_singularContinuousPart_diag_subset_scSpectrum f hf⟩
  obtain ⟨f, hf, hft⟩ := mem_scSpectrum_iff_exists_mem_support.1 ht
  exact ⟨f, by rwa [singularContinuousPart_eq_self.2 hf]⟩

end SingleVector

end ProjValMeasure
end TauCeti
