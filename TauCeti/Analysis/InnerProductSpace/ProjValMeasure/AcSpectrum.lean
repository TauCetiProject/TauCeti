/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectrumOf
public import TauCeti.MeasureTheory.Measure.Support.EssentialClosure

/-!
# The absolutely continuous spectrum of a projection-valued measure

Let `P` be a projection-valued measure on a topological measurable space `X`, for instance the
spectral measure of a self-adjoint operator on `ℝ`, and let `ν` be a reference measure, for
instance Lebesgue measure. A vector `f` is of absolutely continuous type when its diagonal
measure `μ_f = P.diag f` is absolutely continuous with respect to `ν`. The *absolutely continuous
spectrum* `σ_ac(P)` is the support of `P` on these vectors: `t ∈ σ_ac(P)` when every neighbourhood
of `t` is charged by `μ_f` for some `f` of absolutely continuous type. For the spectral measure of
a self-adjoint operator `A` and `ν` Lebesgue measure, this is the spectrum of the absolutely
continuous part of `A` (`IsSelfAdjoint.spectrum_restrict_acSubspace`).

The definition and the neighbourhood criteria apply on arbitrary Hilbert spaces, without a
dominating vector. The definition quantifies directly over vectors of absolutely continuous type.

## Main results

* `TauCeti.ProjValMeasure.acSpectrum`: the absolutely continuous spectrum, an instance of
  `TauCeti.ProjValMeasure.spectrumOf`. Its closedness, emptiness criterion and neighbourhood
  basis tests are the general `TauCeti.ProjValMeasure.isClosed_spectrumOf`,
  `TauCeti.ProjValMeasure.spectrumOf_eq_empty_iff`, `Filter.HasBasis.mem_spectrumOf_iff` and
  `TauCeti.ProjValMeasure.mem_spectrumOf_iff_forall_Ioo`.
* `TauCeti.ProjValMeasure.acSpectrum_eq_support_withDensity_rnDeriv` and
  `TauCeti.ProjValMeasure.acSpectrum_eq_essentialClosure`: if a vector's diagonal measure
  dominates all absolutely continuous diagonal measures and admits a Lebesgue decomposition
  relative to `ν`, then `σ_ac(P)` is the support of its absolutely continuous part. Equivalently,
  it is the essential closure of the positive set of any version of its Radon–Nikodym derivative.
* `TauCeti.ProjValMeasure.mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv`: for `σ`-finite
  `ν`, `t ∈ σ_ac(P)` exactly when every neighbourhood of `t` carries absolutely continuous mass
  `ν.withDensity (μ_f.rnDeriv ν)` of some vector `f`.
* `TauCeti.ProjValMeasure.mem_acSpectrum_iff_exists_mem_support` and
  `TauCeti.ProjValMeasure.mem_acSpectrum_iff_exists_mem_support_withDensity_rnDeriv`: on a first
  countable `T₁` opens-measurable space a single vector witnesses membership; if moreover `ν` is
  `σ`-finite, `σ_ac(P)` is the union of the supports of the absolutely continuous parts of the
  diagonal measures.
* `TauCeti.ProjValMeasure.perfect_acSpectrum`: on a hereditarily Lindelöf space, if `ν` has zero
  singleton masses, `σ_ac(P)` is closed with no isolated points.
* `TauCeti.ProjValMeasure.subset_acSpectrum_iff_of_isOpen`,
  `TauCeti.ProjValMeasure.disjoint_acSpectrum_iff_of_isOpen` and
  `TauCeti.ProjValMeasure.Icc_subset_acSpectrum_iff`: for `σ`-finite `ν`, criteria for an open
  set or a closed interval to lie in, or (on a hereditarily Lindelöf space) to avoid, `σ_ac(P)`
  in terms of the absolutely continuous parts of the diagonal measures.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, Lemma 3.15 and (3.85).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VII.2.
-/

public section

open MeasureTheory Measure Filter Set Function Topology
open scoped ENNReal

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **absolutely continuous spectrum** of a projection-valued measure `P` relative to a
reference measure `ν`: the points `t` every neighbourhood of which is charged by the diagonal
measure `P.diag f` of some vector `f` whose diagonal measure is absolutely continuous with
respect to `ν`. -/
abbrev acSpectrum (P : ProjValMeasure X H) (ν : Measure X) : Set X :=
  P.spectrumOf fun f ↦ P.diag f ≪ ν

variable {P : ProjValMeasure X H} {ν : Measure X} {t : X}

/-! ### Absolutely continuous parts -/

/-- The support of the absolutely continuous part of any diagonal measure lies in the absolutely
continuous spectrum. -/
theorem support_withDensity_rnDeriv_diag_subset_acSpectrum (f : H) :
    (ν.withDensity ((P.diag f).rnDeriv ν)).support ⊆ P.acSpectrum ν := by
  obtain ⟨g, hg⟩ := P.exists_diag_eq_withDensity_rnDeriv ν f
  rw [← hg]
  exact support_diag_subset_spectrumOf (hg ▸ withDensity_absolutelyContinuous _ _)

/-- If a vector's diagonal measure dominates every absolutely continuous diagonal measure,
the support of its absolutely continuous part is the absolutely continuous spectrum. -/
theorem acSpectrum_eq_support_withDensity_rnDeriv (P : ProjValMeasure X H) {ψ : H}
    [(P.diag ψ).HaveLebesgueDecomposition ν]
    (hψ : ∀ x, P.diag x ≪ ν → P.diag x ≪ P.diag ψ) :
    P.acSpectrum ν = (ν.withDensity ((P.diag ψ).rnDeriv ν)).support := by
  refine subset_antisymm (fun t ht ↦ ?_) (support_withDensity_rnDeriv_diag_subset_acSpectrum ψ)
  refine (mem_support_iff_forall _).2 fun U hU ↦ ?_
  obtain ⟨x, hx, hpos⟩ := mem_spectrumOf_iff.1 ht U hU
  exact ((hψ x hx).withDensity_rnDeriv hx).pos_mono hpos

/-- If a vector's diagonal measure dominates every absolutely continuous diagonal measure,
the absolutely continuous spectrum is the essential closure of the positive set of any version
of the Radon–Nikodym derivative of its diagonal measure. -/
theorem acSpectrum_eq_essentialClosure (P : ProjValMeasure X H) {ψ : H}
    [(P.diag ψ).HaveLebesgueDecomposition ν]
    (hψ : ∀ x, P.diag x ≪ ν → P.diag x ≪ P.diag ψ) {h : X → ℝ≥0∞}
    (hh : h =ᵐ[ν] (P.diag ψ).rnDeriv ν) :
    P.acSpectrum ν = ν.essentialClosure {x | 0 < h x} := by
  rw [P.acSpectrum_eq_support_withDensity_rnDeriv hψ, ← withDensity_congr_ae hh]
  exact support_withDensity_eq_essentialClosure
    ((measurable_rnDeriv _ _).aemeasurable.congr hh.symm)

/-- For `σ`-finite `ν`, a point lies in the absolutely continuous spectrum exactly when every
neighbourhood of it carries absolutely continuous mass of some diagonal measure. -/
theorem mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv [SigmaFinite ν] :
    t ∈ P.acSpectrum ν ↔
      ∀ U ∈ 𝓝 t, ∃ f : H, 0 < ν.withDensity ((P.diag f).rnDeriv ν) U := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ mem_spectrumOf_iff.2 fun U hU ↦ ?_⟩
  · obtain ⟨f, hf, hpos⟩ := mem_spectrumOf_iff.1 h U hU
    exact ⟨f, by rwa [Measure.withDensity_rnDeriv_eq _ _ hf]⟩
  · obtain ⟨f, hpos⟩ := h U hU
    obtain ⟨g, hg⟩ := P.exists_diag_eq_withDensity_rnDeriv ν f
    exact ⟨g, hg ▸ withDensity_absolutelyContinuous _ _, hg ▸ hpos⟩

/-! ### Perfectness and interval criteria -/

/-- On a hereditarily Lindelöf space, if the reference measure has zero singleton masses, the
absolutely continuous spectrum is a perfect set: it is closed and has no isolated points. -/
theorem perfect_acSpectrum [HereditarilyLindelofSpace X] [NullSingletonClass ν] :
    Perfect (P.acSpectrum ν) :=
  perfect_spectrumOf fun _ hf x ↦ hf (measure_singleton x)

/-- For `σ`-finite `ν`, an open set lies in the absolutely continuous spectrum exactly when each
of its nonempty open subsets carries absolutely continuous mass of some diagonal measure. -/
theorem subset_acSpectrum_iff_of_isOpen [SigmaFinite ν] {U : Set X} (hU : IsOpen U) :
    U ⊆ P.acSpectrum ν ↔ ∀ J : Set X, IsOpen J → J.Nonempty → J ⊆ U →
      ∃ f : H, 0 < ν.withDensity ((P.diag f).rnDeriv ν) J := by
  refine ⟨fun h J hJ ⟨s, hs⟩ hJU ↦ ?_, fun h t htU ↦ ?_⟩
  · exact mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv.1 (h (hJU hs)) J (hJ.mem_nhds hs)
  · refine mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv.2 fun W hW ↦ ?_
    obtain ⟨f, hf⟩ := h (interior W ∩ U) (isOpen_interior.inter hU)
      ⟨t, mem_interior_iff_mem_nhds.2 hW, htU⟩ inter_subset_right
    exact ⟨f, hf.trans_le (measure_mono (inter_subset_left.trans interior_subset))⟩

/-- On a hereditarily Lindelöf space, for `σ`-finite `ν`, an open set avoids the absolutely
continuous spectrum exactly when it carries no absolutely continuous mass of any diagonal
measure. -/
theorem disjoint_acSpectrum_iff_of_isOpen [HereditarilyLindelofSpace X] [SigmaFinite ν]
    {U : Set X} (hU : IsOpen U) :
    Disjoint (P.acSpectrum ν) U ↔ ∀ f : H, ν.withDensity ((P.diag f).rnDeriv ν) U = 0 := by
  refine ⟨fun h f ↦ ?_, fun h ↦ disjoint_left.2 fun t ht htU ↦ ?_⟩
  · by_contra hf
    obtain ⟨y, hyU, hy⟩ := nonempty_inter_support_of_pos (pos_iff_ne_zero.2 hf)
    exact disjoint_left.1 h (support_withDensity_rnDeriv_diag_subset_acSpectrum f hy) hyU
  · obtain ⟨f, hf⟩ :=
      mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv.1 ht U (hU.mem_nhds htU)
    exact hf.ne' (h f)

/-! ### A single witnessing vector -/

section SingleVector

variable [OpensMeasurableSpace X]

/-- On a first countable `T₁` opens-measurable space a single vector witnesses membership in the
absolutely continuous spectrum: `t ∈ σ_ac(P)` exactly when `t` lies in the support of
`P.diag f` for some `f` whose diagonal measure is absolutely continuous. -/
theorem mem_acSpectrum_iff_exists_mem_support [FirstCountableTopology X] [T1Space X] :
    t ∈ P.acSpectrum ν ↔ ∃ f : H, P.diag f ≪ ν ∧ t ∈ (P.diag f).support :=
  mem_spectrumOf_iff_exists_mem_support fun _ _ hg hf ↦ hf.trans (absolutelyContinuous_sum_left hg)

/-- On a first countable `T₁` opens-measurable space, for `σ`-finite `ν`, `t ∈ σ_ac(P)` exactly
when `t` lies in the support of the absolutely continuous part `ν.withDensity (μ_f.rnDeriv ν)` of
a single diagonal measure. -/
theorem mem_acSpectrum_iff_exists_mem_support_withDensity_rnDeriv [FirstCountableTopology X]
    [T1Space X] [SigmaFinite ν] :
    t ∈ P.acSpectrum ν ↔ ∃ f : H, t ∈ (ν.withDensity ((P.diag f).rnDeriv ν)).support := by
  refine ⟨fun ht ↦ ?_, fun ⟨f, hf⟩ ↦ support_withDensity_rnDeriv_diag_subset_acSpectrum f hf⟩
  obtain ⟨f, hf, hft⟩ := mem_acSpectrum_iff_exists_mem_support.1 ht
  exact ⟨f, by rwa [Measure.withDensity_rnDeriv_eq _ _ hf]⟩

end SingleVector

/-! ### Spectral measures on the real line -/

section Real

variable {P : ProjValMeasure ℝ H} {ν : Measure ℝ}

/-- The interval criterion: for `σ`-finite `ν` and `a < b`, the closed interval `[a, b]` lies in
the absolutely continuous spectrum exactly when every nonempty open subset of `(a, b)` carries
absolutely continuous mass of some diagonal measure. -/
theorem Icc_subset_acSpectrum_iff [SigmaFinite ν] {a b : ℝ} (hab : a < b) :
    Icc a b ⊆ P.acSpectrum ν ↔ ∀ J : Set ℝ, IsOpen J → J.Nonempty → J ⊆ Ioo a b →
      ∃ f : H, 0 < ν.withDensity ((P.diag f).rnDeriv ν) J := by
  rw [← subset_acSpectrum_iff_of_isOpen isOpen_Ioo, ← closure_Ioo hab.ne,
    (isClosed_spectrumOf P _).closure_subset_iff]

end Real

end ProjValMeasure
end TauCeti
