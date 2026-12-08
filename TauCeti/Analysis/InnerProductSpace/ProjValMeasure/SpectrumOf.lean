/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# The spectrum of a projection-valued measure on a class of vectors

Let `P` be a projection-valued measure on a topological measurable space `X` and let `p` be a
property of vectors. The spectrum of `P` on the vectors satisfying `p` is the support of `P` on
these vectors: `t` lies in it when every neighbourhood of `t` is charged by the diagonal measure
`μ_f = P.diag f` of some vector `f` satisfying `p`. The absolutely continuous spectrum
`TauCeti.ProjValMeasure.acSpectrum` and the pure point spectrum
`TauCeti.ProjValMeasure.ppSpectrum` are instances, for `p` the property of being of absolutely
continuous or of pure point type.

## Main results

* `TauCeti.ProjValMeasure.spectrumOf`: the spectrum of `P` on the vectors satisfying `p`.
* `TauCeti.ProjValMeasure.isClosed_spectrumOf`: it is closed.
* `TauCeti.ProjValMeasure.spectrumOf_eq_empty_iff`: on a hereditarily Lindelöf space, it is empty
  exactly when `0` is the only vector satisfying `p`.
* `Filter.HasBasis.mem_spectrumOf_iff` and `TauCeti.ProjValMeasure.mem_spectrumOf_iff_forall_Ioo`:
  membership can be tested on a basis of neighbourhoods, for instance on the intervals
  `(t - ε, t + ε)` on the real line.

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

/-- The spectrum of a projection-valued measure `P` on the vectors satisfying `p`: the points `t`
every neighbourhood of which is charged by the diagonal measure `P.diag f` of some vector `f`
satisfying `p`. -/
def spectrumOf (P : ProjValMeasure X H) (p : H → Prop) : Set X :=
  {t | ∀ U ∈ 𝓝 t, ∃ f : H, p f ∧ 0 < P.diag f U}

variable {P : ProjValMeasure X H} {p : H → Prop} {t : X}

/-- Unfolding lemma for `TauCeti.ProjValMeasure.spectrumOf`. -/
theorem mem_spectrumOf_iff :
    t ∈ P.spectrumOf p ↔ ∀ U ∈ 𝓝 t, ∃ f : H, p f ∧ 0 < P.diag f U :=
  Iff.rfl

/-- Membership in `P.spectrumOf p` can be tested on a basis of neighbourhoods. -/
theorem _root_.Filter.HasBasis.mem_spectrumOf_iff {ι : Sort*} {q : ι → Prop} {s : ι → Set X}
    (hs : (𝓝 t).HasBasis q s) :
    t ∈ P.spectrumOf p ↔ ∀ i, q i → ∃ f : H, p f ∧ 0 < P.diag f (s i) := by
  refine ⟨fun h i hi ↦ h _ (hs.mem_of_mem hi), fun h U hU ↦ ?_⟩
  obtain ⟨i, hi, hiU⟩ := hs.mem_iff.1 hU
  obtain ⟨f, hf, hpos⟩ := h i hi
  exact ⟨f, hf, hpos.trans_le (measure_mono hiU)⟩

/-- The support of the diagonal measure of a vector satisfying `p` lies in `P.spectrumOf p`. -/
theorem support_diag_subset_spectrumOf {f : H} (hf : p f) :
    (P.diag f).support ⊆ P.spectrumOf p :=
  fun _ ht U hU ↦ ⟨f, hf, (mem_support_iff_forall _).1 ht U hU⟩

/-- The spectrum of `P` on the vectors satisfying `p` is closed. -/
theorem isClosed_spectrumOf (P : ProjValMeasure X H) (p : H → Prop) :
    IsClosed (P.spectrumOf p) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht ↦ ?_)
  simp only [mem_compl_iff, mem_spectrumOf_iff, not_forall, not_exists, not_and, not_lt,
    nonpos_iff_eq_zero] at ht
  obtain ⟨U, hU, hU0⟩ := ht
  filter_upwards [eventually_mem_nhds_iff.2 hU] with s hs hsσ
  obtain ⟨f, hf, hpos⟩ := hsσ U hs
  exact hpos.ne' (hU0 f hf)

/-- On a hereditarily Lindelöf space, the spectrum of `P` on the vectors satisfying `p` is empty
exactly when `0` is the only vector satisfying `p`. -/
theorem spectrumOf_eq_empty_iff [HereditarilyLindelofSpace X] :
    P.spectrumOf p = ∅ ↔ ∀ f : H, p f → f = 0 := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_⟩
  · by_contra hf0
    have hdiag : P.diag f ≠ 0 := fun h0 ↦ hf0 <| by
      simpa [h0] using (P.diag_univ f).symm
    obtain ⟨t, ht⟩ := nonempty_support hdiag
    exact (h ▸ support_diag_subset_spectrumOf hf ht : t ∈ (∅ : Set X))
  · obtain ⟨f, hf, hpos⟩ := ht univ univ_mem
    simp [h f hf] at hpos

/-- On the real line, `t ∈ P.spectrumOf p` exactly when for every `ε > 0` the interval
`(t - ε, t + ε)` is charged by the diagonal measure of a vector satisfying `p`. -/
theorem mem_spectrumOf_iff_forall_Ioo {P : ProjValMeasure ℝ H} {t : ℝ} :
    t ∈ P.spectrumOf p ↔ ∀ ε > 0, ∃ f : H, p f ∧ 0 < P.diag f (Ioo (t - ε) (t + ε)) := by
  simpa [Real.ball_eq_Ioo] using Metric.nhds_basis_ball.mem_spectrumOf_iff (P := P) (p := p)

end ProjValMeasure
end TauCeti
