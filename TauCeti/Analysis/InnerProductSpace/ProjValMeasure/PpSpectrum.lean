/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralType
public import Mathlib.MeasureTheory.Measure.Support

/-!
# The pure point spectrum of a projection-valued measure

Let `P` be a projection-valued measure on a topological measurable space `X`, for instance the
spectral measure of a self-adjoint operator on `ℝ`. A vector `f` is of pure point type when its
diagonal measure `μ_f = P.diag f` is carried by a countable set. The *pure point spectrum*
`σ_pp(P)` is the support of `P` on these vectors: `t ∈ σ_pp(P)` when every neighbourhood of `t` is
charged by `μ_f` for some `f` of pure point type. For the spectral measure of a self-adjoint
operator `A` this is expected to be the spectrum of the pure point part of `A`; that
identification is not proved here.

When singletons are measurable, `σ_pp(P)` is the closure of the set of points `t` with
`P({t}) ≠ 0`; for the spectral measure of a self-adjoint operator these points are its
eigenvalues, the range of `P({t})` being the eigenspace of `t`. Unlike the absolutely continuous
spectrum, `σ_pp(P)` may have isolated points: for the Dirac measure at a point `t` of `ℝ` it is
`{t}`.

No separability of the Hilbert space is assumed. The vectors of pure point type need not be the
range of a spectral projection, and the definition quantifies over them directly.

## Main results

* `TauCeti.ProjValMeasure.ppSpectrum`: the pure point spectrum.
* `TauCeti.ProjValMeasure.ppSpectrum_eq_closure`: with measurable singletons, `σ_pp(P)` is the
  closure of the set of points `t` with `P({t}) ≠ 0`.
* `TauCeti.ProjValMeasure.isClosed_ppSpectrum`: with measurable singletons, `σ_pp(P)` is closed.
* `TauCeti.ProjValMeasure.ppSpectrum_eq_empty_iff` and
  `TauCeti.ProjValMeasure.ppSpectrum_eq_empty_iff_forall_proj_singleton_eq_zero`: `σ_pp(P)` is
  empty exactly when `0` is the only vector of pure point type, exactly when every `P({t})`
  vanishes.
* `TauCeti.ProjValMeasure.mem_ppSpectrum_iff_forall_exists_atomicPart`: `t ∈ σ_pp(P)` exactly
  when every neighbourhood of `t` carries mass of the atomic part of some diagonal measure.
* `TauCeti.ProjValMeasure.mem_ppSpectrum_iff_exists_mem_support` and
  `TauCeti.ProjValMeasure.mem_ppSpectrum_iff_exists_mem_support_atomicPart`: on a first countable
  space with measurable singletons a single vector witnesses membership, and `σ_pp(P)` is the
  union of the supports of the atomic parts of the diagonal measures.

## Implementation notes

The single-vector characterisation glues countably many vectors, each charging one point. Each
neighbourhood `V_n` in a countable basis at `t` contains a point `d_n` with `P({d_n}) ≠ 0`, and
`TauCeti.ProjValMeasure.exists_diag_absolutelyContinuous_sum_restrict_forall_diag_ne_zero` produces
one vector charging every `{d_n}` whose diagonal measure is carried by the countable set of the
`d_n`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, (3.85).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VII.2.
-/

public section

open MeasureTheory Measure Filter Set Function Topology
open scoped ENNReal

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Points of positive spectral mass -/

section Singleton

variable [MeasurableSingletonClass X] {P : ProjValMeasure X H} {t : X}

/-- A point `t` with `P({t}) ≠ 0` is charged by the diagonal measure of a vector carried by
`{t}`. -/
theorem exists_diag_compl_singleton_eq_zero_and_ne_zero
    (ht : P.proj {t} (measurableSet_singleton t) ≠ 0) :
    ∃ f : H, P.diag f {t}ᶜ = 0 ∧ P.diag f {t} ≠ 0 := by
  obtain ⟨g, hg⟩ : ∃ g : H, P.diag g {t} ≠ 0 := by
    simpa using (P.proj_eq_zero_iff_forall_diag_apply_eq_zero _ _).not.1 ht
  refine ⟨P.proj {t} (measurableSet_singleton t) g, ?_, ?_⟩
  · rw [diag_proj, restrict_apply' (measurableSet_singleton t), compl_inter_self, measure_empty]
  · rwa [diag_proj, restrict_apply' (measurableSet_singleton t), inter_self]

/-- If the atomic part of a diagonal measure charges `U`, then `U` contains a point `s` with
`P({s}) ≠ 0`. -/
theorem exists_mem_proj_singleton_ne_zero_of_atomicPart_ne_zero {f : H} {U : Set X}
    (hU : atomicPart (P.diag f) U ≠ 0) :
    ∃ s ∈ U, P.proj {s} (measurableSet_singleton s) ≠ 0 := by
  rw [atomicPart_def, restrict_apply' (measurableSet_positiveSingletons _)] at hU
  obtain ⟨s, hsU, hs⟩ := nonempty_of_measure_ne_zero hU
  exact ⟨s, hsU, fun h0 ↦ (mem_positiveSingletons_iff _ s).1 hs
    ((P.proj_eq_zero_iff_forall_diag_apply_eq_zero _ _).1 h0 f)⟩

end Singleton

/-! ### The pure point spectrum -/

variable [TopologicalSpace X]

/-- The **pure point spectrum** of a projection-valued measure `P`: the points `t` every
neighbourhood of which is charged by the diagonal measure `P.diag f` of some vector `f` whose
diagonal measure is carried by a countable set. -/
def ppSpectrum (P : ProjValMeasure X H) : Set X :=
  {t | ∀ U ∈ 𝓝 t, ∃ f : H, (∃ S : Set X, S.Countable ∧ P.diag f Sᶜ = 0) ∧ 0 < P.diag f U}

variable {P : ProjValMeasure X H} {t : X}

/-- Unfolding lemma for `TauCeti.ProjValMeasure.ppSpectrum`. -/
theorem mem_ppSpectrum_iff :
    t ∈ P.ppSpectrum ↔
      ∀ U ∈ 𝓝 t, ∃ f : H, (∃ S : Set X, S.Countable ∧ P.diag f Sᶜ = 0) ∧ 0 < P.diag f U :=
  Iff.rfl

/-- Membership in the pure point spectrum can be tested on a basis of neighbourhoods. -/
theorem _root_.Filter.HasBasis.mem_ppSpectrum_iff {ι : Sort*} {p : ι → Prop} {s : ι → Set X}
    (hs : (𝓝 t).HasBasis p s) :
    t ∈ P.ppSpectrum ↔ ∀ i, p i →
      ∃ f : H, (∃ S : Set X, S.Countable ∧ P.diag f Sᶜ = 0) ∧ 0 < P.diag f (s i) := by
  refine ⟨fun h i hi ↦ h _ (hs.mem_of_mem hi), fun h U hU ↦ ?_⟩
  obtain ⟨i, hi, hiU⟩ := hs.mem_iff.1 hU
  obtain ⟨f, hf, hpos⟩ := h i hi
  exact ⟨f, hf, hpos.trans_le (measure_mono hiU)⟩

/-- The support of a diagonal measure carried by a countable set lies in the pure point
spectrum. -/
theorem support_diag_subset_ppSpectrum {f : H} {S : Set X} (hS : S.Countable)
    (hf : P.diag f Sᶜ = 0) : (P.diag f).support ⊆ P.ppSpectrum :=
  fun _ ht U hU ↦ ⟨f, ⟨S, hS, hf⟩, (mem_support_iff_forall _).1 ht U hU⟩

/-! ### The closure characterisation -/

section MeasurableSingletonClass

variable [MeasurableSingletonClass X]

/-- A point `t` with `P({t}) ≠ 0` lies in the pure point spectrum. -/
theorem mem_ppSpectrum_of_proj_singleton_ne_zero
    (ht : P.proj {t} (measurableSet_singleton t) ≠ 0) : t ∈ P.ppSpectrum := by
  obtain ⟨f, hf, hft⟩ := exists_diag_compl_singleton_eq_zero_and_ne_zero ht
  refine support_diag_subset_ppSpectrum (countable_singleton t) hf ?_
  exact (mem_support_iff_forall t).2 fun U hU ↦
    (pos_iff_ne_zero.2 hft).trans_le (measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hU)))

/-- With measurable singletons, the pure point spectrum is the closure of the set of points `t`
with `P({t}) ≠ 0`. -/
theorem ppSpectrum_eq_closure :
    P.ppSpectrum = closure {t | P.proj {t} (measurableSet_singleton t) ≠ 0} := by
  ext t
  rw [mem_closure_iff_nhds]
  refine ⟨fun ht U hU ↦ ?_, fun ht U hU ↦ ?_⟩
  · obtain ⟨f, ⟨S, hS, hf⟩, hpos⟩ := ht U hU
    rw [← atomicPart_eq_self_of_countable hS hf] at hpos
    exact exists_mem_proj_singleton_ne_zero_of_atomicPart_ne_zero hpos.ne'
  · obtain ⟨s, hsU, hs⟩ := ht (interior U) (interior_mem_nhds.2 hU)
    exact mem_ppSpectrum_of_proj_singleton_ne_zero hs U (mem_interior_iff_mem_nhds.1 hsU)

/-- With measurable singletons, the pure point spectrum is closed. -/
theorem isClosed_ppSpectrum (P : ProjValMeasure X H) : IsClosed P.ppSpectrum := by
  rw [ppSpectrum_eq_closure]
  exact isClosed_closure

/-- With measurable singletons, the pure point spectrum is empty exactly when every `P({t})`
vanishes. -/
theorem ppSpectrum_eq_empty_iff_forall_proj_singleton_eq_zero :
    P.ppSpectrum = ∅ ↔ ∀ t : X, P.proj {t} (measurableSet_singleton t) = 0 := by
  rw [ppSpectrum_eq_closure, closure_empty_iff, eq_empty_iff_forall_notMem]
  simp

/-- With measurable singletons, the pure point spectrum is empty exactly when `0` is the only
vector whose diagonal measure is carried by a countable set. -/
theorem ppSpectrum_eq_empty_iff :
    P.ppSpectrum = ∅ ↔ ∀ (f : H) (S : Set X), S.Countable → P.diag f Sᶜ = 0 → f = 0 := by
  rw [ppSpectrum_eq_empty_iff_forall_proj_singleton_eq_zero]
  refine ⟨fun h f S hS hf ↦ ?_, fun h t ↦ ?_⟩
  · by_contra hf0
    have hpos : atomicPart (P.diag f) univ ≠ 0 := by
      simpa [atomicPart_eq_self_of_countable hS hf] using hf0
    obtain ⟨s, -, hs⟩ := exists_mem_proj_singleton_ne_zero_of_atomicPart_ne_zero hpos
    exact hs (h s)
  · by_contra ht
    obtain ⟨f, hf, hft⟩ := exists_diag_compl_singleton_eq_zero_and_ne_zero ht
    exact hft (by simp [h f {t} (countable_singleton t) hf])

/-- With measurable singletons, the support of the atomic part of any diagonal measure lies in the
pure point spectrum. -/
theorem support_atomicPart_diag_subset_ppSpectrum (f : H) :
    (atomicPart (P.diag f)).support ⊆ P.ppSpectrum := by
  intro t ht
  rw [ppSpectrum_eq_closure, mem_closure_iff_nhds]
  exact fun U hU ↦ exists_mem_proj_singleton_ne_zero_of_atomicPart_ne_zero
    ((mem_support_iff_forall t).1 ht U hU).ne'

/-- With measurable singletons, a point lies in the pure point spectrum exactly when every
neighbourhood of it carries mass of the atomic part of some diagonal measure. -/
theorem mem_ppSpectrum_iff_forall_exists_atomicPart :
    t ∈ P.ppSpectrum ↔ ∀ U ∈ 𝓝 t, ∃ f : H, 0 < atomicPart (P.diag f) U := by
  refine ⟨fun ht U hU ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, ⟨S, hS, hf⟩, hpos⟩ := ht U hU
    exact ⟨f, by rwa [atomicPart_eq_self_of_countable hS hf]⟩
  · rw [ppSpectrum_eq_closure, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨f, hf⟩ := h U hU
    exact exists_mem_proj_singleton_ne_zero_of_atomicPart_ne_zero hf.ne'

/-! ### A single witnessing vector -/

/-- On a first countable space with measurable singletons a single vector witnesses membership in
the pure point spectrum: `t ∈ σ_pp(P)` exactly when `t` lies in the support of `P.diag f` for
some `f` whose diagonal measure is carried by a countable set. -/
theorem mem_ppSpectrum_iff_exists_mem_support [FirstCountableTopology X] :
    t ∈ P.ppSpectrum ↔
      ∃ f : H, (∃ S : Set X, S.Countable ∧ P.diag f Sᶜ = 0) ∧ t ∈ (P.diag f).support := by
  refine ⟨fun ht ↦ ?_, fun ⟨f, ⟨S, hS, hf⟩, hft⟩ ↦ support_diag_subset_ppSpectrum hS hf hft⟩
  -- Each set `V n` of a countable basis at `t` contains a point `d n` with `P({d n}) ≠ 0`.
  obtain ⟨V, hV⟩ := (𝓝 t).exists_antitone_basis
  rw [ppSpectrum_eq_closure, mem_closure_iff_nhds] at ht
  choose d hdV hd using fun n ↦ ht (V n) (hV.mem n)
  -- Glue vectors charging the points `d n`; the result is carried by the range of `d`.
  have hg : ∀ x : range d, ∃ g : H, P.diag g {(x : X)} ≠ 0 := fun x ↦ by
    obtain ⟨n, hn⟩ := x.property
    obtain ⟨g, -, hg⟩ := exists_diag_compl_singleton_eq_zero_and_ne_zero (hd n)
    exact ⟨g, hn ▸ hg⟩
  choose g hg using hg
  have := (countable_range d).to_subtype
  have hdisj : Pairwise (Disjoint on fun x : range d ↦ ({(x : X)} : Set X)) :=
    fun x y hxy ↦ disjoint_singleton.2 fun h ↦ hxy (Subtype.ext h)
  obtain ⟨f, hf, hfd⟩ := P.exists_diag_absolutelyContinuous_sum_restrict_forall_diag_ne_zero
    (A := fun x : range d ↦ ({(x : X)} : Set X)) (fun x ↦ measurableSet_singleton (x : X)) hdisj hg
  refine ⟨f, ⟨range d, countable_range d, hf ?_⟩, ?_⟩
  · rw [Measure.sum_apply _ (countable_range d).measurableSet.compl, tsum_eq_zero_iff]
    intro x
    rw [restrict_apply' (measurableSet_singleton _),
      inter_singleton_eq_empty.2 (notMem_compl_iff.2 x.property), measure_empty]
  · refine (hV.toHasBasis.mem_measureSupport).2 fun n _ ↦ ?_
    exact (pos_iff_ne_zero.2 (hfd ⟨d n, mem_range_self n⟩)).trans_le
      (measure_mono (singleton_subset_iff.2 (hdV n)))

/-- On a first countable space with measurable singletons, `t ∈ σ_pp(P)` exactly when `t` lies in
the support of the atomic part of a single diagonal measure. -/
theorem mem_ppSpectrum_iff_exists_mem_support_atomicPart [FirstCountableTopology X] :
    t ∈ P.ppSpectrum ↔ ∃ f : H, t ∈ (atomicPart (P.diag f)).support := by
  refine ⟨fun ht ↦ ?_, fun ⟨f, hf⟩ ↦ support_atomicPart_diag_subset_ppSpectrum f hf⟩
  obtain ⟨f, ⟨S, hS, hf⟩, hft⟩ := mem_ppSpectrum_iff_exists_mem_support.1 ht
  exact ⟨f, by rwa [atomicPart_eq_self_of_countable hS hf]⟩

end MeasurableSingletonClass

/-! ### Spectral measures on the real line -/

section Real

variable {P : ProjValMeasure ℝ H}

/-- On the real line, `t ∈ σ_pp(P)` exactly when for every `ε > 0` the interval
`(t - ε, t + ε)` is charged by a diagonal measure carried by a countable set. -/
theorem mem_ppSpectrum_iff_forall_Ioo {t : ℝ} :
    t ∈ P.ppSpectrum ↔ ∀ ε > 0, ∃ f : H, (∃ S : Set ℝ, S.Countable ∧ P.diag f Sᶜ = 0) ∧
      0 < P.diag f (Ioo (t - ε) (t + ε)) := by
  simpa [Real.ball_eq_Ioo] using Metric.nhds_basis_ball.mem_ppSpectrum_iff (P := P)

end Real

end ProjValMeasure
end TauCeti
