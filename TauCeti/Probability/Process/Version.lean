/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Sequences
import TauCeti.Probability.Process.Indistinguishable

/-!
# Everywhere-regular measurable versions of stochastic processes

Raw filtrations (`MeasureTheory.Filtration.natural`) and pathwise hitting-time arguments on
incomplete measurable spaces need fixed-time evaluations that are strongly measurable everywhere
and sample paths continuous on every outcome. Over a separable Fréchet–Urysohn time index and
pseudometrizable state space, `TauCeti.Probability.exists_stronglyMeasurable_continuous_indist` and
`TauCeti.Probability.exists_stronglyMeasurable_continuous_eval_eq_indist` construct such
indistinguishable versions (optionally pinning `Y t₀ ω = e₀` everywhere when `X t₀ =ᵐ[P] e₀`).
Consequently (`TauCeti.Probability.aestronglyMeasurable_uncurry_of_ae_continuous`) a process with
almost everywhere strongly measurable fixed-time evaluations and almost surely continuous paths is
jointly almost everywhere strongly measurable in time and outcome, and its random path is almost
everywhere measurable for the product σ-algebra
(`TauCeti.Probability.aemeasurable_pi_of_ae_continuous`).
`TauCeti.Probability.exists_stronglyMeasurable_continuous_mem_indist` keeps all values in a closed
set, for instance the nonnegative reals, and
`TauCeti.Probability.exists_stronglyMeasurable_continuous_mem_eqOn_Iic` does so for a process that
is regular only up to a finite horizon.
`TauCeti.Probability.exists_stronglyMeasurable_eqOn_of_ae_continuousOn` treats a process whose paths
are regular only on a subset of the index space, such as an open set.

On a linear order with a second-countable order topology,
`TauCeti.Probability.exists_stronglyMeasurable_indist_forall_of_ae` treats right-continuous paths,
together with any further path property such as being càdlàg.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti.Probability

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [TopologicalSpace ι] [SeparableSpace ι] [FrechetUrysohnSpace ι]
  [TopologicalSpace E] [PseudoMetrizableSpace E]

private theorem exists_stronglyMeasurable_continuous_indist_aux [Nonempty ι] {X : ι → Ω → E}
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (e₀ : E)
    {q : Ω → Prop} (hq : ∀ᵐ ω ∂P, q ω) :
    ∃ Y : ι → Ω → E, (∀ t, StronglyMeasurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ ω, (q ω ∧ ∀ t, Y t ω = X t ω) ∨ ∀ t, Y t ω = e₀) ∧ Y ≡ᵐ[P] X := by
  classical
  let d : ℕ → ι := denseSeq ι
  have hseq_ex (t : ι) : ∃ k : ℕ → ℕ, Tendsto (fun n ↦ d (k n)) atTop (𝓝 t) := by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq ι t)
    choose k hk using fun n ↦ mem_range.mp (hu_mem n); exact ⟨k, (funext hk).symm ▸ hu_lim⟩
  choose seq hseq using hseq_ex
  let M (k : ℕ) : Ω → E := (hX (d k)).mk (X (d k))
  let G : Set Ω := {ω | Continuous (X · ω) ∧ q ω ∧ ∀ k : ℕ, M k ω = X (d k) ω}
  let N : Set Ω := toMeasurable P Gᶜ
  have hN_null : P N = 0 := by
    rw [measure_toMeasurable, ← mem_ae_iff]
    exact (hc.and (hq.and (ae_all_iff.mpr fun k ↦ (hX (d k)).ae_eq_mk.symm))).mono fun _ ↦ id
  have hωG' {ω : Ω} (hω : ω ∉ N) : ω ∈ G :=
    Classical.not_not.mp fun h ↦ hω (subset_toMeasurable P Gᶜ h)
  let Y (t : ι) (ω : Ω) : E := if ω ∈ N then e₀ else X t ω
  have hY_eq {ω : Ω} (hω : ω ∉ N) (t : ι) : Y t ω = X t ω := ite_eq_right hω
  refine ⟨Y, fun t ↦ ?_, fun ω ↦ if hω : ω ∈ N then by simpa [Y, hω] using continuous_const
      else by simpa only [funext (hY_eq hω)] using (hωG' hω).1,
    fun ω ↦ if hω : ω ∈ N then .inr fun _ ↦ ite_eq_left hω else .inl ⟨(hωG' hω).2.1, hY_eq hω⟩,
    eventually_of_mem (compl_mem_ae_iff.mpr hN_null) fun _ ↦ hY_eq⟩
  refine _root_.stronglyMeasurable_of_tendsto atTop
    (f := fun n ω ↦ if ω ∈ N then e₀ else M (seq t n) ω) (fun n ↦ stronglyMeasurable_const.ite
      (measurableSet_toMeasurable P Gᶜ) (hX (d (seq t n))).stronglyMeasurable_mk)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ N
  · simp only [Y, ite_eq_left hω, tendsto_const_nhds]
  · simp only [Y, ite_eq_right hω]
    simpa only [Function.comp_def, (hωG' hω).2.2] using ((hωG' hω).1.tendsto t).comp (hseq t)

/-- An almost-surely continuous process with almost everywhere strongly measurable fixed-time
evaluations has an indistinguishable version whose fixed-time evaluations are strongly measurable
and whose sample paths are continuous everywhere. -/
theorem exists_stronglyMeasurable_continuous_indist {X : ι → Ω → E}
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∃ Y : ι → Ω → E, (∀ t, StronglyMeasurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧ Y ≡ᵐ[P] X := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨X, isEmptyElim, fun _ ↦ continuous_iff_continuousAt.mpr isEmptyElim, .rfl⟩
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨X, fun _ ↦ .of_subsingleton_cod,
      fun _ ↦ continuous_of_const fun _ _ ↦ Subsingleton.elim _ _, .rfl⟩
  obtain ⟨Y, hYm, hYc, -, hYX⟩ := exists_stronglyMeasurable_continuous_indist_aux hX hc
    (Classical.arbitrary E) (.of_forall fun _ ↦ True.intro)
  exact ⟨Y, hYm, hYc, hYX⟩

/-- An almost-surely continuous process with almost everywhere strongly measurable evaluations
that almost surely takes `e₀` at `t₀` has an indistinguishable version that is strongly measurable
at every time, continuous on every path, and equal to `e₀` at `t₀` on every path. -/
theorem exists_stronglyMeasurable_continuous_eval_eq_indist {X : ι → Ω → E}
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (t₀ : ι) (e₀ : E)
    (h0 : ∀ᵐ ω ∂P, X t₀ ω = e₀) : ∃ Y : ι → Ω → E, (∀ t, StronglyMeasurable (Y t)) ∧
      (∀ ω, Continuous (Y · ω)) ∧ (∀ ω, Y t₀ ω = e₀) ∧ Y ≡ᵐ[P] X := by
  have : Nonempty ι := ⟨t₀⟩
  obtain ⟨Y, hYm, hYc, hYq, hYX⟩ := exists_stronglyMeasurable_continuous_indist_aux hX hc e₀ h0
  exact ⟨Y, hYm, hYc, fun ω ↦ (hYq ω).elim (fun h ↦ (h.2 t₀).trans h.1) (· t₀), hYX⟩

/-- An almost surely continuous process with almost everywhere strongly measurable evaluations that
at each time almost surely lies in a nonempty closed set `K` has an indistinguishable version that
is strongly measurable at every time, continuous on every path, and has all its values in `K`. For
`K = Set.Ici 0` this is a nonnegative version of a nonnegative process. -/
theorem exists_stronglyMeasurable_continuous_mem_indist {X : ι → Ω → E} {K : Set E}
    (hK : IsClosed K) (hne : K.Nonempty) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hXK : ∀ t, ∀ᵐ ω ∂P, X t ω ∈ K) :
    ∃ Y : ι → Ω → E, (∀ t, StronglyMeasurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ t ω, Y t ω ∈ K) ∧ Y ≡ᵐ[P] X := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨X, isEmptyElim, fun _ ↦ continuous_iff_continuousAt.mpr isEmptyElim, isEmptyElim, .rfl⟩
  obtain ⟨e₀, he₀⟩ := hne
  -- the path lies in `K` at the times of a dense sequence, hence at all times
  have hq : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ K := by
    filter_upwards [hc, ae_all_iff.2 fun k ↦ hXK (denseSeq ι k)] with ω h1 h2 t
    exact (hK.preimage h1).closure_subset_iff.2 (range_subset_iff.2 h2) (denseRange_denseSeq ι t)
  obtain ⟨Y, hYm, hYc, hYq, hYX⟩ := exists_stronglyMeasurable_continuous_indist_aux hX hc e₀ hq
  exact ⟨Y, hYm, hYc, fun t ω ↦ (hYq ω).elim (fun h ↦ h.2 t ▸ h.1 t) fun h ↦ (h t).symm ▸ he₀, hYX⟩

/-- A process whose paths are almost surely continuous up to the time `b`, with almost everywhere
strongly measurable evaluations up to `b` that almost surely lie in a nonempty closed set `K`,
agrees up to `b`, almost surely, with a process that is strongly measurable at every time,
continuous on every path, and has all its values in `K`. -/
theorem exists_stronglyMeasurable_continuous_mem_eqOn_Iic [LinearOrder ι] [OrderClosedTopology ι]
    {X : ι → Ω → E} {K : Set E} (hK : IsClosed K) (hne : K.Nonempty) (b : ι)
    (hX : ∀ t ≤ b, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Iic b))
    (hXK : ∀ t ≤ b, ∀ᵐ ω ∂P, X t ω ∈ K) :
    ∃ Y : ι → Ω → E, (∀ t, StronglyMeasurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ t ω, Y t ω ∈ K) ∧ ∀ᵐ ω ∂P, EqOn (Y · ω) (X · ω) (Iic b) := by
  obtain ⟨Y, hYm, hYc, hYK, hYX⟩ := exists_stronglyMeasurable_continuous_mem_indist (P := P)
    (X := fun t ω ↦ X (min t b) ω) hK hne (fun t ↦ hX _ (min_le_right t b))
    (hc.mono fun ω hω ↦ hω.comp_continuous (by fun_prop) fun t ↦ min_le_right t b)
    fun t ↦ hXK _ (min_le_right t b)
  exact ⟨Y, hYm, hYc, hYK, hYX.mono fun ω hω t ht ↦ by
    simpa only [min_eq_left (mem_Iic.1 ht)] using hω t⟩

/-- **Measurable versions of processes with regular paths on a set.** Let `X` have almost everywhere
strongly measurable evaluations and paths almost surely continuous on a set `U` that is a separable
Fréchet–Urysohn space, and let `q` hold almost surely. There is a version `Y` of `X` with strongly
measurable evaluations whose paths almost surely agree with those of `X` on all of `U`. On every
outcome, either `q` holds and the paths of `Y` and `X` agree on `U`, or the path of `Y` is
constantly `e₀` on `U`. So if `q` says that the path of `X` has a property that depends only on its
values on `U` and that the constant path `e₀` also has, such as `ContDiffOn` on `U`, then every path
of `Y` has this property. -/
theorem exists_stronglyMeasurable_eqOn_of_ae_continuousOn {ι : Type*} [TopologicalSpace ι]
    {U : Set ι} [SeparableSpace U] [FrechetUrysohnSpace U] {X : ι → Ω → E}
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, ContinuousOn (X · ω) U) (e₀ : E)
    {q : Ω → Prop} (hq : ∀ᵐ ω ∂P, q ω) :
    ∃ Y : ι → Ω → E, (∀ t, StronglyMeasurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧
      (∀ᵐ ω ∂P, EqOn (Y · ω) (X · ω) U) ∧
      ∀ ω, (q ω ∧ EqOn (Y · ω) (X · ω) U) ∨ ∀ t ∈ U, Y t ω = e₀ := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact ⟨fun t ↦ (hX t).mk, fun t ↦ (hX t).stronglyMeasurable_mk, fun t ↦ (hX t).ae_eq_mk.symm,
      .of_forall fun ω ↦ eqOn_empty _ _, fun ω ↦ .inr fun t ht ↦ ht.elim⟩
  have := hU.to_subtype
  obtain ⟨Z, hZm, -, hZ, hZX⟩ := exists_stronglyMeasurable_continuous_indist_aux
    (X := fun t : U ↦ X t) (fun t ↦ hX t)
    (hc.mono fun ω hω ↦ continuousOn_iff_continuous_domRestrict.1 hω) e₀ hq
  let Y (t : ι) : Ω → E := if ht : t ∈ U then Z ⟨t, ht⟩ else (hX t).mk
  have hYU {t : ι} (ht : t ∈ U) : Y t = Z ⟨t, ht⟩ := dite_eq_left ht
  have hYU' {t : ι} (ht : t ∉ U) : Y t = (hX t).mk := dite_eq_right ht
  have hYX : ∀ᵐ ω ∂P, EqOn (Y · ω) (X · ω) U := hZX.mono fun ω hω t ht ↦ by
    simpa only [hYU ht] using hω ⟨t, ht⟩
  refine ⟨Y, fun t ↦ ?_, fun t ↦ ?_, hYX, fun ω ↦ (hZ ω).imp (fun h ↦ ⟨h.1, fun t ht ↦ ?_⟩)
    fun h t ht ↦ ?_⟩
  · by_cases ht : t ∈ U
    · exact hYU ht ▸ hZm ⟨t, ht⟩
    · exact hYU' ht ▸ (hX t).stronglyMeasurable_mk
  · by_cases ht : t ∈ U
    · exact hYX.mono fun ω hω ↦ hω ht
    · exact hYU' ht ▸ (hX t).ae_eq_mk.symm
  · simpa only [hYU ht] using h.2 ⟨t, ht⟩
  · simpa only [hYU ht] using h ⟨t, ht⟩

/-- An almost surely continuous process with almost everywhere strongly measurable fixed-time
evaluations is jointly almost everywhere strongly measurable in time and outcome, for every measure
on time. -/
theorem aestronglyMeasurable_uncurry_of_ae_continuous {T : Type*} [TopologicalSpace T]
    [MetrizableSpace T] [SecondCountableTopology T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {X : T → Ω → E} (hX : ∀ t, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (μ : Measure T) : AEStronglyMeasurable (Function.uncurry X) (μ.prod P) := by
  obtain ⟨Y, hYm, hYc, hYX⟩ := exists_stronglyMeasurable_continuous_indist hX hc
  exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hYc
    hYm).aestronglyMeasurable.congr (hYX.uncurry_ae_eq_prod μ)

/-- The random path of an almost surely continuous process with almost everywhere strongly
measurable fixed-time evaluations is almost everywhere measurable for the product σ-algebra. -/
theorem aemeasurable_pi_of_ae_continuous [MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E}
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    AEMeasurable (fun ω t ↦ X t ω) P := by
  obtain ⟨Y, hYm, -, hYX⟩ := exists_stronglyMeasurable_continuous_indist hX hc
  exact ⟨fun ω t ↦ Y t ω, measurable_pi_iff.2 fun t ↦ (hYm t).measurable, hYX.symm.ae_eq⟩

end TauCeti.Probability

namespace TauCeti.Probability

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [TopologicalSpace E] [PseudoMetrizableSpace E]

/-- Let `p` be a property of paths which implies right continuity and which some path satisfies,
for instance being càdlàg. A process with almost everywhere strongly measurable values, whose paths
almost surely satisfy `p`, is indistinguishable from a process with strongly measurable values, all
of whose paths satisfy `p`. -/
theorem exists_stronglyMeasurable_indist_forall_of_ae {X : ι → Ω → E} {p : (ι → E) → Prop}
    (hp : ∃ f, p f) (hpr : ∀ f, p f → IsRightContinuous f)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (h : ∀ᵐ ω ∂P, p (X · ω)) :
    ∃ Y : ι → Ω → E, (∀ t, StronglyMeasurable (Y t)) ∧ (∀ ω, p (Y · ω)) ∧ X ≡ᵐ[P] Y := by
  classical
  obtain ⟨f, hf⟩ := hp
  -- Every time is a limit from the right, in the wide sense, of times in the countable set `D`.
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (univ : Set ι)
  -- Replace by `f` the paths outside a measurable event `S` of full measure.
  obtain ⟨S, hS, hS_meas, hS_prop⟩ :=
    (h.and ((ae_ball_iff hDc).2 fun s _ ↦ (hX s).ae_eq_mk)).exists_measurable_mem
  let Y : ι → Ω → E := fun t ↦ S.piecewise (X t) fun _ ↦ f t
  have hYp (ω : Ω) : p (Y · ω) := by
    by_cases hω : ω ∈ S
    · simpa [Y, hω] using (hS_prop ω hω).1
    · simpa [Y, hω] using hf
  refine ⟨Y, fun t ↦ ?_, hYp, ?_⟩
  · obtain ⟨u, hu, hu_lim⟩ := mem_closure_iff_seq_limit.1 (hD t (mem_univ t))
    refine _root_.stronglyMeasurable_of_tendsto atTop (f := fun n ↦ Y (u n)) (fun n ↦ ?_)
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    · have heq : Y (u n) = S.piecewise ((hX (u n)).mk (X (u n))) fun _ ↦ f (u n) := by
        ext ω
        by_cases hω : ω ∈ S
        · simp [Y, hω, (hS_prop ω hω).2 _ (hu n).1]
        · simp [Y, hω]
      exact heq ▸ (hX (u n)).stronglyMeasurable_mk.piecewise hS_meas stronglyMeasurable_const
    · exact (continuousWithinAt_Ioi_iff_Ici.1 (hpr _ (hYp ω) t)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hu_lim, .of_forall fun n ↦ (hu n).2⟩)
  · filter_upwards [hS] with ω hω t
    simp [Y, hω]

end TauCeti.Probability
