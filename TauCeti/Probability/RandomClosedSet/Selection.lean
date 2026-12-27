/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomClosedSet.Operations
public import TauCeti.Probability.RandomClosedSet.SelectionExpectation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Measurable selections of random closed sets

Let `Z : Ω → Closeds X` be a random closed set, a map measurable for the Fell σ-algebra
`TauCeti.fellMeasurableSpace` (used here as a local instance), in a locally compact,
second-countable Hausdorff space `X`. Such a space is Polish, and the Fell σ-algebra is generated
by the events of hitting open sets, so the Kuratowski–Ryll-Nardzewski theorem
`TauCeti.exists_measurable_forall_mem` applies to `Z`:

* there is a measurable map `ξ` with `ξ ω ∈ Z ω` whenever `Z ω` is nonempty
  (`TauCeti.RandomClosedSet.exists_measurable_mem_of_nonempty`);
* there is a *Castaing representation*: a sequence of measurable maps `ξ n` whose values are dense
  in `Z ω` whenever `Z ω` is nonempty
  (`TauCeti.RandomClosedSet.exists_measurable_closure_range_eq`). The `n`-th map selects from the
  closure of the trace of `Z` on the `n`-th set of a countable basis, when that trace is nonempty.

In a normed group, the **fundamental selection theorem** follows: an almost surely nonempty,
integrably bounded random closed set has a measurable integrable selection
(`MeasureTheory.Measure.exists_measurable_mem_integrableSelections`), so its selection expectation
is nonempty.

In a proper real inner product space, the support function `h_{Z ω}(u)` of a random closed set is
measurable in `ω`, and integrable when `Z` is integrably bounded. Choosing from a Castaing
representation, measurably in `ω`, a point of `Z ω` whose inner product with `u` comes close to
`h_{Z ω}(u)` gives integrable selections whose means approach the mean support function in
direction `u`. Together with the inequality
`MeasureTheory.Measure.realSupportFunction_selectionExpectation_le`, this shows that the support
function of the selection expectation is the mean support function,
`h_{E Z}(u) = E h_Z(u)`.

## Main results

* `TauCeti.RandomClosedSet.exists_measurable_mem_of_nonempty`: measurable selections.
* `TauCeti.RandomClosedSet.exists_measurable_closure_range_eq`: the Castaing representation.
* `MeasureTheory.Measure.exists_measurable_mem_integrableSelections`: the fundamental selection
  theorem.
* `TauCeti.RandomClosedSet.measurable_realSupportFunction` and
  `TauCeti.RandomClosedSet.integrable_realSupportFunction`: the support function in a fixed
  direction is measurable, and integrable for an integrably bounded random closed set.
* `MeasureTheory.Measure.realSupportFunction_selectionExpectation`: `h_{E Z}(u) = E h_Z(u)`.
* `MeasureTheory.Measure.selectionExpectation_spec`: the selection expectation of an almost surely
  nonempty, integrably bounded random closed set is nonempty and compact, and its support function
  is the integrable mean support function.

## References

* I. Molchanov, *Theory of Random Sets*, 2nd ed., Springer, Probability Theory and Stochastic
  Modelling 87, 2017, Theorem 1.4.1, p. 77, and Theorem 2.1.35, p. 247.
* C. Castaing and M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in
  Mathematics 580, Springer, 1977, Chapter III.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {Ω : Type*} [MeasurableSpace Ω]

section Topological

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  {Z : Ω → Closeds X}

/-- In a locally compact, second-countable space, a random closed set is nonempty on a
measurable event. -/
theorem measurableSet_setOf_nonempty (hZ : Measurable Z) :
    MeasurableSet {ω | (Z ω : Set X).Nonempty} := by
  simpa only [preimage_ofPred_eq, inter_univ] using
    hZ (measurableSet_fell_setOf_inter_nonempty (X := X) isOpen_univ)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **Measurable selections of random closed sets.** In a nonempty, locally compact,
second-countable Hausdorff space, a random closed set `Z` has a measurable selection `ξ`:
`ξ ω ∈ Z ω` whenever `Z ω` is nonempty. -/
theorem exists_measurable_mem_of_nonempty [Nonempty X] (hZ : Measurable Z) :
    ∃ ξ : Ω → X, Measurable ξ ∧ ∀ ω, (Z ω : Set X).Nonempty → ξ ω ∈ Z ω := by
  classical
  have := polishSpace_of_weaklyLocallyCompactSpace X
  -- Replace the empty values by `univ` and apply the Kuratowski–Ryll-Nardzewski theorem.
  have hM (U : Set X) (hU : IsOpen U) : MeasurableSet
      {ω | ((if (Z ω : Set X).Nonempty then (Z ω : Set X) else univ) ∩ U).Nonempty} := by
    have : {ω | ((if (Z ω : Set X).Nonempty then (Z ω : Set X) else univ) ∩ U).Nonempty} =
        {ω | ((Z ω : Set X) ∩ U).Nonempty} ∪ {ω | (Z ω : Set X).Nonempty}ᶜ ∩ {_ω | U.Nonempty} := by
      ext ω
      by_cases h : (Z ω : Set X).Nonempty
      · simp [h]
      · simp [not_nonempty_iff_eq_empty.1 h]
    rw [this]
    exact (hZ (measurableSet_fell_setOf_inter_nonempty hU)).union
      ((measurableSet_setOf_nonempty hZ).compl.inter (MeasurableSet.const _))
  obtain ⟨ξ, hξ, hξZ⟩ := exists_measurable_forall_mem
    (M := fun ω ↦ if (Z ω : Set X).Nonempty then (Z ω : Set X) else univ)
    (fun ω ↦ by split_ifs; exacts [(Z ω).isClosed, isClosed_univ])
    (fun ω ↦ by split_ifs with h; exacts [h, univ_nonempty]) hM
  exact ⟨ξ, hξ, fun ω hω ↦ by simpa only [hω, ↓reduceIte, SetLike.mem_coe] using hξZ ω⟩

/-- **Castaing representation of a random closed set.** In a nonempty, locally compact,
second-countable Hausdorff space, a random closed set `Z` is the closure of the values of a
sequence of measurable maps: `Z ω = cl {ξ n ω | n}` whenever `Z ω` is nonempty. -/
theorem exists_measurable_closure_range_eq [Nonempty X] (hZ : Measurable Z) :
    ∃ ξ : ℕ → Ω → X, (∀ n, Measurable (ξ n)) ∧
      ∀ ω, (Z ω : Set X).Nonempty → closure (range fun n ↦ ξ n ω) = Z ω := by
  classical
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  have hBne : B.Nonempty := by
    obtain ⟨b, hb, -⟩ := hB.exists_subset_of_mem_open (mem_univ (Classical.arbitrary X)) isOpen_univ
    exact ⟨b, hb⟩
  obtain ⟨b, rfl⟩ := hBc.exists_eq_range hBne
  -- The `n`-th map selects from the closure of the trace of `Z` on `b n`, when it is nonempty.
  set Y : ℕ → Ω → Closeds X := fun n ω ↦
    if ((Z ω : Set X) ∩ b n).Nonempty then Closeds.closure ((Z ω : Set X) ∩ b n) else Z ω
  have hY (n : ℕ) : Measurable (Y n) :=
    Measurable.ite (hZ (measurableSet_fell_setOf_inter_nonempty (hB.isOpen ⟨n, rfl⟩)))
      ((measurable_fell_closure_inter_of_isOpen (hB.isOpen ⟨n, rfl⟩)).comp hZ) hZ
  have hYZ (n : ℕ) (ω : Ω) : (Y n ω : Set X) ⊆ Z ω := by
    by_cases h : ((Z ω : Set X) ∩ b n).Nonempty
    · simpa only [Y, h, ↓reduceIte, Closeds.coe_closure] using
        closure_minimal inter_subset_left (Z ω).isClosed
    · simp only [Y, h, ↓reduceIte, subset_rfl]
  have hYne (n : ℕ) (ω : Ω) (hω : (Z ω : Set X).Nonempty) : (Y n ω : Set X).Nonempty := by
    by_cases h : ((Z ω : Set X) ∩ b n).Nonempty
    · simpa only [Y, h, ↓reduceIte, Closeds.coe_closure] using h.closure
    · simpa only [Y, h, ↓reduceIte] using hω
  choose ξ hξm hξ using fun n ↦ exists_measurable_mem_of_nonempty (hY n)
  refine ⟨ξ, hξm, fun ω hω ↦ (closure_minimal (range_subset_iff.2 fun n ↦
    hYZ n ω (hξ n ω (hYne n ω hω))) (Z ω).isClosed).antisymm fun x hx ↦ ?_⟩
  -- Every neighbourhood of `x ∈ Z ω` contains the closure of a basic set `b n` containing `x`,
  -- and `ξ n ω` lies in that closure.
  refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
  obtain ⟨s, hs, hsc, hst⟩ := exists_mem_nhds_isClosed_subset ht
  obtain ⟨_, ⟨n, rfl⟩, hxn, hns⟩ := hB.mem_nhds_iff.1 hs
  have hn : ((Z ω : Set X) ∩ b n).Nonempty := ⟨x, hx, hxn⟩
  have hξn : ξ n ω ∈ closure ((Z ω : Set X) ∩ b n) := by
    simpa only [Y, hn, ↓reduceIte, Closeds.mem_closure] using hξ n ω (hYne n ω hω)
  exact ⟨ξ n ω, hst (closure_minimal (inter_subset_right.trans hns) hsc hξn), n, rfl⟩

end Topological

section Normed

variable {E : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E] [SecondCountableTopology E]
  {P : Measure Ω} {Z : Ω → Closeds E}

/-- In a locally compact, second-countable normed group, the largest norm of a point of a random
closed set is a measurable function. -/
theorem measurable_iSup_enorm (hZ : Measurable Z) :
    Measurable fun ω ↦ ⨆ x ∈ (Z ω : Set E), ‖x‖ₑ :=
  (measurable_fell_biSup continuous_eNorm.lowerSemicontinuous).comp hZ

/-- An integrably bounded random closed set lies almost surely in the closed ball about `0` of
radius its largest norm, which is then finite. -/
theorem ae_subset_closedBall_of_isIntegrablyBounded (hZ : Measurable Z)
    (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) :
    ∀ᵐ ω ∂P, (Z ω : Set E) ⊆ closedBall 0 (⨆ x ∈ (Z ω : Set E), ‖x‖ₑ).toReal := by
  filter_upwards [ae_lt_top' (measurable_iSup_enorm hZ).aemeasurable
    (Measure.isIntegrablyBounded_iff.1 hb).ne] with ω hω x hx
  rw [mem_closedBall_zero_iff, ← toReal_eNorm]
  exact ENNReal.toReal_mono hω.ne (le_biSup (fun y : E ↦ ‖y‖ₑ) hx)

end Normed

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {P : Measure Ω} {Z : Ω → Closeds E}

/-- In a proper real inner product space, the support function `h_{Z ω}(u)` of a random closed
set in a fixed direction `u` is a measurable function of `ω`. -/
theorem measurable_realSupportFunction (hZ : Measurable Z) (u : E) :
    Measurable fun ω ↦ (Z ω : Set E).realSupportFunction u := by
  simp only [Set.realSupportFunction_def, supportFunction_apply, innerₗ_apply_apply]
  have hc : Continuous fun x : E ↦ ((⟪x, u⟫ : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (continuous_id.inner continuous_const)
  exact measurable_ereal_toReal.comp ((measurable_fell_biSup hc.lowerSemicontinuous).comp hZ)

/-- In a proper real inner product space, the support function `h_{Z ω}(u)` of an integrably
bounded random closed set in a fixed direction `u` is integrable in `ω`. -/
theorem integrable_realSupportFunction (hZ : Measurable Z)
    (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) (u : E) :
    Integrable (fun ω ↦ (Z ω : Set E).realSupportFunction u) P := by
  refine Integrable.mono' ((integrable_toReal_of_lintegral_ne_top
    (measurable_iSup_enorm hZ).aemeasurable
    (Measure.isIntegrablyBounded_iff.1 hb).ne).mul_const ‖u‖)
    (measurable_realSupportFunction hZ u).aestronglyMeasurable ?_
  filter_upwards [ae_subset_closedBall_of_isIntegrablyBounded hZ hb] with ω hω
  simpa only [Set.realSupportFunction_zero_right, sub_zero, Real.norm_eq_abs] using
    Set.abs_realSupportFunction_sub_le_of_subset_closedBall hω ENNReal.toReal_nonneg u 0

end InnerProductSpace

end TauCeti.RandomClosedSet

namespace MeasureTheory.Measure

open TauCeti.RandomClosedSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Normed

variable {E : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {Z : Ω → Closeds E}

/-- **The fundamental selection theorem.** In a locally compact, second-countable normed group,
an almost surely nonempty, integrably bounded random closed set has a measurable integrable
selection. -/
theorem exists_measurable_mem_integrableSelections (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty) (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) :
    ∃ ξ : Ω → E, Measurable ξ ∧ ξ ∈ P.integrableSelections fun ω ↦ (Z ω : Set E) := by
  obtain ⟨ξ, hξm, hξ⟩ := exists_measurable_mem_of_nonempty hZ
  exact ⟨ξ, hξm, mem_integrableSelections_iff.2
    ⟨hb.integrable hξm.aestronglyMeasurable (hne.mono hξ), hne.mono hξ⟩⟩

/-- In a locally compact, second-countable real normed space, the selection expectation of an
almost surely nonempty, integrably bounded random closed set is nonempty. -/
theorem selectionExpectation_nonempty [NormedSpace ℝ E] (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty) (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) :
    (P.selectionExpectation fun ω ↦ (Z ω : Set E)).Nonempty := by
  obtain ⟨ξ, -, hξ⟩ := exists_measurable_mem_integrableSelections hZ hne hb
  exact selectionExpectation_nonempty_iff.2 ⟨ξ, hξ⟩

end Normed

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {Z : Ω → Closeds E}

/-- Given an integrable selection `ξ₀` of an almost surely nonempty, integrably bounded random
closed set `Z`, a direction `u` and `δ > 0`, there is an integrable selection `η` with
`h_{Z ω}(u) - δ (h_{Z ω}(u) - ⟪ξ₀ ω, u⟫) ≤ ⟪η ω, u⟫` almost surely. -/
private theorem exists_mem_integrableSelections_ae_le_inner (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty) (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E))
    {ξ₀ : Ω → E} (hξ₀m : Measurable ξ₀) (hξ₀ : ξ₀ ∈ P.integrableSelections fun ω ↦ (Z ω : Set E))
    (u : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ P.integrableSelections (fun ω ↦ (Z ω : Set E)), ∀ᵐ ω ∂P,
      (Z ω : Set E).realSupportFunction u -
        δ * ((Z ω : Set E).realSupportFunction u - ⟪ξ₀ ω, u⟫) ≤ ⟪η ω, u⟫ := by
  classical
  obtain ⟨ξ, hξm, hξ⟩ := exists_measurable_closure_range_eq hZ
  -- `η ω` will be the first of the candidates `ξ₀ ω, ξ 0 ω, ξ 1 ω, …` that meets the bound
  set ζ : ℕ → Ω → E := fun n ↦ if n = 0 then ξ₀ else ξ (n - 1)
  have hζm (n : ℕ) : Measurable (ζ n) := by
    by_cases hn : n = 0
    · simpa only [ζ, hn, ↓reduceIte] using hξ₀m
    · simpa only [ζ, hn, ↓reduceIte] using hξm (n - 1)
  set t : Ω → ℝ := fun ω ↦ (Z ω : Set E).realSupportFunction u -
    δ * ((Z ω : Set E).realSupportFunction u - ⟪ξ₀ ω, u⟫)
  have htm : Measurable t := (measurable_realSupportFunction hZ u).sub
    (((measurable_realSupportFunction hZ u).sub hξ₀m.inner_const).const_mul δ)
  -- the first candidate meeting the bound, or the first one if none does
  set p : ℕ → Ω → Prop := fun n ω ↦ t ω ≤ ⟪ζ n ω, u⟫ ∨ ∀ m, ¬ t ω ≤ ⟪ζ m ω, u⟫
  have hpm (n : ℕ) : MeasurableSet {ω | p n ω} := by
    simp only [p, ofPred_or, ofPred_forall, not_le]
    exact (measurableSet_le htm (hζm n).inner_const).union
      (.iInter fun m ↦ measurableSet_lt (hζm m).inner_const htm)
  have hpe (ω : Ω) : ∃ n, p n ω := by
    by_cases h : ∃ m, t ω ≤ ⟪ζ m ω, u⟫
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, .inl hm⟩
    · exact ⟨0, .inr fun m hm ↦ h ⟨m, hm⟩⟩
  -- almost surely, every candidate lies in `Z ω` and one of them meets the bound
  have hgood : ∀ᵐ ω ∂P, (∀ n, ζ n ω ∈ (Z ω : Set E)) ∧ ∃ n, t ω ≤ ⟪ζ n ω, u⟫ := by
    filter_upwards [hne, (mem_integrableSelections_iff.1 hξ₀).2,
      ae_subset_closedBall_of_isIntegrablyBounded hZ hb]
      with ω hω hξ₀ω hωb
    have hmem (n : ℕ) : ξ n ω ∈ (Z ω : Set E) := hξ ω hω ▸ subset_closure (mem_range_self n)
    refine ⟨fun n ↦ ?_, ?_⟩
    · by_cases hn : n = 0
      · simpa only [ζ, hn, ↓reduceIte] using hξ₀ω
      · simpa only [ζ, hn, ↓reduceIte] using hmem (n - 1)
    have hbdd : BddAbove ((fun x ↦ ⟪x, u⟫) '' (Z ω : Set E)) :=
      (isCompact_closedBall _ _).bddAbove_image (by fun_prop) |>.mono (image_mono hωb)
    rcases (Set.le_realSupportFunction hξ₀ω hbdd).eq_or_lt with heq | hlt
    · exact ⟨0, by simp only [t, ζ, ↓reduceIte, ← heq, sub_self, mul_zero, sub_zero, le_rfl]⟩
    · have htlt : t ω < (Z ω : Set E).realSupportFunction u := by
        simp only [t]
        nlinarith
      rw [← hξ ω hω, Set.realSupportFunction_closure, Set.realSupportFunction_eq_sSup] at htlt
      obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hn⟩ := exists_lt_of_lt_csSup ((range_nonempty _).image _) htlt
      exact ⟨n + 1, by simpa only [ζ, n.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hn.le⟩
  have hηm : Measurable fun ω ↦ ζ (Nat.find (hpe ω)) ω := Measurable.find hζm hpm hpe
  refine ⟨fun ω ↦ ζ (Nat.find (hpe ω)) ω, mem_integrableSelections_iff.2
    ⟨hb.integrable hηm.aestronglyMeasurable ?_, ?_⟩, ?_⟩ <;> filter_upwards [hgood] with ω hω
  · exact hω.1 _
  · exact hω.1 _
  · obtain ⟨n, hn⟩ := hω.2
    exact (Nat.find_spec (hpe ω)).resolve_right fun h ↦ h n hn

/-- **The support function of the selection expectation.** In a proper real inner product space,
the support function of the selection expectation of an almost surely nonempty, integrably bounded
random closed set `Z` is the mean support function: `h_{E Z}(u) = E h_Z(u)`. -/
theorem realSupportFunction_selectionExpectation (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty) (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E))
    (u : E) :
    (P.selectionExpectation fun ω ↦ (Z ω : Set E)).realSupportFunction u =
      ∫ ω, (Z ω : Set E).realSupportFunction u ∂P := by
  have hi := integrable_realSupportFunction hZ hb u
  have hbdd : ∀ᵐ ω ∂P, BddAbove ((fun x ↦ ⟪x, u⟫) '' (Z ω : Set E)) := by
    filter_upwards [ae_subset_closedBall_of_isIntegrablyBounded hZ hb] with ω hω
    exact (isCompact_closedBall _ _).bddAbove_image (by fun_prop) |>.mono (image_mono hω)
  refine le_antisymm
    (realSupportFunction_selectionExpectation_le (selectionExpectation_nonempty hZ hne hb) hbdd hi)
    ?_
  obtain ⟨ξ₀, hξ₀m, hξ₀⟩ := exists_measurable_mem_integrableSelections hZ hne hb
  have hi₀ : Integrable (fun ω ↦ ⟪ξ₀ ω, u⟫) P := by
    simpa only [real_inner_comm] using (mem_integrableSelections_iff.1 hξ₀).1.const_inner u
  -- the mean support function is at most `h_{E Z}(u) + δ c` for every `δ > 0`
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ ω, (Z ω : Set E).realSupportFunction u ∂P - ∫ ω, ⟪ξ₀ ω, u⟫ ∂P :=
    ⟨_, rfl⟩
  have hle (δ : ℝ) (hδ : 0 < δ) :
      ∫ ω, (Z ω : Set E).realSupportFunction u ∂P - δ * c ≤
        (P.selectionExpectation fun ω ↦ (Z ω : Set E)).realSupportFunction u := by
    obtain ⟨η, hη, hηu⟩ :=
      exists_mem_integrableSelections_ae_le_inner hZ hne hb hξ₀m hξ₀ u hδ
    have hηi := (mem_integrableSelections_iff.1 hη).1
    have hi' : Integrable
        (fun ω ↦ δ * ((Z ω : Set E).realSupportFunction u - ⟪ξ₀ ω, u⟫)) P :=
      (hi.sub hi₀).const_mul δ
    have hint : ∫ ω, (Z ω : Set E).realSupportFunction u ∂P - δ * c ≤ ⟪∫ ω, η ω ∂P, u⟫ := by
      rw [real_inner_comm, ← integral_inner hηi, hc, ← integral_sub hi hi₀, ← integral_const_mul,
        ← integral_sub hi hi']
      refine integral_mono_ae (hi.sub hi') (hηi.const_inner u) ?_
      filter_upwards [hηu] with ω hω
      simpa only [real_inner_comm u] using hω
    exact hint.trans (Set.le_realSupportFunction (integral_mem_selectionExpectation hη)
      ((isCompact_selectionExpectation hb).bddAbove_image (by fun_prop)))
  have hlim : Tendsto (fun n : ℕ ↦
      ∫ ω, (Z ω : Set E).realSupportFunction u ∂P - (1 / ((n : ℝ) + 1)) * c) atTop
      (𝓝 (∫ ω, (Z ω : Set E).realSupportFunction u ∂P)) := by
    simpa only [zero_mul, sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const c)
  exact le_of_tendsto' hlim fun n ↦ hle _ Nat.one_div_pos_of_nat

/-- **The selection expectation of a random closed set.** In a proper real inner product space,
the selection expectation of an almost surely nonempty, integrably bounded random closed set `Z`
is nonempty and compact, and in every direction `u` the support function `h_{Z ω}(u)` is
integrable and its mean is the support function of the selection expectation. -/
theorem selectionExpectation_spec (hZ : Measurable Z) (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty)
    (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) :
    (P.selectionExpectation fun ω ↦ (Z ω : Set E)).Nonempty ∧
      IsCompact (P.selectionExpectation fun ω ↦ (Z ω : Set E)) ∧
      ∀ u, Integrable (fun ω ↦ (Z ω : Set E).realSupportFunction u) P ∧
        (P.selectionExpectation fun ω ↦ (Z ω : Set E)).realSupportFunction u =
          ∫ ω, (Z ω : Set E).realSupportFunction u ∂P :=
  ⟨selectionExpectation_nonempty hZ hne hb, isCompact_selectionExpectation hb,
    fun u ↦ ⟨integrable_realSupportFunction hZ hb u,
      realSupportFunction_selectionExpectation hZ hne hb u⟩⟩

end InnerProductSpace

end MeasureTheory.Measure
