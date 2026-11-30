/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Trim
import TauCeti.MeasureTheory.Measure.ApproximateLabel
import TauCeti.MeasureTheory.SetAlgebra

/-!
# Approximation through an increasing sequence of σ-algebras

For an increasing family of measurable sets whose union has finite measure, the measure of the
symmetric difference of each set with the union tends to zero.

Let `m 0 ≤ m 1 ≤ ⋯` be sub-σ-algebras of a space with a finite measure `μ`. A set measurable for
`⨆ n, m n` is approximated in measure by sets measurable for some `m n`. Consequently, when the
`m n` generate the σ-algebra modulo `μ`-null sets, every measurable label `η` into a finite type
agrees, outside a set of small measure, with a label whose fibers are measurable for some `m n`.

## Main results

* `TauCeti.tendsto_measure_symmDiff_iUnion_of_monotone`: the sets of an increasing family whose
  union has finite measure converge in measure to the union.
* `TauCeti.exists_measurableSet_measure_symmDiff_lt_of_monotone`: a set measurable for the
  supremum of an increasing sequence of sub-σ-algebras is approximated in measure by sets
  measurable for its members.
* `TauCeti.exists_measure_ne_le_of_monotone`: a measurable finite label is approximated in
  measure by labels whose fibers are measurable for a member of an increasing sequence of
  sub-σ-algebras generating modulo null sets.
-/

public section

open MeasureTheory Filter
open scoped ENNReal symmDiff Topology

namespace TauCeti

variable {X κ : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- For an increasing family of measurable sets whose union has finite measure, the measure of
the symmetric difference of each set with the union tends to zero. -/
theorem tendsto_measure_symmDiff_iUnion_of_monotone {ι : Type*} [Preorder ι]
    [IsCountablyGenerated (atTop : Filter ι)] {t : ι → Set X} (ht : ∀ i, MeasurableSet (t i))
    (hmono : Monotone t) (hμ : μ (⋃ i, t i) ≠ ∞) :
    Tendsto (fun i ↦ μ (t i ∆ ⋃ j, t j)) atTop (𝓝 0) := by
  have hdiff (i : ι) : μ (t i ∆ ⋃ j, t j) = μ (⋃ j, t j) - μ (t i) := by
    rw [symmDiff_of_le (Set.subset_iUnion t i),
      measure_sdiff (Set.subset_iUnion t i) (ht i).nullMeasurableSet
        (ne_top_of_le_ne_top hμ (measure_mono (Set.subset_iUnion t i)))]
  simp_rw [hdiff]
  have := ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_measure_iUnion_atTop (μ := μ) hmono)
    (.inl hμ)
  rwa [tsub_self] at this

/-- A set measurable for the supremum of an increasing sequence of sub-σ-algebras is approximated,
for a finite measure, by sets measurable for a member of the sequence: the symmetric difference has
measure less than any given `ε > 0`. -/
theorem exists_measurableSet_measure_symmDiff_lt_of_monotone [IsFiniteMeasure μ]
    {m : ℕ → MeasurableSpace X} (hm : Monotone m) (hle : ∀ n, m n ≤ mX) {s : Set X}
    (hs : MeasurableSet[⨆ n, m n] s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n t, MeasurableSet[m n] t ∧ μ (t ∆ s) < ε := by
  have hle' : (⨆ n, m n) ≤ mX := iSup_le hle
  obtain ⟨t, htC, ht⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := ⨆ n, m n) (μ := μ.trim hle') (isSetAlgebra_iUnion_measurableSet hm.directed_le).isSetRing
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 (Set.mem_iUnion.2 ⟨0, @MeasurableSet.univ X (m 0)⟩), by simp⟩
    (MeasurableSpace.generateFrom_iUnion_measurableSet m).symm hs hε
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 htC
  have htm : MeasurableSet[⨆ n, m n] t := (le_iSup m n) _ hn
  refine ⟨n, t, hn, ?_⟩
  rwa [trim_measurableSet_eq hle' (htm.symmDiff hs)] at ht

/-- **Approximation of finite labels.** Let `m 0 ≤ m 1 ≤ ⋯` be sub-σ-algebras that generate the
σ-algebra of `X` modulo `μ`-null sets, for a finite measure `μ`. Every measurable label `η` into a
finite type is approximated by labels whose fibers are measurable for some `m n`: for `ε > 0` there
are `n` and `b` with `μ {η ≠ b} ≤ card κ * ε`. -/
theorem exists_measure_ne_le_of_monotone [IsFiniteMeasure μ] {m : ℕ → MeasurableSpace X}
    (hm : Monotone m) (hle : ∀ n, m n ≤ mX)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X, MeasurableSet[⨆ n, m n] t ∧ s =ᵐ[μ] t)
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {η : X → κ}
    (hη : Measurable η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (n : ℕ) (b : X → κ), (∀ i, MeasurableSet[m n] (b ⁻¹' {i})) ∧
      μ {x | η x ≠ b x} ≤ Fintype.card κ * ε := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨κ₀⟩⟩
  · exact ⟨0, η, fun i ↦ isEmptyElim i, by simp⟩
  -- Approximate each fiber of `η` by a set measurable for some `m n`.
  have happrox (i : κ) : ∃ n t, MeasurableSet[m n] t ∧ μ (t ∆ (η ⁻¹' {i})) < ε := by
    obtain ⟨t, ht, hst⟩ := hgen _ (hη (measurableSet_singleton i))
    obtain ⟨n, t', ht', hlt⟩ :=
      exists_measurableSet_measure_symmDiff_lt_of_monotone (μ := μ) hm hle ht hε
    exact ⟨n, t', ht', by rwa [measure_congr (ae_eq_set_symmDiff (EventuallyEqSet.refl _ _) hst)]⟩
  choose ni t ht hlt using happrox
  set n := Finset.univ.sup ni
  have htn (i : κ) : MeasurableSet[m n] (t i) := hm (Finset.le_sup (Finset.mem_univ i)) _ (ht i)
  let v : X → (κ → Prop) := fun x i ↦ x ∈ t i
  have hv : Measurable[m n] v := by
    let := m n
    exact measurable_pi_iff.2 fun i ↦ measurableSet_setOfPred.1 (htn i)
  obtain ⟨g, hg⟩ := exists_measure_ne_comp_le_of_fiberApprox μ v η (fun i w ↦ w i) κ₀
    fun i ↦ (hlt i).le
  exact ⟨n, g ∘ v, fun i ↦ hv (Set.toFinite (g ⁻¹' {i})).measurableSet, hg⟩

end TauCeti
