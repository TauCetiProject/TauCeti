/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.NatEmbedding
import TauCeti.Data.Set.Pairwise
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Infinite-dimensional `Lᵖ` spaces

For two classes of measures `μ`, the space `Lᵖ(μ; E)` is infinite dimensional for every exponent `p`
and every nonzero `E`, because `μ` has infinitely many pairwise disjoint sets of finite positive
measure.

* A locally finite measure that is positive on nonempty open sets, on an infinite Hausdorff space
  (`TauCeti.not_finiteDimensional_Lp_of_infinite`): the space contains infinitely many pairwise
  disjoint nonempty open sets, and shrinking them gives sets of finite measure. This applies to the
  Riemannian volume of a manifold of positive dimension.
* A nonzero measure without atoms (`TauCeti.not_finiteDimensional_Lp_of_noAtoms`): every set of
  positive measure splits into a set of finite positive measure and a remainder of positive measure.
  For a σ-finite measure on a countably separated measurable space that gives points measure zero,
  this applies to the restriction to any set of positive measure
  (`TauCeti.not_finiteDimensional_Lp_restrict_of_nullSingletonClass`), such as the Lebesgue measure
  on `[0, 1]`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

section Infinite

variable {X E : Type*} (𝕜 : Type*) [TopologicalSpace X] [T2Space X] [Infinite X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [Nontrivial E]

/-- **Infinite-dimensional `Lᵖ` spaces.** On an infinite Hausdorff space, let `μ` be a locally
finite measure that is positive on nonempty open sets. Then `Lᵖ(μ; E)` is infinite dimensional for
every exponent `p` and every nonzero `E`. -/
theorem not_finiteDimensional_Lp_of_infinite [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (μ : Measure X) [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]
    (p : ℝ≥0∞) : ¬ FiniteDimensional 𝕜 (Lp E p μ) := by
  obtain ⟨U, hUinf, hU, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint (X := X)
  choose x hx using fun n ↦ (hUinf n).nonempty
  choose V hxV hV hVtop using fun n ↦ μ.exists_isOpen_measure_lt_top (x n)
  refine not_finiteDimensional_Lp_of_pairwise_disjoint (s := fun n ↦ U n ∩ V n)
    (fun n ↦ ((hU n).inter (hV n)).measurableSet)
    (fun n ↦ ((measure_mono inter_subset_right).trans_lt (hVtop n)).ne)
    (fun n ↦ (((hU n).inter (hV n)).measure_pos μ ⟨x n, hx n, hxV n⟩).ne') fun m n hmn ↦ ?_
  exact (hd hmn).mono inter_subset_left inter_subset_left

end Infinite

/-- **Infinite-dimensional `Lᵖ` spaces over measures without atoms.** Let `μ` be a nonzero measure
without atoms, not necessarily σ-finite. Then `Lᵖ(μ; E)` is infinite dimensional for every exponent
`p` and every nonzero `E`. -/
theorem not_finiteDimensional_Lp_of_noAtoms {α E : Type*} {m : MeasurableSpace α}
    [NormedAddCommGroup E] [Nontrivial E] (𝕜 : Type*) [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (μ : Measure α) [NoAtoms μ] [NeZero μ] (p : ℝ≥0∞) :
    ¬ FiniteDimensional 𝕜 (Lp E p μ) := by
  obtain ⟨s, -, hs, hd⟩ := Set.exists_pairwise_disjoint_of_forall_exists_diff
    (P := fun v ↦ MeasurableSet v ∧ 0 < μ v) (Q := fun t ↦ MeasurableSet t ∧ 0 < μ t ∧ μ t ≠ ∞)
    (u := univ) ⟨.univ, pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 (NeZero.ne μ))⟩
    fun v ⟨hv, hv₀⟩ ↦ by
      obtain ⟨t, htv, ht, ht₀, hlt⟩ := NoAtoms.exists_measurable_subset_lt hv hv₀
      refine ⟨t, htv, ⟨ht, ht₀, hlt.ne_top⟩, hv.diff ht, ?_⟩
      rw [measure_sdiff htv ht.nullMeasurableSet hlt.ne_top]
      exact tsub_pos_of_lt hlt
  exact not_finiteDimensional_Lp_of_pairwise_disjoint (fun n ↦ (hs n).1) (fun n ↦ (hs n).2.2)
    (fun n ↦ (hs n).2.1.ne') hd

/-- **Infinite-dimensional `Lᵖ` spaces over sets of positive measure.** Let `μ` be a measure with
zero mass on every singleton of a countably separated measurable space, and let `s` be a set of
positive measure on which `μ` is σ-finite. Then `Lᵖ(s; E)` is infinite dimensional for every
exponent `p` and every nonzero `E`. For instance, every `Lᵖ([0, 1])` is infinite dimensional. -/
theorem not_finiteDimensional_Lp_restrict_of_nullSingletonClass {α E : Type*}
    {m : MeasurableSpace α} [MeasurableSpace.CountablySeparated α] [NormedAddCommGroup E]
    [Nontrivial E] (𝕜 : Type*) [NormedDivisionRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {μ : Measure α} [NullSingletonClass μ] {s : Set α} [SigmaFinite (μ.restrict s)] (hs : μ s ≠ 0)
    (p : ℝ≥0∞) :
    ¬ FiniteDimensional 𝕜 (Lp E p (μ.restrict s)) := by
  have : NoAtoms (μ.restrict s) := Measure.noAtoms_of_nullSingletonClass
  have : NeZero (μ.restrict s) := ⟨mt Measure.restrict_eq_zero.1 hs⟩
  exact not_finiteDimensional_Lp_of_noAtoms 𝕜 _ p

end TauCeti
