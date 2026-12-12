/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Completion
import TauCeti.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-!
# Nonsplitting sets of a σ-algebra extension

Let `m ≤ m'` be σ-algebras on `Ω` and `μ` a measure. A set `F` is *nonsplitting* for the
extension of `m` by `m'` (`TauCeti.IsNonsplitting m m' μ F`) if every `m'`-measurable subset of
`F` agrees `μ`-almost everywhere with an `m`-measurable set: on `F` the finer σ-algebra carries no
new information modulo null sets. Subsets and countable unions of measurable nonsplitting sets are
nonsplitting, and when `μ.trim hm` is s-finite there is a largest `m`-measurable one up to null
sets (`TauCeti.exists_isNonsplitting_maximal`): an `m`-measurable nonsplitting set `N` such that
every `m`-measurable nonsplitting set lies in `N` up to a null set. Off `N`, every `m`-measurable
set of positive measure contains an `m'`-measurable set that agrees almost everywhere with no
`m`-measurable set (`TauCeti.exists_subset_forall_not_ae_eq_of_measure_diff_ne_zero`). This is the
hypothesis of `TauCeti.MeasureTheory.exists_difference_on_split`, which builds bounded mean-zero
functions on such a set.

On a nonsplitting set, every `m'`-measurable function is almost everywhere equal to an
`m`-measurable one (`TauCeti.IsNonsplitting.aestronglyMeasurable_indicator`). Hence conditioning
onto `m` does not change it there: a relative conditional expectation `g` of an `m'`-measurable
function `f` agrees with `f` almost everywhere on every `m`-measurable nonsplitting set
(`TauCeti.IsRelativeCondExp.ae_eq_restrict_of_isNonsplitting`).

For a martingale and a filtration `ℱ`, take `m = ℱⱼ₋₁` and `m' = ℱⱼ`. The martingale difference
`dfⱼ` vanishes almost everywhere on the maximal nonsplitting set `N`
(`TauCeti.MartingaleOnCover.ae_eq_restrict_of_isNonsplitting`), so in a martingale transform
the coefficient of `dfⱼ` may be set to zero on `N` without changing the transform. On the
complement of `N`, the coefficient can be tested against the mean-zero functions of
`exists_difference_on_split`.

## Main results

* `TauCeti.IsNonsplitting`: the nonsplitting sets of an extension `m ≤ m'`.
* `TauCeti.IsNonsplitting.iUnion`: countable unions of measurable nonsplitting sets are
  nonsplitting.
* `TauCeti.exists_isNonsplitting_maximal`: the essential union of all nonsplitting sets.
* `TauCeti.exists_subset_forall_not_ae_eq_of_measure_diff_ne_zero`: off the essential union, every
  set of positive measure is split by `m'`.
* `TauCeti.IsNonsplitting.aestronglyMeasurable_indicator`: `m'`-measurable functions are
  `m`-measurable on a nonsplitting set, up to null sets.
* `TauCeti.IsRelativeCondExp.ae_eq_restrict_of_isNonsplitting`: relative conditional expectation
  fixes `m'`-measurable functions on nonsplitting sets.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, §3.5, 3.5.10–3.5.12 (pp. 226–229).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {m m' m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {F G : Set Ω}

/-- A set `F` is **nonsplitting** for the extension of a σ-algebra `m` by `m'` if every
`m'`-measurable subset of `F` agrees `μ`-almost everywhere with an `m`-measurable set. -/
def IsNonsplitting (m m' : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (F : Set Ω) : Prop :=
  ∀ B ⊆ F, MeasurableSet[m'] B → EventuallyMeasurableSet m (ae μ) B

theorem isNonsplitting_def :
    IsNonsplitting m m' μ F ↔ ∀ B ⊆ F, MeasurableSet[m'] B → EventuallyMeasurableSet m (ae μ) B :=
  Iff.rfl

/-- A set is split by `m'` if and only if it has an `m'`-measurable subset that agrees almost
everywhere with no `m`-measurable set. -/
theorem not_isNonsplitting_iff : ¬ IsNonsplitting m m' μ F ↔
    ∃ G ⊆ F, MeasurableSet[m'] G ∧ ∀ A, MeasurableSet[m] A → ¬ A =ᵐ[μ] G := by
  simp only [IsNonsplitting, eventuallyMeasurableSet_iff, not_forall, not_exists, not_and,
    exists_prop]
  exact exists_congr fun G ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ not_congr ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- If the extension adds no sets, every set is nonsplitting. -/
theorem isNonsplitting_of_le (h : m' ≤ m) (μ : Measure[m₀] Ω) (F : Set Ω) :
    IsNonsplitting m m' μ F :=
  fun _ _ hB ↦ (h _ hB).eventuallyMeasurableSet

/-- A null set is nonsplitting. -/
theorem isNonsplitting_of_measure_eq_zero (hF : μ F = 0) : IsNonsplitting m m' μ F :=
  fun _ hBF _ ↦ eventuallyMeasurableSet_iff.2
    ⟨∅, @MeasurableSet.empty _ m, ae_eq_empty.2 (measure_mono_null hBF hF)⟩

namespace IsNonsplitting

/-- A subset of a nonsplitting set is nonsplitting. -/
theorem mono (h : IsNonsplitting m m' μ F) (hGF : G ⊆ F) : IsNonsplitting m m' μ G :=
  fun B hBG hB ↦ h B (hBG.trans hGF) hB

/-- The trace of an `m'`-measurable set on an `m'`-measurable nonsplitting set agrees almost
everywhere with an `m`-measurable set. -/
theorem eventuallyMeasurableSet_inter (h : IsNonsplitting m m' μ F) (hF : MeasurableSet[m'] F)
    {B : Set Ω} (hB : MeasurableSet[m'] B) : EventuallyMeasurableSet m (ae μ) (B ∩ F) :=
  h _ inter_subset_right (hB.inter hF)

/-- A countable union of `m'`-measurable nonsplitting sets is nonsplitting. -/
theorem iUnion {ι : Type*} [Countable ι] {F : ι → Set Ω} (hF : ∀ i, MeasurableSet[m'] (F i))
    (h : ∀ i, IsNonsplitting m m' μ (F i)) : IsNonsplitting m m' μ (⋃ i, F i) := by
  intro B hBF hB
  rw [← inter_eq_left.2 hBF, inter_iUnion]
  exact EventuallyMeasurableSet.iUnion fun i ↦ (h i).eventuallyMeasurableSet_inter (hF i) hB

/-- The union of two `m'`-measurable nonsplitting sets is nonsplitting. -/
theorem union (hF : MeasurableSet[m'] F) (hG : MeasurableSet[m'] G) (hFs : IsNonsplitting m m' μ F)
    (hGs : IsNonsplitting m m' μ G) : IsNonsplitting m m' μ (F ∪ G) := by
  rw [union_eq_iUnion]
  exact iUnion (Bool.forall_bool.2 ⟨hG, hF⟩) (Bool.forall_bool.2 ⟨hGs, hFs⟩)

/-- **Measurability on a nonsplitting set.** If `F` is an `m'`-measurable nonsplitting set, then
the restriction to `F` of a strongly `m'`-measurable function with values in a completely
metrizable space is almost everywhere equal to a strongly `m`-measurable function. -/
theorem aestronglyMeasurable_indicator {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] [Zero E] {f : Ω → E}
    (h : IsNonsplitting m m' μ F) (hF : MeasurableSet[m'] F) (hf : StronglyMeasurable[m'] f) :
    AEStronglyMeasurable[m] (F.indicator f) μ := by
  borelize E
  -- After adjoining the `μ`-null sets to `m`, every preimage under `F.indicator f` is measurable:
  -- its part inside `F` is an `m'`-measurable subset of `F`, and its part outside `F` is `∅` or
  -- `Fᶜ`.
  rw [← MeasureTheory.aestronglyMeasurable_eventuallyMeasurableSpace_iff]
  refine StronglyMeasurable.aestronglyMeasurable (stronglyMeasurable_iff_measurable_separable.2
    ⟨fun U hU ↦ ?_, (hf.indicator hF).isSeparable_range⟩)
  rw [indicator_preimage, Set.ite]
  exact MeasurableSet.union (h _ inter_subset_right ((hf.measurable hU).inter hF))
    ((measurable_const (a := (0 : E)) hU).diff (h F subset_rfl hF))

end IsNonsplitting

/-- **The essential union of the nonsplitting sets.** Let `m ≤ m'` and `m ≤ m₀` with `μ.trim hm`
s-finite. There is an `m`-measurable nonsplitting set `N` containing every `m`-measurable
nonsplitting set up to a `μ`-null set. -/
theorem exists_isNonsplitting_maximal (hm : m ≤ m₀) (hmm' : m ≤ m') [SFinite (μ.trim hm)] :
    ∃ N, MeasurableSet[m] N ∧ IsNonsplitting m m' μ N ∧
      ∀ F, MeasurableSet[m] F → IsNonsplitting m m' μ F → μ (F \ N) = 0 := by
  -- Measure the `m`-measurable nonsplitting sets by a finite measure with the same null sets as
  -- `μ.trim hm`, and take the union of a sequence of them whose masses approach the supremum.
  set ν := (μ.trim hm).toFinite
  set S := {F | MeasurableSet[m] F ∧ IsNonsplitting m m' μ F}
  have hunion {F G : Set Ω} (hF : F ∈ S) (hG : G ∈ S) : F ∪ G ∈ S :=
    ⟨hF.1.union hG.1, .union (hmm' _ hF.1) (hmm' _ hG.1) hF.2 hG.2⟩
  set V := (fun F ↦ ν F) '' S
  have hVne : V.Nonempty :=
    ⟨_, ∅, ⟨@MeasurableSet.empty _ m, isNonsplitting_of_measure_eq_zero measure_empty⟩, rfl⟩
  obtain ⟨u, -, hu, huV⟩ := exists_seq_tendsto_sSup hVne (OrderTop.bddAbove V)
  choose F hFS hFu using huV
  have hNS : (⋃ n, F n) ∈ S :=
    ⟨.iUnion fun n ↦ (hFS n).1, .iUnion (fun n ↦ hmm' _ (hFS n).1) fun n ↦ (hFS n).2⟩
  -- The union has the largest mass, so adding another member adds no mass.
  have hNmax : ν (⋃ n, F n) = sSup V := by
    refine le_antisymm (le_sSup ⟨_, hNS, rfl⟩) (le_of_tendsto' hu fun n ↦ ?_)
    rw [← hFu n]
    exact measure_mono (subset_iUnion F n)
  refine ⟨⋃ n, F n, hNS.1, hNS.2, fun G hG hGs ↦ ?_⟩
  have hle : ν (G \ ⋃ n, F n) + ν (⋃ n, F n) ≤ 0 + ν (⋃ n, F n) := by
    rw [← measure_union disjoint_sdiff_left hNS.1, sdiff_union_self, zero_add, hNmax]
    exact le_sSup ⟨_, hunion ⟨hG, hGs⟩ hNS, rfl⟩
  have hdiff : ν (G \ ⋃ n, F n) = 0 :=
    nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right (measure_ne_top _ _) hle)
  rw [← trim_measurableSet_eq hm (hG.diff hNS.1)]
  exact absolutelyContinuous_toFinite _ hdiff

/-- **Splitting off the essential union.** Let `N` contain every `m`-measurable nonsplitting set
up to a `μ`-null set. Then every `m`-measurable set `F` with `μ (F \ N) ≠ 0` contains an
`m'`-measurable subset of `F \ N` that agrees almost everywhere with no `m`-measurable set. -/
theorem exists_subset_forall_not_ae_eq_of_measure_diff_ne_zero {N : Set Ω}
    (hN : ∀ F, MeasurableSet[m] F → IsNonsplitting m m' μ F → μ (F \ N) = 0)
    (hNm : MeasurableSet[m] N) (hF : MeasurableSet[m] F) (hFN : μ (F \ N) ≠ 0) :
    ∃ G ⊆ F \ N, MeasurableSet[m'] G ∧ ∀ A, MeasurableSet[m] A → ¬ A =ᵐ[μ] G :=
  not_isNonsplitting_iff.1 fun h ↦ hFN (by simpa using hN _ (hF.diff hNm) h)

/-- **Conditioning fixes functions on nonsplitting sets.** Let `m ≤ m'` and let `g` be a relative
conditional expectation onto `m` of a function `f` that is σ-integrable with respect to `m` and
almost everywhere strongly `m'`-measurable. Then `f = g` almost everywhere on every `m`-measurable
nonsplitting set. -/
theorem IsRelativeCondExp.ae_eq_restrict_of_isNonsplitting {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {hm : m ≤ m₀} {f g : Ω → E}
    (h : IsRelativeCondExp hm μ f g) (hf : SigmaIntegrable m f μ) (hmm' : m ≤ m')
    (hfm : AEStronglyMeasurable[m'] f μ) (hF : MeasurableSet[m] F)
    (hFs : IsNonsplitting m m' μ F) : f =ᵐ[μ.restrict F] g := by
  -- On `F` the function `f` is `m`-measurable up to null sets, so it is its own relative
  -- conditional expectation there.
  obtain ⟨f', hf', hff'⟩ := hfm
  have hFm : AEStronglyMeasurable[m] (F.indicator f) μ :=
    (hFs.aestronglyMeasurable_indicator (hmm' _ hF) hf').congr
      ((ae_eq_restrict_iff_indicator_ae_eq (hm _ hF)).1 (ae_restrict_of_ae hff')).symm
  have hself := (hf.indicator (hm _ hF)).isRelativeCondExp_self (hm := hm) hFm
  exact (ae_eq_restrict_iff_indicator_ae_eq (hm _ hF)).2
    (hself.ae_eq (h.indicator hF) (hf.indicator (hm _ hF)))

end TauCeti
