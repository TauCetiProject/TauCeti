/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Integrability on pieces of a space

Let `G` be a topological space with a measurable structure in which open sets are measurable. A
function that agrees on an open set `U` of finite measure with `Φ ∘ π`, for a locally constant map
`π : U → R` to a finite type, is a simple function on `U` for the pulled-back measure, hence
integrable on `U` (`MeasureTheory.integrableOn_of_eq_comp`).

An almost everywhere finitely strongly measurable function, on an arbitrary measure space, is
integrable on each piece of a countable measurable partition of a set off which it vanishes almost
everywhere (`MeasureTheory.AEFinStronglyMeasurable.exists_pairwise_disjoint_integrableOn`). The
pieces are built to have finite measure and to bound the function on each of them. This reduces
statements about such functions to statements about integrable ones, piece by piece.
-/

public section

open Function Set

namespace MeasureTheory

variable {G R E : Type*} [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup E]
  [TopologicalSpace G] [OpensMeasurableSpace G]

/-- In a space whose open sets are measurable, a function that agrees on an open set `U` of finite
measure with a function of a locally constant map `π : U → R` to a finite type is integrable on
`U`. -/
theorem integrableOn_of_eq_comp [Finite R] {U : Set G} (hU : IsOpen U) (hμU : μ U ≠ ⊤)
    {π : U → R} (hπ : IsLocallyConstant π) {f : G → E} {Φ : R → E}
    (hf : ∀ x : U, f x = Φ (π x)) : IntegrableOn f U μ := by
  have : IsFiniteMeasure (μ.comap Subtype.val) :=
    ⟨by
      rw [comap_subtypeVal_apply hU.measurableSet, Set.image_univ, Subtype.range_coe]
      exact hμU.lt_top⟩
  -- `π` is a simple function on `U`: its fibres are open and its range is finite
  let p : SimpleFunc U R := ⟨π, fun r ↦ (hπ.isOpen_fiber r).measurableSet, Set.toFinite _⟩
  have hp : ⇑p = π := SimpleFunc.coe_mk _ _ _
  have hfp : f ∘ Subtype.val = p.map Φ := by
    rw [SimpleFunc.coe_map, hp]
    exact funext hf
  rw [integrableOn_iff_comap_subtypeVal hU.measurableSet, hfp]
  exact (p.map Φ).integrable_of_isFiniteMeasure

/-- An almost everywhere finitely strongly measurable function vanishes almost everywhere off the
union of a sequence of pairwise disjoint measurable sets, on each of which it is integrable. The
measure is arbitrary. -/
theorem AEFinStronglyMeasurable.exists_pairwise_disjoint_integrableOn {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {f : α → E} (hf : AEFinStronglyMeasurable f ν) :
    ∃ D : ℕ → Set α, (∀ n, MeasurableSet (D n)) ∧ Pairwise (Disjoint on D) ∧
      f =ᵐ[ν.restrict (⋃ n, D n)ᶜ] 0 ∧ ∀ n, IntegrableOn f (D n) ν := by
  obtain ⟨t, ht, hft, htσ⟩ := hf.exists_set_sigmaFinite
  have hg := hf.finStronglyMeasurable_mk.stronglyMeasurable
  -- The pieces of `t` within the `n`-th spanning set where a representative is bounded by `n`.
  set P : ℕ → Set α :=
    fun n ↦ t ∩ spanningSets (ν.restrict t) n ∩ {a | ‖hf.mk f a‖ ≤ n}
  have hPm : ∀ n, MeasurableSet (P n) := fun n ↦
    (ht.inter (measurableSet_spanningSets _ n)).inter (hg.norm.measurable measurableSet_Iic)
  have hPt : ⋃ n, P n = t := by
    refine Subset.antisymm (iUnion_subset fun n ↦ inter_subset_left.trans inter_subset_left)
      fun a ha ↦ ?_
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.1 (iUnion_spanningSets (ν.restrict t) ▸ mem_univ a)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge ‖hf.mk f a‖
    refine mem_iUnion.2 ⟨max n₁ n₂, ⟨ha, monotone_spanningSets _ (le_max_left _ _) hn₁⟩, ?_⟩
    exact hn₂.trans (Nat.cast_le.2 (le_max_right _ _))
  refine ⟨disjointed P, MeasurableSet.disjointed hPm, disjoint_disjointed P, by
    rwa [iUnion_disjointed, hPt], fun n ↦ (IntegrableOn.mono_set ?_ (disjointed_subset P n))⟩
  -- Each piece has finite measure, and `f` is bounded by `n` almost everywhere on it.
  refine Measure.integrableOn_of_bounded (M := n) (ne_top_of_le_ne_top
    (measure_spanningSets_lt_top (ν.restrict t) n).ne ?_)
    (hg.aestronglyMeasurable.congr hf.ae_eq_mk.symm) ?_
  · rw [Measure.restrict_apply (measurableSet_spanningSets _ n), inter_comm]
    exact measure_mono inter_subset_left
  · filter_upwards [ae_restrict_of_ae hf.ae_eq_mk, ae_restrict_mem (hPm n)] with a ha haP
    exact ha ▸ haP.2

end MeasureTheory
