/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.Real.Cardinality

/-!
# Absorbing a null set in an uncountable standard Borel space

Let `ν` be an s-finite measure on a standard Borel space `Y`. Every uncountable measurable set
contains an uncountable measurable `ν`-null set
(`MeasurableSet.exists_subset_not_countable_measure_eq_zero`). An uncountable null set has room for
any other null set, by the Borel isomorphism theorem. So for every uncountable measurable
`ν`-conull set `s` there is a measurable equivalence `Y ≃ᵐ s` which fixes `ν`-almost every point
(`MeasurableSet.exists_measurableEquiv_ae_eq`).

The second result fails for countable `s`: if `ν` is a Dirac measure at one of the two points of
`Y`, and `s` consists of that point, then `s` and `Y` are not in bijection.
-/

public section

open MeasureTheory Set Function

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {ν : Measure Y} [SFinite ν]
  {s : Set Y}

/-- An uncountable measurable set in a standard Borel space contains an uncountable measurable set
which is null for a given s-finite measure. -/
theorem MeasurableSet.exists_subset_not_countable_measure_eq_zero (hs : MeasurableSet s)
    (hunc : ¬ s.Countable) (ν : Measure Y) [SFinite ν] :
    ∃ N ⊆ s, MeasurableSet N ∧ ¬ N.Countable ∧ ν N = 0 := by
  have := hs.standardBorel
  -- `s` is Borel isomorphic to the plane, which is a union of uncountably many disjoint lines.
  have hline : ¬ Countable ℝ := countable_univ_iff.not.1 Cardinal.not_countable_real
  have hplane : ¬ Countable (ℝ × ℝ) := fun _ ↦
    hline (Prod.mk_right_injective (0 : ℝ)).countable
  let e : ℝ × ℝ ≃ᵐ s :=
    PolishSpace.measurableEquivOfNotCountable hplane (countable_coe_iff.not.2 hunc)
  have he : MeasurableEmbedding fun p ↦ (e p : Y) :=
    (MeasurableEmbedding.subtypeVal hs).comp e.measurableEmbedding
  let L (a : ℝ) : Set Y := (fun p ↦ (e p : Y)) '' (Prod.fst ⁻¹' {a})
  have hL (a : ℝ) : MeasurableSet (L a) :=
    he.measurableSet_image' (measurable_fst (measurableSet_singleton a))
  have hdisj : Pairwise (Disjoint on L) := fun a b hab ↦
    (disjoint_image_iff he.injective).2 ((disjoint_singleton.2 hab).preimage _)
  obtain ⟨a, ha⟩ : ∃ a, ν (L a) = 0 := by
    by_contra! h
    refine Cardinal.not_countable_real ?_
    convert Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hL hdisj using 1
    exact (eq_univ_of_forall fun a ↦ pos_iff_ne_zero.2 (h a)).symm
  refine ⟨L a, ?_, hL a, fun hc ↦ ?_, ha⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (e p).property
  · have hinj : Injective fun b : ℝ ↦ (e (a, b) : Y) :=
      he.injective.comp (Prod.mk_right_injective a)
    refine Cardinal.not_countable_real ((hc.preimage hinj).mono fun b _ ↦ ?_)
    exact mem_image_of_mem _ rfl

/-- **Absorbing a null set.** If `s` is an uncountable measurable conull set in a standard Borel
space `Y`, then there is a measurable equivalence between `Y` and `s` that fixes almost every
point. -/
theorem MeasurableSet.exists_measurableEquiv_ae_eq (hs : MeasurableSet s) (hunc : ¬ s.Countable)
    (h0 : ν sᶜ = 0) : ∃ e : Y ≃ᵐ s, ∀ᵐ y ∂ν, (e y : Y) = y := by
  classical
  obtain ⟨N, hNs, hN, hNunc, hN0⟩ := hs.exists_subset_not_countable_measure_eq_zero hunc ν
  -- Move `N ∪ sᶜ` onto `N`, and fix all other points.
  have hM : MeasurableSet (N ∪ sᶜ) := hN.union hs.compl
  have := hN.standardBorel
  have := hM.standardBorel
  let e₀ : (N ∪ sᶜ : Set Y) ≃ᵐ N := PolishSpace.measurableEquivOfNotCountable
    (countable_coe_iff.not.2 fun h ↦ hNunc (h.mono subset_union_left))
    (countable_coe_iff.not.2 hNunc)
  let f (y : Y) : Y := if hy : y ∈ N ∪ sᶜ then e₀ ⟨y, hy⟩ else y
  let g (y : Y) : Y := if hy : y ∈ N then e₀.symm ⟨y, hy⟩ else y
  have hf : Measurable f :=
    (measurable_subtypeVal.comp e₀.measurable).dite measurable_subtypeVal hM
  have hg : Measurable g :=
    (measurable_subtypeVal.comp e₀.symm.measurable).dite measurable_subtypeVal hN
  have hf₁ {y : Y} (hy : y ∈ N ∪ sᶜ) : f y = e₀ ⟨y, hy⟩ := dite_eq_left hy
  have hf₂ {y : Y} (hy : y ∉ N ∪ sᶜ) : f y = y := dite_eq_right hy
  have hg₁ {y : Y} (hy : y ∈ N) : g y = e₀.symm ⟨y, hy⟩ := dite_eq_left hy
  have hg₂ {y : Y} (hy : y ∉ N) : g y = y := dite_eq_right hy
  have hfs (y : Y) : f y ∈ s := by
    by_cases hy : y ∈ N ∪ sᶜ
    · exact hf₁ hy ▸ hNs (e₀ ⟨y, hy⟩).property
    · rw [hf₂ hy]
      exact not_not.1 fun h ↦ hy (.inr h)
  have hgf (y : Y) : g (f y) = y := by
    by_cases hy : y ∈ N ∪ sᶜ
    · rw [hf₁ hy, hg₁ (e₀ ⟨y, hy⟩).property, Subtype.coe_eta, e₀.symm_apply_apply]
    · rw [hf₂ hy, hg₂ fun h ↦ hy (.inl h)]
  have hfg (y : Y) (hy : y ∈ s) : f (g y) = y := by
    by_cases hyN : y ∈ N
    · rw [hg₁ hyN, hf₁ (e₀.symm ⟨y, hyN⟩).property, Subtype.coe_eta, e₀.apply_symm_apply]
    · rw [hg₂ hyN, hf₂ fun h ↦ h.elim hyN fun h ↦ h hy]
  refine ⟨{ toFun := fun y ↦ ⟨f y, hfs y⟩
            invFun := fun y ↦ g y
            left_inv := hgf
            right_inv := fun y ↦ Subtype.ext (hfg y y.property)
            measurable_toFun := hf.subtype_mk
            measurable_invFun := hg.comp measurable_subtypeVal }, ?_⟩
  have hM0 : ∀ᵐ y ∂ν, y ∉ N ∪ sᶜ := measure_eq_zero_iff_ae_notMem.1 (measure_union_null hN0 h0)
  filter_upwards [hM0] with y hy
  exact hf₂ hy
