/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.SetSemiring

/-!
# Products of σ-algebras

Measurable rectangles form a semiring of sets: the difference of two rectangles splits into two
disjoint rectangles. This is the input to Mathlib's density theorems for set semirings
generating a σ-algebra, such as `exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring`.

The product of the discrete σ-algebras on two types is again discrete as soon as the first type is
countable. Countability is what makes this work: every subset `s` of the product is the countable
union of the measurable rectangles `{a} ×ˢ (Prod.mk a ⁻¹' s)` over the points `a` of the first
factor. No hypothesis on the second factor is needed.

If the first factor `ι` is ordered, a σ-algebra on `ι × Ω`, not necessarily a product σ-algebra, may
be known to contain the rectangles `[s, ∞) × A` for a fixed `A`. Two lemmas pass from those to
`(t, ∞) × A` and to `{t} × A`.

## Main results

* `TauCeti.MeasureTheory.isSetSemiring_measurable_prod`: measurable rectangles form a semiring
  of sets.
* `TauCeti.MeasureTheory.prod_top_eq_top_of_countable`: the product of the discrete σ-algebras on
  a countable type and an arbitrary type is discrete.
* `Set.Countable.measurableSet_Ioi_prod`: if the points `q > t` of a countable set are coinitial
  in `(t, ∞)`, that is, every `s > t` is above one of them, then `(t, ∞) × A` belongs to a σ-algebra
  containing `[q, ∞) × A` for all these `q`.
* `MeasurableSet.singleton_prod_of_Ici_prod`: a σ-algebra containing `[t, ∞) × A` and
  `(t, ∞) × A` contains `{t} × A`.
-/

public section

open Set MeasureTheory

/-- Equality on a product is measurable if equality on each factor is measurable. -/
instance Prod.instMeasurableEq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq α] [MeasurableEq β] : MeasurableEq (α × β) where
  measurableSet_diagonal := by
    have h₁ : MeasurableSet {p : (α × β) × (α × β) | p.1.1 = p.2.1} :=
      measurableSet_eq_fun measurable_fst.fst measurable_snd.fst
    have h₂ : MeasurableSet {p : (α × β) × (α × β) | p.1.2 = p.2.2} :=
      measurableSet_eq_fun measurable_fst.snd measurable_snd.snd
    simpa only [diagonal, Prod.ext_iff, ofPred_and] using h₁.inter h₂

namespace TauCeti.MeasureTheory

section Rectangle

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Measurable rectangles form a semiring of sets in a product space: the difference of two
rectangles splits into two disjoint rectangles. -/
theorem isSetSemiring_measurable_prod :
    IsSetSemiring
      (Set.image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}) where
  empty_mem := ⟨∅, .empty, univ, .univ, empty_prod⟩
  inter_mem := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨s ∩ u, hs.inter hu, t ∩ v, ht.inter hv, prod_inter_prod.symm⟩
  sdiff_eq_sUnion' := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨u, hu, v, hv, rfl⟩
    refine ⟨{(s \ u) ×ˢ t, (s ∩ u) ×ˢ (t \ v)}, ?_, ?_, ?_⟩ <;> rw [Finset.coe_pair]
    · exact pair_subset_iff.2
        ⟨⟨s \ u, hs.diff hu, t, ht, rfl⟩, ⟨s ∩ u, hs.inter hu, t \ v, ht.diff hv, rfl⟩⟩
    · refine pairwiseDisjoint_insert.2 ⟨pairwiseDisjoint_singleton _ _, fun _ hy _ => ?_⟩
      rw [mem_singleton_iff.1 hy]
      exact disjoint_left.2 fun _ ha hb => ha.1.2 hb.1.2
    · ext
      simp only [sUnion_pair, mem_sdiff, mem_prod, mem_union, mem_inter_iff]
      grind

end Rectangle

/-- The product of the discrete σ-algebras on a countable type `α` and an arbitrary type `β` is
discrete. -/
theorem prod_top_eq_top_of_countable (α β : Type*) [Countable α] :
    (⊤ : MeasurableSpace α).prod (⊤ : MeasurableSpace β) = ⊤ := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  refine top_unique fun s _ => measurableSet_setOfPred.2 ?_
  exact measurable_from_prod_countable_right fun _ => measurable_from_top

end TauCeti.MeasureTheory

section Ray

variable {ι Ω : Type*} {m : MeasurableSpace (ι × Ω)} {t : ι} {A : Set Ω}

/-- Let `S` be a countable set such that every `s > t` is above some `q ∈ S` with `t < q`. If a
σ-algebra on `ι × Ω` contains the rectangles `[q, ∞) × A` for all `q ∈ S` with `t < q`, then it
contains `(t, ∞) × A`. -/
theorem Set.Countable.measurableSet_Ioi_prod [Preorder ι] {S : Set ι} (hS : S.Countable)
    (hSt : ∀ s, t < s → ∃ q ∈ S, t < q ∧ q ≤ s)
    (h : ∀ q ∈ S, t < q → MeasurableSet (Ici q ×ˢ A)) : MeasurableSet (Ioi t ×ˢ A) := by
  have he : Ioi t ×ˢ A = ⋃ q ∈ S ∩ Ioi t, Ici q ×ˢ A := by
    ext ⟨s, ω⟩
    simp only [mem_prod, mem_Ioi, mem_iUnion, mem_inter_iff, mem_Ici, exists_prop]
    refine ⟨fun ⟨hts, hω⟩ ↦ ?_, fun ⟨q, ⟨_, htq⟩, hqs, hω⟩ ↦ ⟨htq.trans_le hqs, hω⟩⟩
    obtain ⟨q, hq, htq, hqs⟩ := hSt s hts
    exact ⟨q, ⟨hq, htq⟩, hqs, hω⟩
  rw [he]
  exact .biUnion (hS.mono inter_subset_left) fun q hq ↦ h q hq.1 hq.2

/-- A σ-algebra on `ι × Ω` containing `[t, ∞) × A` and `(t, ∞) × A` contains `{t} × A`. -/
theorem MeasurableSet.singleton_prod_of_Ici_prod [PartialOrder ι]
    (hIci : MeasurableSet (Ici t ×ˢ A)) (hIoi : MeasurableSet (Ioi t ×ˢ A)) :
    MeasurableSet ({t} ×ˢ A) := by
  have he : {t} ×ˢ A = Ici t ×ˢ A \ Ioi t ×ˢ A := by
    rw [prod_sdiff_prod, sdiff_self, prod_empty, empty_union, Ici_sdiff_Ioi_same]
  exact he ▸ hIci.diff hIoi

end Ray

/-- Measurability of a product map implies measurability of both coordinate maps when both
source factors are nonempty. -/
theorem Measurable.of_prodMap {X Y U V : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    [Nonempty X] [Nonempty Y] {f : X → U} {g : Y → V}
    (h : Measurable (Prod.map f g)) : Measurable f ∧ Measurable g := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨measurable_fst.comp (h.comp (measurable_prodMk_right (y := y))),
    measurable_snd.comp (h.comp (measurable_prodMk_left (x := x)))⟩
