/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.SetSemiring

/-!
# Square cylinders over semirings of sets

If each `C i` is a semiring of sets containing the whole space, then the square cylinders
`{x | ∀ i ∈ s, x i ∈ t i}`, with `s` finite and `t i ∈ C i`, form a semiring of sets, provided
there is at least one index. If each `C i` is nonempty and generates the σ-algebra of its space, the
square cylinders generate the product σ-algebra.

If each `C i` contains the whole space, the square cylinders also span the product space by sets of
finite measure, for any finite measure.

## Main results

* `MeasureTheory.isSetSemiring_squareCylinders`
* `MeasureTheory.generateFrom_squareCylinders_of_generateFrom`
* `MeasureTheory.Measure.finiteSpanningSetsInSquareCylinders`

## References

* O. Kallenberg, *Foundations of Modern Probability*, Chapter 1.
-/

public section

open Set Function

namespace MeasureTheory

variable {ι : Type*} {α : ι → Type*} {C : ∀ i, Set (Set (α i))}

/-- A condition `x i ∈ t` with `t ∈ C i` on a single coordinate is a square cylinder, if no
`C j` is empty. -/
theorem eval_preimage_mem_squareCylinders (hne : ∀ i, (C i).Nonempty) {i : ι} {t : Set (α i)}
    (ht : t ∈ C i) : eval i ⁻¹' t ∈ squareCylinders C := by
  classical
  choose u hu using hne
  refine ⟨{i}, update u i t, fun j _ ↦ ?_, by simp⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using ht
  · simpa [hj] using hu j

/-- The square cylinders over semirings of sets which contain the whole spaces form a semiring of
sets. The index type has to be nonempty, since otherwise the empty set is not a square cylinder. -/
theorem isSetSemiring_squareCylinders [Nonempty ι] (hC : ∀ i, IsSetSemiring (C i))
    (huniv : ∀ i, univ ∈ C i) : IsSetSemiring (squareCylinders C) := by
  classical
  have hne : ∀ i, (C i).Nonempty := fun i ↦ ⟨univ, huniv i⟩
  have hempty : ∅ ∈ squareCylinders C :=
    eval_preimage_mem_squareCylinders hne (hC (Classical.arbitrary ι)).empty_mem
  have hinter : ∀ S ∈ squareCylinders C, ∀ T ∈ squareCylinders C,
      S ∩ T ∈ squareCylinders C := fun S hS T hT ↦ by
    rcases (S ∩ T).eq_empty_or_nonempty with h | h
    · exact h ▸ hempty
    · exact isPiSystem_squareCylinders (fun i ↦ (hC i).isPiSystem) huniv S hS T hT h
  refine ⟨hempty, hinter, ?_⟩
  rintro S hS _ ⟨s, t, ht, rfl⟩
  -- remove the conditions of the second cylinder one coordinate at a time
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert i s _ ih =>
    obtain ⟨I, hIC, hI, hSI⟩ := ih
    obtain ⟨K, hKC, hK, htK⟩ := (hC i).sdiff_eq_sUnion' univ (huniv i) (t i) (ht i (mem_univ i))
    let S' : Set (∀ i, α i) := S ∩ (s : Set ι).pi t
    have hS' : S' ∈ squareCylinders C := hinter S hS _ ⟨s, t, ht, rfl⟩
    refine ⟨I ∪ K.image fun k ↦ S' ∩ eval i ⁻¹' k, ?_, ?_, ?_⟩
    · rw [Finset.coe_union, Finset.coe_image]
      refine union_subset hIC (image_subset_iff.2 fun k hk ↦ ?_)
      exact hinter _ hS' _ (eval_preimage_mem_squareCylinders hne (hKC hk))
    · rw [Finset.coe_union, Finset.coe_image, pairwiseDisjoint_union]
      refine ⟨hI, ?_, ?_⟩
      · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ hkl
        exact ((hK hk hl fun h ↦ hkl (h ▸ rfl)).preimage (eval i)).mono inter_subset_right
          inter_subset_right
      · rintro a ha _ ⟨k, -, rfl⟩ -
        have haS : a ⊆ S \ (s : Set ι).pi t := hSI ▸ subset_sUnion_of_mem ha
        exact disjoint_left.2 fun x hxa hx ↦ (haS hxa).2 hx.1.2
    · ext x
      have hxI : x ∈ S \ (s : Set ι).pi t ↔ ∃ a ∈ I, x ∈ a := by simp [hSI]
      have hxK : x i ∉ t i ↔ ∃ k ∈ K, x i ∈ k := by simpa using Set.ext_iff.1 htK (x i)
      have hxS' : (∃ k ∈ K, x ∈ S' ∧ x i ∈ k) ↔ x ∈ S' ∧ x i ∉ t i := by grind
      have hxU : x ∈ ⋃₀ ((I ∪ K.image fun k ↦ S' ∩ eval i ⁻¹' k : Finset _) : Set (Set _)) ↔
          (∃ a ∈ I, x ∈ a) ∨ ∃ k ∈ K, x ∈ S' ∧ x i ∈ k := by
        simp [or_and_right, exists_or]
      -- a point of `S` outside the new cylinder violates a condition in `s`, or else the one at `i`
      rw [hxU, ← hxI, hxS', Finset.coe_insert, insert_pi]
      simp only [S', mem_sdiff, mem_inter_iff, mem_preimage, eval]
      tauto

/-- If each `C i` is nonempty and generates the σ-algebra on `α i`, then the square cylinders over
`C` generate the product σ-algebra. -/
theorem generateFrom_squareCylinders_of_generateFrom [m : ∀ i, MeasurableSpace (α i)]
    (hgen : ∀ i, m i = MeasurableSpace.generateFrom (C i)) (hne : ∀ i, (C i).Nonempty) :
    MeasurableSpace.generateFrom (squareCylinders C) = MeasurableSpace.pi := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (iSup_le fun i ↦ ?_)
  · rintro _ ⟨s, t, ht, rfl⟩
    exact .pi s.countable_toSet fun i _ ↦
      hgen i ▸ MeasurableSpace.measurableSet_generateFrom (ht i (mem_univ i))
  · rw [hgen i, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono (image_subset_iff.2 fun t ht ↦ ?_)
    exact eval_preimage_mem_squareCylinders hne ht

/-- A finite measure on a product space is finite on the whole space, which is a square cylinder if
each `C i` contains the whole space. So the square cylinders contain sets of finite measure spanning
the product space. -/
@[expose, simps]
def Measure.finiteSpanningSetsInSquareCylinders [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i, α i)) [IsFiniteMeasure μ] (huniv : ∀ i, univ ∈ C i) :
    μ.FiniteSpanningSetsIn (squareCylinders C) where
  set _ := univ
  set_mem _ := ⟨∅, fun _ ↦ univ, fun i _ ↦ huniv i, by simp⟩
  finite _ := measure_lt_top _ _
  spanning := iUnion_const _

end MeasureTheory
