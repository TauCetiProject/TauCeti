/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.Order.CountableSupClosed
import Mathlib.Logic.Encodable.Lattice

/-!
# Semirings of sets: preimages and countable disjoint unions

The preimages of the members of a semiring of sets under a fixed map form a semiring of sets.
A countable union of members of a semiring of sets is also a countable union of *pairwise disjoint*
members.

## Main results

* `MeasureTheory.IsSetSemiring.comap`: preimages under a map form a semiring of sets.
* `MeasureTheory.IsSetSemiring.mem_countableSupClosure_iff_pairwise_disjoint`: the countable
  unions of members of a semiring of sets are the countable disjoint unions of members.

## References

* O. Kallenberg, *Foundations of Modern Probability*, Chapter 1.
-/

public section

open Set Function

namespace MeasureTheory.IsSetSemiring

variable {α β : Type*} {C : Set (Set α)}

/-- The preimages under a map `f` of the members of a semiring of sets form a semiring of sets. -/
theorem comap (hC : IsSetSemiring C) (f : β → α) :
    IsSetSemiring ((f ⁻¹' ·) '' C) where
  empty_mem := ⟨∅, hC.empty_mem, preimage_empty⟩
  inter_mem := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact ⟨s ∩ t, hC.inter_mem s hs t ht, preimage_inter⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    obtain ⟨I, hIC, hI, hst⟩ := hC.sdiff_eq_sUnion' s hs t ht
    refine ⟨I.image (f ⁻¹' ·), ?_, ?_, ?_⟩
    · rw [Finset.coe_image]
      exact image_mono hIC
    · rw [Finset.coe_image]
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      exact (hI hu hv fun h ↦ huv (h ▸ rfl)).preimage f
    · rw [← preimage_sdiff, hst, Finset.coe_image, sUnion_image, preimage_sUnion]

/-- A set is a countable union of members of a semiring of sets if and only if it is the union of a
sequence of pairwise disjoint members. -/
theorem mem_countableSupClosure_iff_pairwise_disjoint (hC : IsSetSemiring C) {s : Set α} :
    s ∈ countableSupClosure C ↔
      ∃ t : ℕ → Set α, (∀ n, t n ∈ C) ∧ Pairwise (Disjoint on t) ∧ ⋃ n, t n = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨t, ht, _, hts⟩ ↦ mem_countableSupClosure_iff_iSup.2 ⟨t, ht, hts⟩⟩
  obtain ⟨t, ht, rfl⟩ := mem_countableSupClosure_iff_iSup.1 hs
  -- the disjointed sets lie in the generated ring, so each is a finite disjoint union of members
  choose P hP using fun n ↦ hC.mem_supClosure_iff.1
    (hC.isSetRing_supClosure.disjointed_mem (fun i ↦ subset_supClosure (ht i)) n)
  let u : (Σ n, (P n).parts) → Set α := fun i ↦ i.2
  have hu : Pairwise (Disjoint on u) := by
    rintro ⟨m, a, ha⟩ ⟨n, b, hb⟩ hne
    rcases eq_or_ne m n with rfl | hmn
    · exact (P m).disjoint ha hb fun h ↦ hne (by simp_all)
    · exact (disjoint_disjointed t hmn).mono ((P m).le ha) ((P n).le hb)
  have := Encodable.ofCountable (Σ n, (P n).parts)
  refine ⟨fun k ↦ ⋃ i ∈ Encodable.decode₂ _ k, u i, fun k ↦
    Encodable.iUnion_decode₂_cases (C := (· ∈ C)) hC.empty_mem fun i ↦ hP i.1 i.2.property,
    Encodable.iUnion_decode₂_disjoint_on hu, ?_⟩
  rw [Encodable.iUnion_decode₂, iSup_eq_iUnion, ← iUnion_disjointed (f := t), iUnion_sigma]
  refine iUnion_congr fun n ↦ ?_
  exact sUnion_eq_iUnion.symm.trans ((Finset.sup_id_set_eq_sUnion _).symm.trans (P n).sup_parts)

end MeasureTheory.IsSetSemiring
