/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
import TauCeti.Combinatorics.Enumerative.Composition

/-!
# Counting compositions by length

The proper partial sums of a composition of `n` mark the gaps between successive blocks.
Choosing `k - 1` of the `n - 1` gaps gives a composition with `k` parts
(`TauCeti.exists_equiv_composition_powersetCard`), hence the binomial count
(`TauCeti.card_composition_length`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, §1.2 (compositions by number of parts).
-/

public section

open Finset

namespace TauCeti

private theorem mem_image_sizeUpTo_iff {n : ℕ} (c : Composition n) {j : Fin n} (hj : 0 < j.val) :
    j.val ∈ (Icc 1 (c.length - 1)).image c.sizeUpTo ↔ j.castSucc ∈ c.boundaries := by
  rw [c.mem_boundaries_iff, Fin.val_castSucc, mem_image]
  refine ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, ?_⟩
  rintro ⟨i, hi⟩
  have hi₀ : i ≠ 0 := by rintro rfl; rw [c.sizeUpTo_zero] at hi; omega
  have hi₁ : i < c.length := lt_of_not_ge fun h =>
    j.isLt.ne (hi.symm.trans (c.sizeUpTo_ofLength_le i h))
  exact ⟨i, mem_Icc.mpr (by omega), hi⟩

private theorem card_image_sizeUpTo {n : ℕ} (c : Composition n) :
    #((Icc 1 (c.length - 1)).image c.sizeUpTo) = c.length - 1 := by
  rw [card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro i hi j hj hij
  have hi' := (mem_Icc.mp hi).2
  have hj' := (mem_Icc.mp hj).2
  have hb : c.boundary ⟨i, by omega⟩ = c.boundary ⟨j, by omega⟩ :=
    Fin.ext (by simpa only [Composition.val_boundary] using hij)
  exact congrArg Fin.val (c.boundary.injective hb)

/-- The proper partial sums identify compositions of `n` into `k` positive parts with
the `(k - 1)`-element subsets of `{1, …, n - 1}`. -/
theorem exists_equiv_composition_powersetCard {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ e : {c : Composition n // c.length = k} ≃ powersetCard (k - 1) (Icc 1 (n - 1)),
      ∀ c, (e c : Finset ℕ) = (Icc 1 (k - 1)).image c.val.sizeUpTo := by
  let f : Composition n → ↥(Icc 1 (n - 1)).powerset := fun c =>
    ⟨(Icc 1 (c.length - 1)).image c.sizeUpTo, mem_powerset.mpr (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
      have h := c.sizeUpTo_strict_mono (i := i) (by omega)
      have := c.sizeUpTo_le (i + 1)
      exact mem_Icc.mpr ⟨hi₀.trans (c.le_sizeUpTo (by omega)), by omega⟩)⟩
  have hf : Function.Injective f := by
    intro c d h
    have h' : (Icc 1 (c.length - 1)).image c.sizeUpTo = (Icc 1 (d.length - 1)).image d.sizeUpTo :=
      congrArg Subtype.val h
    refine Composition.eq_of_forall_castSucc_mem_boundaries_iff fun i j hij => ?_
    have hj : 0 < j.val := by omega
    rw [← mem_image_sizeUpTo_iff c hj, ← mem_image_sizeUpTo_iff d hj, h']
  -- Both sides have cardinality `2 ^ (n - 1)`, so injectivity gives the unrestricted bijection.
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp [composition_card]⟩)
  have he (c : Composition n) : (e c : Finset ℕ) = (Icc 1 (c.length - 1)).image c.sizeUpTo := rfl
  -- Restrict to the compositions with exactly `k - 1` interior boundaries.
  refine ⟨(e.subtypeEquiv ?_).trans (Equiv.subtypeSubtypeEquivSubtype
    (fun h => mem_powerset.mpr (mem_powersetCard.mp h).1)), ?_⟩
  · intro c
    rw [mem_powersetCard, and_iff_right (mem_powerset.mp (e c).property), he, card_image_sizeUpTo]
    have := c.length_pos_of_pos hn
    omega
  · intro c
    simp only [Equiv.trans_apply, Equiv.subtypeSubtypeEquivSubtype_apply_coe,
      Equiv.subtypeEquiv_apply, he, c.property]

/-- There are `(n - 1).choose (k - 1)` compositions of `n ≥ 1` into `k ≥ 1` positive parts. -/
theorem card_composition_length {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    #{c : Composition n | c.length = k} = (n - 1).choose (k - 1) := by
  obtain ⟨e, _⟩ := exists_equiv_composition_powersetCard hn hk
  simpa only [Fintype.card_subtype, Fintype.card_coe, card_powersetCard, Nat.card_Icc,
    Nat.add_sub_cancel] using Fintype.card_congr e

end TauCeti
