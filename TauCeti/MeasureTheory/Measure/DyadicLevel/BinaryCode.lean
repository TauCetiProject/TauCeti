/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Data.Fin.Tuple.PrefixCode
import TauCeti.Data.Fintype.BigOperators
import TauCeti.MeasureTheory.Measure.Partition

/-!
# Binary codes for refining dyadic partitions

Let `D j` be a partition of a measure space into `2 ^ k j` measurable cells of mass `2⁻¹ ^ k j`,
as for the levels of a dyadic filtration (`TauCeti.DyadicLevel`), such that every cell of `D i` is
almost everywhere a union of cells of `D j` for `i ≤ j`. Then each cell of `D j` lies almost
everywhere in a unique cell of `D i`, its ancestor, and the cells of the finest level `D n` can be
coded by binary words of length `k n` whose first `k i` letters determine the ancestor in `D i`
(`TauCeti.exists_ancestor_binaryCode`).

For a partition into `2 ^ K` cells of mass `2⁻¹ ^ K` coded by binary words of length `K`, the
letters of the code of the cell containing a point are measurable bits. For `j ≤ K`, the points
whose first `j` bits are prescribed form a prefix cell of mass `2⁻¹ ^ j`
(`TauCeti.exists_bit_of_equiv`), so the first `K` bits behave like `K` fair coin tosses.

## Main results

* `TauCeti.exists_ancestor_binaryCode`: ancestors of the cells of refining dyadic partitions and a
  binary code of the finest cells compatible with them.
* `TauCeti.exists_bit_of_equiv`: measurable bits coding a partition into `2 ^ K` cells of mass
  `2⁻¹ ^ K`, with prefix cells of mass `2⁻¹ ^ j`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.6.
-/

public section

open MeasureTheory Set Filter Finset
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Ancestors and binary codes for a refining sequence of dyadic partitions.** Let `D j` be a
partition of the space into `2 ^ k j` measurable cells of mass `2⁻¹ ^ k j`, such that each cell of
`D i` is almost everywhere a union of cells of `D j` for `i ≤ j`. Then `k` is monotone, each cell of
`D j` lies almost everywhere in a cell `anc i j a` of `D i`, and the cells of `D n` are coded by
binary words of length `k n` whose first `k i` letters determine the ancestor in `D i`. -/
theorem exists_ancestor_binaryCode {k : ℕ → ℕ} {D : ∀ j, Fin (2 ^ k j) → Set Ω}
    (hDm : ∀ j i, MeasurableSet (D j i)) (hμ : ∀ j i, μ (D j i) = 2⁻¹ ^ k j)
    (hdisj : ∀ j, Pairwise (Function.onFun Disjoint (D j))) (hcover : ∀ j, ⋃ i, D j i = univ)
    (hrefine : ∀ i j, i ≤ j → ∀ b, ∃ J : Set (Fin (2 ^ k j)), D i b =ᵐ[μ] ⋃ a ∈ J, D j a)
    (n : ℕ) :
    Monotone k ∧ ∃ anc : ∀ i j, Fin (2 ^ k j) → Fin (2 ^ k i),
      (∀ i j, i ≤ j → ∀ a, D j a ≤ᵐ[μ] D i (anc i j a)) ∧
      ∃ c : Fin (2 ^ k n) ≃ (Fin (k n) → Bool), ∀ i ≤ n, ∀ a b,
        anc i n a = anc i n b ↔ ∀ t : Fin (k n), (t : ℕ) < k i → c a t = c b t := by
  classical
  have hpos (j i) : μ (D j i) ≠ 0 := by simp [hμ]
  have hex (i j : ℕ) (a : Fin (2 ^ k j)) : ∃ b : Fin (2 ^ k i), i ≤ j → D j a ≤ᵐ[μ] D i b := by
    by_cases hij : i ≤ j
    · obtain ⟨b, hb⟩ := exists_ae_subset_of_forall_ae_eq_biUnion
        (EventuallyEqSet.of_eq (hcover i)) (hdisj j) (hrefine i j hij) (hpos j a)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨⟨0, Nat.two_pow_pos _⟩, fun h => absurd h hij⟩
  choose anc hanc using hex
  -- The ancestor is unique: two cells of `D i` containing a cell of positive mass meet.
  have huniq {i j : ℕ} (hij : i ≤ j) {a b} (h : D j a ≤ᵐ[μ] D i b) : anc i j a = b := by
    by_contra hne
    have := ((hdisj i hne).aedisjoint (μ := μ)).mono_ae (hanc i j a hij) h
    exact hpos j a (by rwa [AEDisjoint, Set.inter_self] at this)
  -- A cell of level `i` is almost everywhere the union of its `2 ^ (k j - k i)` descendants.
  have hcard {i j : ℕ} (hij : i ≤ j) (b) :
      k i ≤ k j ∧ Nat.card {a // anc i j a = b} = 2 ^ (k j - k i) := by
    refine ENNReal.le_and_eq_two_pow_sub_of_natCast_mul_inv_two_pow_eq ?_
    -- Index the descendants by a finset, so that `measure_biUnion_finset` applies.
    set S : Finset (Fin (2 ^ k j)) := {a | anc i j a = b}
    have hS : ⋃ a ∈ anc i j ⁻¹' {b}, D j a = ⋃ a ∈ S, D j a := by simp [S]
    rw [← hμ i b, measure_congr (ae_eq_biUnion_preimage_of_ae_subset (hdisj i)
      (EventuallyEqSet.of_eq (hcover j)) (fun a => hanc i j a hij) b), hS,
      measure_biUnion_finset (fun a _ a' _ h => hdisj j h) (fun a _ => hDm j a)]
    simp [S, hμ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hk : Monotone k :=
    monotone_nat_of_le_succ fun j => (hcard j.le_succ ⟨0, Nat.two_pow_pos _⟩).1
  refine ⟨hk, anc, fun i j hij a => hanc i j a hij,
    exists_binaryCode_of_card_fiber (A := fun j => Fin (2 ^ k j)) k n (fun i j _ _ => anc i j)
      (by simp) (fun j _ => hk j.le_succ) (fun a => huniq le_rfl EventuallySubset.rfl)
      (fun i j hij _ a => huniq (hij.trans j.le_succ)
        ((hanc j (j + 1) a j.le_succ).trans (hanc i j _ hij)))
      (fun j _ b => (hcard j.le_succ b).2)⟩

/-- **Bits from a binary code of a finite partition.** Let `idx` send each point to the cell of a
partition into `2 ^ K` cells of mass `2⁻¹ ^ K`, and let `c` code the cells by binary words of
length `K`. The letters of the code of the cell of a point are measurable bits; the points whose
first `j ≤ K` bits agree with those of `ω` are the points whose cell codes agree with that of `ω`
in the first `j` letters, and each prefix cell of length `j` has mass `2⁻¹ ^ j`. -/
theorem exists_bit_of_equiv {K : ℕ} {idx : Ω → Fin (2 ^ K)} (hidxm : Measurable idx)
    (hμ : ∀ a, μ (idx ⁻¹' {a}) = 2⁻¹ ^ K) (c : Fin (2 ^ K) ≃ (Fin K → Bool)) :
    ∃ bit : ℕ → Ω → Bool, (∀ t, Measurable (bit t)) ∧
      (∀ j (hj : j ≤ K) ω, {x | ∀ t : Fin j, bit t x = bit t ω} =
        {x | ∀ t : Fin j, c (idx x) (Fin.castLE hj t) = c (idx ω) (Fin.castLE hj t)}) ∧
      ∀ j ≤ K, ∀ e : Fin j → Bool, μ {ω | ∀ t : Fin j, bit t ω = e t} = 2⁻¹ ^ j := by
  classical
  obtain ⟨bit, hbitm, hbit⟩ : ∃ bit : ℕ → Ω → Bool, (∀ t, Measurable (bit t)) ∧
      ∀ j (hj : j ≤ K) (t : Fin j) ω, bit t ω = c (idx ω) (Fin.castLE hj t) := by
    refine ⟨fun t ω => if ht : t < K then c (idx ω) ⟨t, ht⟩ else false, fun t =>
      (Measurable.of_discrete (f := fun a : Fin (2 ^ K) =>
        if ht : t < K then c a ⟨t, ht⟩ else false)).comp hidxm, fun j hj t ω => ?_⟩
    simp only [t.isLt.trans_le hj, dite_true]
    exact congrArg _ (Fin.ext (Fin.val_castLE hj t).symm)
  refine ⟨bit, hbitm, fun j hj ω => ?_, fun j hj e => ?_⟩
  · ext x
    simp only [mem_ofPred_eq, hbit j hj]
  -- A prefix cell is the union of the `2 ^ (K - j)` cells whose codes extend the prefix.
  set S : Finset (Fin (2 ^ K)) := {a | ∀ t, c a (Fin.castLE hj t) = e t}
  have hcell : {ω | ∀ t : Fin j, bit t ω = e t} = idx ⁻¹' S := by
    ext ω
    simp [S, hbit j hj]
  -- Through `c`, the codes extending `e` are the words with prescribed first `j` letters, and
  -- these are counted as maps prescribed on the image of `Fin.castLE hj`.
  let e' : Fin K → Bool := fun s => if h : (s : ℕ) < j then e ⟨s, h⟩ else false
  have hS : #S = 2 ^ (K - j) := by
    have h := Fintype.card_filter_piFinset_forall_eq_of_forall_mem
      (fun _ : Fin K => (univ : Finset Bool)) (univ.map (Fin.castLEEmb hj)) (a := fun s _ => e' s)
      fun _ _ => mem_univ _
    simp only [Finset.card_univ, Fintype.card_bool, prod_const, card_univ_sdiff, card_map,
      Fintype.card_fin] at h
    rw [← h, ← Finset.card_map c.toEmbedding]
    congr 1
    ext v
    simp [S, Finset.mem_map_equiv, e']
  rw [hcell, ← sum_measure_preimage_singleton _ fun a _ => hidxm (measurableSet_singleton a)]
  simp only [hμ, Finset.sum_const, nsmul_eq_mul, hS, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.pow_sub_mul_inv_pow two_ne_zero ENNReal.ofNat_ne_top hj

end TauCeti
