/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import TauCeti.Data.Nat.Choose.Monotone

/-!
# Bollobás's set-pairs inequality

Let `A i` and `B i`, for `i` in a finite index set, be finite sets such that `A i` and `B i` are
disjoint for every `i`, while `A i` meets `B j` whenever `i ≠ j`. Bollobás's inequality says that
`∑ i, 1 / C(#(A i) + #(B i), #(A i)) ≤ 1`. In particular, if every `A i` has at most `a` elements
and every `B i` has at most `b` elements, there are at most `C(a + b, a)` indices.

## Main results

* `Finset.sum_inv_choose_le_one`: Bollobás's inequality for pairs indexed by a finset.
* `Fintype.sum_inv_choose_le_one`: the same for pairs indexed by a finite type, such as `Fin m`.
* `Finset.card_le_choose_of_card_le`: at most `C(a + b, a)` pairs when every `A i` has at most `a`
  and every `B i` at most `b` elements.

## References

* B. Bollobás, *On generalized graphs*, Acta Math. Acad. Sci. Hungar. 16 (1965), 447–452.
* J. O'Neill and J. Verstraëte, *Bollobás-type inequalities on set k-tuples*, arXiv:1812.00537,
  Theorem 1.
-/

public section

namespace Finset

variable {𝕜 ι β : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq β]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- The averaging identity behind Bollobás's inequality: for disjoint `A` and nonempty `B`
contained in `U`, the weights of the pairs `(A, B \ {x})` over `x ∈ U \ A` add up to `#U` times
the weight of `(A, B)`. -/
private lemma sum_sdiff_inv_choose_add_card_erase [CharZero 𝕜] {U A B : Finset β} (hA : A ⊆ U)
    (hB : B ⊆ U) (hAB : Disjoint A B) (hBne : B.Nonempty) :
    ∑ x ∈ U \ A, ((#A + #(B.erase x)).choose #A : 𝕜)⁻¹ =
      #U * ((#A + #B).choose #A : 𝕜)⁻¹ := by
  obtain ⟨b, hb⟩ : ∃ b, #B = b + 1 := ⟨#B - 1, by have := hBne.card_pos; omega⟩
  -- Split `U \ A` into `B`, where removing `x` lowers `#B` by one, and `(U \ A) \ B`, where it
  -- changes nothing.
  have hBUA : B ⊆ U \ A := subset_sdiff.mpr ⟨hB, hAB.symm⟩
  have h₁ : ∀ x ∈ B, ((#A + #(B.erase x)).choose #A : 𝕜)⁻¹ = ((#A + b).choose #A : 𝕜)⁻¹ :=
    fun x hx ↦ by rw [card_erase_of_mem hx, hb, Nat.add_sub_cancel]
  have h₂ : ∀ x ∈ (U \ A) \ B, ((#A + #(B.erase x)).choose #A : 𝕜)⁻¹ =
      ((#A + #B).choose #A : 𝕜)⁻¹ :=
    fun x hx ↦ by rw [erase_eq_of_notMem (mem_sdiff.1 hx).2]
  rw [← sum_sdiff hBUA, sum_congr rfl h₁, sum_congr rfl h₂]
  -- Counting the terms of the two sums, it remains to see that
  -- `(b + 1) / C(a + b, a) = (a + b + 1) / C(a + b + 1, a)`.
  have key : ((b : 𝕜) + 1) * ((#A + b).choose #A : 𝕜)⁻¹ =
      (#A + (b + 1) : 𝕜) * ((#A + (b + 1)).choose #A : 𝕜)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv,
      div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')]
    have h : (b + 1) * (#A + (b + 1)).choose #A = (#A + (b + 1)) * (#A + b).choose #A := by
      have := Nat.choose_mul_succ_eq (#A + b) #A
      rw [show #A + b + 1 - #A = b + 1 by omega] at this
      rw [← add_assoc, mul_comm, ← this, mul_comm]
    exact_mod_cast h
  simp [← card_sdiff_add_card_eq_card hA, ← card_sdiff_add_card_eq_card hBUA, hb, key]
  ring

/-- **Bollobás's set-pairs inequality.** Let `A i` and `B i`, for `i ∈ s`, be finite sets such
that `A i` and `B i` are disjoint for every `i`, while `A i` meets `B j` whenever `i ≠ j`. Then
the numbers `1 / C(#(A i) + #(B i), #(A i))` add up to at most `1`. -/
theorem sum_inv_choose_le_one (s : Finset ι) (A B : ι → Finset β)
    (hdisj : ∀ i ∈ s, Disjoint (A i) (B i))
    (hmeet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ B j).Nonempty) :
    ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 := by
  -- Induction on a finite set `U` containing all the sets, generalizing the family.
  suffices h : ∀ (U : Finset β) (s : Finset ι) (B : ι → Finset β), (∀ i ∈ s, A i ⊆ U) →
      (∀ i ∈ s, B i ⊆ U) → (∀ i ∈ s, Disjoint (A i) (B i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ B j).Nonempty) →
      ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 from
    h (s.biUnion fun i ↦ A i ∪ B i) s B
      (fun i hi ↦ subset_union_left.trans (subset_biUnion_of_mem (fun i ↦ A i ∪ B i) hi))
      (fun i hi ↦ subset_union_right.trans (subset_biUnion_of_mem (fun i ↦ A i ∪ B i) hi))
      hdisj hmeet
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  intro s B hA hB hdisj hmeet
  -- If some `B i` is empty, no `A j` with `j ≠ i` can meet it, so `i` is the only index, of
  -- weight `1`.
  by_cases hempty : ∃ i ∈ s, B i = ∅
  · obtain ⟨i, hi, hBi⟩ := hempty
    rw [sum_eq_single_of_mem i hi fun j hj hji ↦ absurd (hmeet j hj i hi hji) (by simp [hBi])]
    simp [hBi]
  have hne : ∀ i ∈ s, (B i).Nonempty :=
    fun i hi ↦ ne_empty_iff_nonempty.mp fun h ↦ hempty ⟨i, hi, h⟩
  obtain rfl | ⟨i₀, hi₀⟩ := s.eq_empty_or_nonempty
  · simp
  have hU : (0 : 𝕜) < #U := by exact_mod_cast card_pos.mpr ((hne i₀ hi₀).mono (hB i₀ hi₀))
  refine le_of_mul_le_mul_left ?_ hU
  calc (#U : 𝕜) * ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹
      = ∑ i ∈ s, ∑ x ∈ U \ A i, ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi ↦ (sum_sdiff_inv_choose_add_card_erase (hA i hi) (hB i hi)
          (hdisj i hi) (hne i hi)).symm
    _ = ∑ x ∈ U, ∑ i ∈ s with x ∉ A i,
          ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ :=
        sum_comm' fun i x ↦ by simp only [mem_sdiff, mem_filter]; tauto
    _ ≤ ∑ x ∈ U, 1 := by
        -- For each `x ∈ U`, the pairs `(A i, B i \ {x})` with `x ∉ A i` lie in `U \ {x}`.
        refine sum_le_sum fun x hx ↦ ih (U.erase x) (erase_ssubset hx) _ _ (fun i hi ↦ ?_)
          (fun i hi ↦ ?_) (fun i hi ↦ ?_) fun i hi j hj hij ↦ ?_ <;> rw [mem_filter] at hi
        · exact subset_erase.mpr ⟨hA i hi.1, hi.2⟩
        · exact erase_subset_erase x (hB i hi.1)
        · exact (hdisj i hi.1).mono_right (erase_subset x (B i))
        · obtain ⟨y, hy⟩ := hmeet i hi.1 j (mem_filter.mp hj).1 hij
          obtain ⟨hyA, hyB⟩ := mem_inter.mp hy
          exact ⟨y, mem_inter.mpr ⟨hyA, mem_erase.mpr ⟨fun h ↦ hi.2 (h ▸ hyA), hyB⟩⟩⟩
    _ = #U * 1 := by simp

/-- If every `A i` has at most `a` and every `B i` at most `b` elements, with `A i` and `B i`
disjoint for every `i` and `A i` meeting `B j` whenever `i ≠ j`, there are at most `C(a + b, a)`
indices. -/
theorem card_le_choose_of_card_le (s : Finset ι) (A B : ι → Finset β) {a b : ℕ}
    (hA : ∀ i ∈ s, #(A i) ≤ a) (hB : ∀ i ∈ s, #(B i) ≤ b)
    (hdisj : ∀ i ∈ s, Disjoint (A i) (B i))
    (hmeet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ B j).Nonempty) :
    #s ≤ (a + b).choose a := by
  have hpos : (0 : ℚ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  -- Each weight is at least `1 / C(a + b, a)`, since `C(x + y, x)` grows with `x` and `y`.
  have hle : ∀ i ∈ s, (((a + b).choose a : ℕ) : ℚ)⁻¹ ≤ ((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹ :=
    fun i hi ↦ inv_anti₀ (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_add_le_choose_add (hA i hi) (hB i hi))
  have := (sum_le_sum hle).trans (sum_inv_choose_le_one (𝕜 := ℚ) s A B hdisj hmeet)
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hpos] at this
  exact_mod_cast this

end Finset

namespace Fintype

open Finset

variable {𝕜 ι β : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq β]
  [Fintype ι]

/-- **Bollobás's set-pairs inequality**, for pairs indexed by a finite type such as `Fin m`. Let
`A i` and `B i` be finite sets such that `A i` and `B i` are disjoint for every `i`, while `A i`
meets `B j` whenever `i ≠ j`. Then the numbers `1 / C(#(A i) + #(B i), #(A i))` add up to at
most `1`. -/
theorem sum_inv_choose_le_one (A B : ι → Finset β) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hmeet : ∀ i j, i ≠ j → (A i ∩ B j).Nonempty) :
    ∑ i, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 :=
  Finset.sum_inv_choose_le_one _ A B (fun i _ ↦ hdisj i) fun i _ j _ ↦ hmeet i j

end Fintype
