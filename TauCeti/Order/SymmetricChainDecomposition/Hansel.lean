/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SymmetricChainDecomposition.Boolean
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Order.Preorder.Finite

/-!
# Hansel's complement property and counting argument

For three consecutive subsets `A ⊂ B ⊂ C` in a part of the fixed Boolean symmetric chain
decomposition, the alternate middle subset `A ∪ (C \ B)` belongs to a part with two fewer
elements. This permits counting monotone Boolean functions by processing shorter parts first.

The proof follows the recursive hook construction. A triple entirely on one horizontal arm
inherits the property from the previous dimension. The triple turning the corner of a hook
has its alternate middle subset on the shorter hook over the same original part.

Hansel's counting argument is stated for an arbitrary partition of a finite partial order into
chains with the abstract form of this property: between any three consecutive elements `a < b < d`
of a part lies an element of a strictly smaller part. Such a partition has at most
`3 ^ #P.parts` monotone Boolean functions
(`Finpartition.natCard_monotone_bool_le_three_pow_card_parts`). For the Boolean decomposition this
gives the upper bound in Hansel's inequality for Dedekind numbers.

## Main results

* `Finpartition.natCard_monotone_bool_le_three_pow_card_parts`: a chain partition with the
  abstract complement property has at most `3 ^ #P.parts` monotone Boolean functions.
* `CovBy.card_part_booleanDecomposition_union_sdiff`: Hansel's complement property for the
  Boolean decomposition.

## References

* G. Hansel, *Sur le nombre des fonctions booléennes monotones de n variables*,
  C. R. Acad. Sci. Paris Sér. A–B 262 (1966), A1088–A1090.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- On a chain `c`, if `f` is false and `g` is true at some element, then the monotone function
`g` is false at fewer elements of `c` than `f`. -/
private theorem card_filter_eq_false_lt {f g : α → Bool} (hf : Monotone f) (hg : Monotone g)
    {c : Finset α} (hc : IsChain (· ≤ ·) (c : Set α)) {x : α} (hx : x ∈ c) (hfx : f x = false)
    (hgx : g x = true) : #{y ∈ c | g y = false} < #{y ∈ c | f y = false} := by
  refine card_lt_card ⟨fun y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    rcases hc.total hy.1 hx with hyx | hxy
    · simpa [hfx] using Bool.le_iff_imp.1 (hf hyx)
    · simpa [hy.2] using Bool.le_iff_imp.1 (hg hxy) hgx
  · simpa [hgx] using (mem_filter.1 (h (mem_filter.2 ⟨hx, hfx⟩))).2

/-- Let `c` be a part of a chain partition with the abstract complement property, and let `f`
and `g` be monotone Boolean functions agreeing on every strictly smaller part. Then `g` is false
at no more than two more elements of `c` than `f`. -/
private theorem card_filter_eq_false_le_add_two {P : Finpartition (univ : Finset α)}
    (hH : ∀ c ∈ P.parts, ∀ a ∈ c, ∀ b ∈ c, ∀ d ∈ c, a < b → b < d →
      (∀ z ∈ c, a < z → ¬z < b) → (∀ z ∈ c, b < z → ¬z < d) →
      ∃ x, a ≤ x ∧ x ≤ d ∧ #(P.part x) < #c)
    {f g : α → Bool} (hf : Monotone f) (hg : Monotone g) {c : Finset α} (hc : c ∈ P.parts)
    (hchain : IsChain (· ≤ ·) (c : Set α)) (hfg : ∀ x, #(P.part x) < #c → f x = g x) :
    #{x ∈ c | g x = false} ≤ #{x ∈ c | f x = false} + 2 := by
  by_contra! h
  -- The elements of `c` where `f` is true and `g` is false; there are at least three.
  set D := {x ∈ c | f x = true ∧ g x = false} with hD
  have hmem {x : α} : x ∈ D ↔ x ∈ c ∧ f x = true ∧ g x = false := by simp [hD]
  have hD3 : 3 ≤ #D := by
    have h₁ := le_card_sdiff {x ∈ c | f x = false} {x ∈ c | g x = false}
    have h₂ : {x ∈ c | g x = false} \ {x ∈ c | f x = false} ⊆ D := fun x hx ↦ by
      simp only [mem_sdiff, mem_filter, not_and, Bool.not_eq_false] at hx
      exact hmem.2 ⟨hx.1.1, hx.2 hx.1.1, hx.1.2⟩
    have := card_le_card h₂
    omega
  have htrue {x y : α} (hxy : x ≤ y) (hx : f x = true) : f y = true := Bool.le_iff_imp.1 (hf hxy) hx
  have hfalse {x y : α} (hxy : x ≤ y) (hy : g y = false) : g x = false := by
    simpa [hy] using Bool.le_iff_imp.1 (hg hxy)
  have hlt {x y : α} (hx : x ∈ c) (hy : y ∈ c) (hne : x ≠ y) (hyx : ¬y < x) : x < y :=
    lt_of_le_of_ne ((hchain.total hx hy).resolve_right fun h ↦ hyx (lt_of_le_of_ne h hne.symm)) hne
  -- The three least elements `A < B < C` of `D` are consecutive in `c`.
  obtain ⟨A, hA⟩ := Finset.exists_minimal (card_pos.1 (by omega : 0 < #D))
  have hA' := hmem.1 hA.prop
  obtain ⟨B, hB⟩ := Finset.exists_minimal (card_pos.1 (by rw [card_erase_of_mem hA.prop]; omega :
    0 < #(D.erase A)))
  obtain ⟨hBA, hBD⟩ := mem_erase.1 hB.prop
  have hB' := hmem.1 hBD
  obtain ⟨C, hC⟩ := Finset.exists_minimal (card_pos.1 (by
    rw [card_erase_of_mem hB.prop, card_erase_of_mem hA.prop]; omega : 0 < #((D.erase A).erase B)))
  obtain ⟨hCB, hCA, hCD⟩ := by simpa only [mem_erase] using hC.prop
  have hC' := hmem.1 hCD
  have hAB : A < B := hlt hA'.1 hB'.1 (Ne.symm hBA) fun h ↦ hA.not_lt hBD h
  have hBC : B < C := hlt hB'.1 hC'.1 (Ne.symm hCB) fun h ↦ hB.not_lt (mem_erase.2 ⟨hCA, hCD⟩) h
  obtain ⟨x, hAx, hxC, hx⟩ := hH c hc A hA'.1 B hB'.1 C hC'.1 hAB hBC
    (fun z hz hAz hzB ↦ hB.not_lt (mem_erase.2 ⟨hAz.ne', hmem.2
      ⟨hz, htrue hAz.le hA'.2.1, hfalse hzB.le hB'.2.2⟩⟩) hzB)
    (fun z hz hBz hzC ↦ hC.not_lt (mem_erase.2 ⟨hBz.ne', mem_erase.2 ⟨(hAB.trans hBz).ne',
      hmem.2 ⟨hz, htrue hBz.le hB'.2.1, hfalse hzC.le hC'.2.2⟩⟩⟩) hzC)
  have hgx : g x = true := hfg x hx ▸ htrue hAx hA'.2.1
  simp [hfalse hxC hC'.2.2] at hgx

/-- **Hansel's counting argument.** Let `P` be a partition of a finite partial order into chains
such that between any three consecutive elements `a < b < d` of a part `c` lies an element of a
part with fewer elements than `c`. Then there are at most `3 ^ #P.parts` monotone Boolean
functions. -/
theorem natCard_monotone_bool_le_three_pow_card_parts (P : Finpartition (univ : Finset α))
    (hchain : ∀ c ∈ P.parts, IsChain (· ≤ ·) (c : Set α))
    (hH : ∀ c ∈ P.parts, ∀ a ∈ c, ∀ b ∈ c, ∀ d ∈ c, a < b → b < d →
      (∀ z ∈ c, a < z → ¬z < b) → (∀ z ∈ c, b < z → ¬z < d) →
      ∃ x, a ≤ x ∧ x ≤ d ∧ #(P.part x) < #c) :
    Nat.card {f : α → Bool // Monotone f} ≤ 3 ^ #P.parts := by
  -- On each part, record the number of elements where `f` is false, modulo `3`.
  let Ψ : {f : α → Bool // Monotone f} → P.parts → Fin 3 := fun f c ↦
    ⟨#{x ∈ c.val | f.val x = false} % 3, Nat.mod_lt _ three_pos⟩
  have hΨ : Function.Injective Ψ := by
    intro f g hfg
    -- Show `f = g` on each part, by strong induction on the size of the part. Once `f = g` on
    -- the smaller parts, the false counts on the part differ by at most two and agree modulo
    -- three, so they are equal, and a monotone function on a chain is determined by its count.
    suffices ∀ k x, #(P.part x) = k → f.val x = g.val x from
      Subtype.ext (funext fun x ↦ this _ x rfl)
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro x rfl
      have hc := P.part_mem.2 (mem_univ x)
      have hagree (y : α) (hy : #(P.part y) < #(P.part x)) : f.val y = g.val y := ih _ hy y rfl
      have h₁ := card_filter_eq_false_le_add_two hH f.property g.property hc (hchain _ hc) hagree
      have h₂ := card_filter_eq_false_le_add_two hH g.property f.property hc (hchain _ hc)
        fun y hy ↦ (hagree y hy).symm
      have h₃ := congrArg Fin.val (congrFun hfg ⟨_, hc⟩)
      simp only [Ψ] at h₃
      have hx := P.mem_part_self.2 (mem_univ x)
      cases hfx : f.val x <;> cases hgx : g.val x
      · rfl
      · have := card_filter_eq_false_lt f.property g.property (hchain _ hc) hx hfx hgx
        omega
      · have := card_filter_eq_false_lt g.property f.property (hchain _ hc) hx hgx hfx
        omega
      · rfl
  calc Nat.card {f : α → Bool // Monotone f} ≤ Nat.card (P.parts → Fin 3) :=
        Nat.card_le_card_of_injective Ψ hΨ
    _ = 3 ^ #P.parts := by simp [Nat.card_eq_fintype_card]

end Finpartition

namespace TauCeti

private def binaryAlternate {n : ℕ} (x y z : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i ↦ if y i = z i then x i else z i

private theorem grade_binaryAlternate {n : ℕ} {x y z : Fin n → Fin 2}
    (hxy : x ≤ y) (hyz : y ≤ z) :
    grade ℕ (binaryAlternate x y z) + grade ℕ y = grade ℕ x + grade ℕ z := by
  simp only [Pi.grade_eq_sum, Fin.grade_eq_val, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := Fin.le_iff_val_le_val.1 (hxy i)
  have := Fin.le_iff_val_le_val.1 (hyz i)
  have := (x i).isLt
  have := (y i).isLt
  have := (z i).isLt
  simp only [binaryAlternate]
  split_ifs with h
  · rw [h]
  · have : (y i : ℕ) ≠ (z i : ℕ) := fun he ↦ h (Fin.ext he)
    omega

private theorem binary_hansel_same_last {n : ℕ} {x y z : Fin (n + 1) → Fin 2}
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hxyg : grade ℕ y = grade ℕ x + 1) (hyzg : grade ℕ z = grade ℕ y + 1)
    (hxl : x (Fin.last n) = y (Fin.last n)) (hyl : y (Fin.last n) = z (Fin.last n))
    (hz : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init z) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x))
    (hj : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).hookIndex
        (Fin.init z, z (Fin.last n)) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).hookIndex (Fin.init x, x (Fin.last n)))
    (hzsup : grade ℕ (Fin.init z) ≤
      ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x)).sup (grade ℕ))
    (ih : #((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part
        (binaryAlternate (Fin.init x) (Fin.init y) (Fin.init z))) + 2 =
      #((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x))) :
    #((deBruijnTengbergenKruyswijk (n + 1) fun _ ↦ 1).part (binaryAlternate x y z)) + 2 =
      #((deBruijnTengbergenKruyswijk (n + 1) fun _ ↦ 1).part x) := by
  have hwlast : binaryAlternate x y z (Fin.last n) = x (Fin.last n) := by
    simp [binaryAlternate, hyl]
  have hwinit : Fin.init (binaryAlternate x y z) =
      binaryAlternate (Fin.init x) (Fin.init y) (Fin.init z) := rfl
  have hcx := card_part_deBruijnTengbergenKruyswijk_succ (t := fun _ ↦ 1) x
  have hcw := card_part_deBruijnTengbergenKruyswijk_succ (t := fun _ ↦ 1) (binaryAlternate x y z)
  have hP := isSymmetricChainDecomposition_deBruijnTengbergenKruyswijk n fun _ ↦ 1
  have hsx := hP.card_add_rank_eq_two_mul_sup_grade_add_one
    ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part_mem.2 (mem_univ (Fin.init x)))
  have hsw := hP.card_add_rank_eq_two_mul_sup_grade_add_one
    ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part_mem.2
      (mem_univ (Fin.init (binaryAlternate x y z))))
  have hw := grade_binaryAlternate hxy hyz
  simp only [Pi.grade_eq_init_add_last, Fin.grade_eq_val] at hxyg hyzg hw
  simp only [Finpartition.hookIndex_apply, hz, hwlast] at hj hcx hcw
  rw [hwinit] at hsw hcw
  rw [hwinit, hwlast] at hw
  rw [hxl, hyl] at hxyg hcx hj hcw hw
  rw [hyl] at hyzg
  have := (z (Fin.last n)).isLt
  omega

private theorem binary_hansel_corner {n : ℕ} {x y z : Fin (n + 1) → Fin 2}
    (hxyg : grade ℕ y = grade ℕ x + 1) (hyzg : grade ℕ z = grade ℕ y + 1)
    (hy : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init y) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x))
    (hz : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init z) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x))
    (hzsup : grade ℕ (Fin.init z) ≤
      ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x)).sup (grade ℕ))
    (hxl : (x (Fin.last n) : ℕ) = 0) (hyl : (y (Fin.last n) : ℕ) = 0)
    (hzl : (z (Fin.last n) : ℕ) = 1) :
    #((deBruijnTengbergenKruyswijk (n + 1) fun _ ↦ 1).part (binaryAlternate x y z)) + 2 =
      #((deBruijnTengbergenKruyswijk (n + 1) fun _ ↦ 1).part x) := by
  simp only [Pi.grade_eq_init_add_last, Fin.grade_eq_val] at hxyg hyzg
  have hyz' : Fin.init y = Fin.init z :=
    (isSymmetricChainDecomposition_deBruijnTengbergenKruyswijk n fun _ ↦ 1).injOn_grade
      ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part_mem.2 (mem_univ (Fin.init x)))
      (hy ▸ (deBruijnTengbergenKruyswijk n fun _ ↦ 1).mem_part_self.2 (mem_univ _))
      (hz ▸ (deBruijnTengbergenKruyswijk n fun _ ↦ 1).mem_part_self.2 (mem_univ _)) (by omega)
  have hwinit : Fin.init (binaryAlternate x y z) = Fin.init x := by
    funext i
    have hi : y i.castSucc = z i.castSucc := congrFun hyz' i
    simp only [Fin.init, binaryAlternate, hi, ite_true]
  have hwlast : (binaryAlternate x y z (Fin.last n) : ℕ) = 1 := by
    have hne : y (Fin.last n) ≠ z (Fin.last n) := by omega
    simp [binaryAlternate, hne, hzl]
  have hcx := card_part_deBruijnTengbergenKruyswijk_succ (t := fun _ ↦ 1) x
  have hcw := card_part_deBruijnTengbergenKruyswijk_succ (t := fun _ ↦ 1) (binaryAlternate x y z)
  simp only [Finpartition.hookIndex_apply, hxl, hwinit, hwlast] at hcx hcw
  omega

private theorem binary_triple_first_last_eq {n : ℕ} {x y z : Fin (n + 1) → Fin 2}
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hxyg : grade ℕ y = grade ℕ x + 1) (hyzg : grade ℕ z = grade ℕ y + 1)
    (hy : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init y) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x))
    (hzsup : grade ℕ (Fin.init z) ≤
      ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x)).sup (grade ℕ))
    (hj : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).hookIndex
        (Fin.init y, y (Fin.last n)) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).hookIndex (Fin.init x, x (Fin.last n))) :
    x (Fin.last n) = y (Fin.last n) := by
  apply Fin.ext
  have := Fin.le_iff_val_le_val.1 (hxy (Fin.last n))
  have := Fin.le_iff_val_le_val.1 (hyz (Fin.last n))
  have := (x (Fin.last n)).isLt
  have := (y (Fin.last n)).isLt
  have := (z (Fin.last n)).isLt
  simp only [Pi.grade_eq_init_add_last, Fin.grade_eq_val] at hxyg hyzg
  simp only [Finpartition.hookIndex_apply, hy] at hj
  omega

private theorem binary_hansel (n : ℕ) {x y z : Fin n → Fin 2}
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hxyg : grade ℕ y = grade ℕ x + 1) (hyzg : grade ℕ z = grade ℕ y + 1)
    (hy : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part y =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part x)
    (hz : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part z =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part x) :
    #((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (binaryAlternate x y z)) + 2 =
      #((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part x) := by
  induction n with
  | zero => simp [Pi.grade_eq_sum] at hxyg
  | succ n ih =>
    have hm := (deBruijnTengbergenKruyswijk (n + 1) fun _ ↦ 1).part_mem.2 (mem_univ x)
    have hym := ((deBruijnTengbergenKruyswijk (n + 1) fun _ ↦ 1).part_eq_iff_mem hm).1 hy
    have hzm := ((deBruijnTengbergenKruyswijk (n + 1) fun _ ↦ 1).part_eq_iff_mem hm).1 hz
    rw [mem_part_deBruijnTengbergenKruyswijk_succ,
      Finpartition.mem_part_hookDecomposition] at hym hzm
    obtain ⟨hy', hjy⟩ := hym
    obtain ⟨hz', hjz⟩ := hzm
    have hzsup := le_sup (f := grade ℕ) (hz' ▸
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).mem_part_self.2 (mem_univ (Fin.init z)))
    have hxl := binary_triple_first_last_eq hxy hyz hxyg hyzg hy' hzsup hjy
    by_cases hyl : y (Fin.last n) = z (Fin.last n)
    · have hi := ih (x := Fin.init x) (y := Fin.init y) (z := Fin.init z)
        (fun i ↦ hxy i.castSucc) (fun i ↦ hyz i.castSucc)
        (by simpa only [Pi.grade_eq_init_add_last, hxl, add_right_comm _ _ 1,
          Nat.add_right_cancel_iff] using hxyg)
        (by simpa only [Pi.grade_eq_init_add_last, hyl, add_right_comm _ _ 1,
          Nat.add_right_cancel_iff] using hyzg) hy' hz'
      exact binary_hansel_same_last hxy hyz hxyg hyzg hxl hyl hz' hjz hzsup hi
    · have := Fin.le_iff_val_le_val.1 (hyz (Fin.last n))
      have := (y (Fin.last n)).isLt
      have := (z (Fin.last n)).isLt
      have hne : (y (Fin.last n) : ℕ) ≠ (z (Fin.last n) : ℕ) :=
        fun he ↦ hyl (Fin.ext he)
      have hyl0 : (y (Fin.last n) : ℕ) = 0 := by omega
      have hxl0 : (x (Fin.last n) : ℕ) = 0 := by rw [hxl, hyl0]
      have hzl1 : (z (Fin.last n) : ℕ) = 1 := by omega
      exact binary_hansel_corner hxyg hyzg hy' hz' hzsup hxl0 hyl0 hzl1

/-- **Hansel's complement property.** For three consecutive elements `A ⋖ B ⋖ C` of a part
of the fixed Boolean decomposition, the alternate middle subset `A ∪ (C \ B)` lies in a part
with exactly two fewer elements. -/
theorem _root_.CovBy.card_part_booleanDecomposition_union_sdiff {n : ℕ} {A B C : Finset (Fin n)}
    (hAB : A ⋖ B) (hBC : B ⋖ C)
    (hB : B ∈ (booleanDecomposition n).part A) (hC : C ∈ (booleanDecomposition n).part A) :
    #((booleanDecomposition n).part (A ∪ (C \ B))) + 2 =
      #((booleanDecomposition n).part A) := by
  have h₁ : A ⊆ B := hAB.le
  have h₂ : B ⊆ C := hBC.le
  have halt : finTwoOrderIso (A ∪ (C \ B)) =
      binaryAlternate (finTwoOrderIso A) (finTwoOrderIso B) (finTwoOrderIso C) := by
    funext i
    simp only [binaryAlternate, finTwoOrderIso_apply, mem_union, mem_sdiff]
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;>
      simp_all [Finset.subset_iff]
  rw [mem_part_booleanDecomposition] at hB hC
  have hm := (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part_mem.2
    (mem_univ (finTwoOrderIso A))
  have h := binary_hansel n (finTwoOrderIso.monotone h₁) (finTwoOrderIso.monotone h₂)
    (by simpa only [Pi.grade_eq_sum, Fin.grade_eq_val, sum_finTwoOrderIso] using
      Nat.covBy_iff_add_one_eq.1 hAB.card_finset |>.symm)
    (by simpa only [Pi.grade_eq_sum, Fin.grade_eq_val, sum_finTwoOrderIso] using
      Nat.covBy_iff_add_one_eq.1 hBC.card_finset |>.symm)
    ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part_eq_of_mem hm hB)
    ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part_eq_of_mem hm hC)
  simpa only [card_part_booleanDecomposition, halt] using h

end TauCeti
