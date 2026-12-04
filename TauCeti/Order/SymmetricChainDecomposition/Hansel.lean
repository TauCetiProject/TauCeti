/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SymmetricChainDecomposition.Boolean

/-!
# Hansel's complement property

For three consecutive subsets `A ⊂ B ⊂ C` in a part of the fixed Boolean symmetric chain
decomposition, the alternate middle subset `A ∪ (C \ B)` belongs to a part with two fewer
elements. This permits counting monotone Boolean functions by processing shorter parts first.

The proof follows the recursive hook construction. A triple entirely on one horizontal arm
inherits the property from the previous dimension. The triple turning the corner of a hook
has its alternate middle subset on the shorter hook over the same original part.

## References

* G. Hansel, *Sur le nombre des fonctions booléennes monotones de n variables*,
  C. R. Acad. Sci. Paris Sér. A–B 262 (1966), A1088–A1090.
-/

public section

open Finset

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
  have hgz := Pi.grade_eq_init_add_last z
  have hgy := Pi.grade_eq_init_add_last y
  have hgx := Pi.grade_eq_init_add_last x
  have hgw := Pi.grade_eq_init_add_last (binaryAlternate x y z)
  simp only [Fin.grade_eq_val] at hgz hgy hgx hgw
  have hw := grade_binaryAlternate hxy hyz
  have hzsup := le_sup (f := grade ℕ)
    ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).mem_part_self.2 (mem_univ (Fin.init z)))
  rw [hz] at hzsup
  simp only [Finpartition.hookIndex_apply, hz, hwlast] at hj hcx hcw
  rw [hwinit] at hsw hcw
  rw [hwinit, hwlast] at hgw
  rw [hxl, hyl] at hgx hcx hj hcw hgw
  rw [hyl] at hgy
  have := (z (Fin.last n)).isLt
  omega

private theorem binary_hansel_corner {n : ℕ} {x y z : Fin (n + 1) → Fin 2}
    (hxyg : grade ℕ y = grade ℕ x + 1) (hyzg : grade ℕ z = grade ℕ y + 1)
    (hy : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init y) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x))
    (hz : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init z) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x))
    (hxl : (x (Fin.last n) : ℕ) = 0) (hyl : (y (Fin.last n) : ℕ) = 0)
    (hzl : (z (Fin.last n) : ℕ) = 1) :
    #((deBruijnTengbergenKruyswijk (n + 1) fun _ ↦ 1).part (binaryAlternate x y z)) + 2 =
      #((deBruijnTengbergenKruyswijk (n + 1) fun _ ↦ 1).part x) := by
  have hgz := Pi.grade_eq_init_add_last z
  have hgy := Pi.grade_eq_init_add_last y
  have hgx := Pi.grade_eq_init_add_last x
  simp only [Fin.grade_eq_val] at hgz hgy hgx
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
  have hzsup := le_sup (f := grade ℕ)
    ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).mem_part_self.2 (mem_univ (Fin.init z)))
  rw [hz] at hzsup
  simp only [Finpartition.hookIndex_apply, hxl, hwinit, hwlast] at hcx hcw
  omega

private theorem binary_triple_first_last_eq {n : ℕ} {x y z : Fin (n + 1) → Fin 2}
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hxyg : grade ℕ y = grade ℕ x + 1) (hyzg : grade ℕ z = grade ℕ y + 1)
    (hy : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init y) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x))
    (hz : (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init z) =
      (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (Fin.init x))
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
  have hgz := Pi.grade_eq_init_add_last z
  have hgy := Pi.grade_eq_init_add_last y
  have hgx := Pi.grade_eq_init_add_last x
  simp only [Fin.grade_eq_val] at hgz hgy hgx
  have hzsup := le_sup (f := grade ℕ)
    ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).mem_part_self.2 (mem_univ (Fin.init z)))
  rw [hz] at hzsup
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
    have hxl := binary_triple_first_last_eq hxy hyz hxyg hyzg hy' hz' hjy
    by_cases hyl : y (Fin.last n) = z (Fin.last n)
    · have hgy := Pi.grade_eq_init_add_last y
      have hgx := Pi.grade_eq_init_add_last x
      have hgz := Pi.grade_eq_init_add_last z
      simp only [Fin.grade_eq_val] at hgy hgx hgz
      have hi := ih (x := Fin.init x) (y := Fin.init y) (z := Fin.init z)
        (fun i ↦ hxy i.castSucc) (fun i ↦ hyz i.castSucc)
        (by rw [hxl] at hgx; omega) (by rw [hyl] at hgy; omega) hy' hz'
      exact binary_hansel_same_last hxy hyz hxyg hyzg hxl hyl hz' hjz hi
    · have := Fin.le_iff_val_le_val.1 (hyz (Fin.last n))
      have := (y (Fin.last n)).isLt
      have := (z (Fin.last n)).isLt
      have hne : (y (Fin.last n) : ℕ) ≠ (z (Fin.last n) : ℕ) :=
        fun he ↦ hyl (Fin.ext he)
      have hyl0 : (y (Fin.last n) : ℕ) = 0 := by omega
      have hxl0 : (x (Fin.last n) : ℕ) = 0 := by rw [hxl, hyl0]
      have hzl1 : (z (Fin.last n) : ℕ) = 1 := by omega
      exact binary_hansel_corner hxyg hyzg hy' hz' hxl0 hyl0 hzl1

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
