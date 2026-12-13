/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Algebra.BigOperators.Finset.Involution

/-!
# Product of all elements of a finite commutative group

In a finite commutative group `G`, pairing each element with its inverse cancels all elements
satisfying `g * g ≠ 1`, reducing `∏ g : G, g` to the product over the `2`-torsion subgroup
`S = {g : G | g * g = 1}`. If `G` has a unique element `x` of order `2`, then `S = {1, x}` and
the product is `x ≠ 1`. Otherwise, either `S = {1}` or `S` contains two distinct nonidentity
elements `x` and `y`; for any nonidentity `a ∈ S`, left multiplication by `a` partitions `S` into
two-element orbits whose products equal `a`, so `Finset.prod_mem_of_involution` places the product
in the submonoid `{1, a}`. Taking `a = x` and `a = y` forces `∏ g : G, g = 1`.

## Main results

* `CommGroup.prod_univ_eq_one_iff`: `∏ g : G, g = 1` if and only if `G` does not have a unique
  element of order `2` (additively, `AddCommGroup.sum_univ_eq_zero_iff`).
-/

public section

namespace CommGroup

@[to_additive]
private theorem prod_univ_eq_prod_filter_mul_self_eq_one {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] : ∏ g : G, g = ∏ g ∈ Finset.univ.filter fun g : G ↦ g * g = 1, g := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun g : G ↦ g * g = 1)]
  suffices ∏ g ∈ Finset.univ.filter (fun g : G ↦ ¬ g * g = 1), g = 1 by rw [this, mul_one]
  exact Finset.prod_involution (fun g _ ↦ g⁻¹) (fun g _ ↦ mul_inv_cancel g)
    (fun g hg _ hinv ↦
      (Finset.mem_filter.mp hg).2 (by nth_rw 1 [← hinv]; exact inv_mul_cancel g))
    (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← mul_inv, inv_eq_one]; exact (Finset.mem_filter.mp hg).2⟩)
    (fun g _ ↦ inv_inv g)

/-- **The product of all elements of a finite commutative group is `1` if and only if the group
does not have a unique element of order `2`.** -/
@[to_additive
  /-- **The sum of all elements of a finite commutative additive group is `0` if and only if the
  group does not have a unique element of order `2`.** -/]
theorem prod_univ_eq_one_iff {G : Type*} [CommGroup G] [Fintype G] :
    ∏ g : G, g = 1 ↔ ¬ ∃! x : G, x ≠ 1 ∧ x * x = 1 := by
  classical
  rw [prod_univ_eq_prod_filter_mul_self_eq_one]
  set S : Finset G := Finset.univ.filter fun g ↦ g * g = 1
  constructor
  · rintro hprod ⟨x, ⟨hx1, hx2⟩, huniq⟩
    have hSeq : S = {1, x} := by
      ext g
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hg ↦ (eq_or_ne g 1).imp_right fun hne ↦ huniq g ⟨hne, hg⟩,
        by rintro (rfl | rfl) <;> simp [hx2]⟩
    rw [hSeq, Finset.prod_pair hx1.symm, one_mul] at hprod
    exact hx1 hprod
  · intro hnot
    by_cases hall : ∀ g ∈ S, g = 1
    · exact Finset.prod_eq_one hall
    · push Not at hall
      obtain ⟨x, hxS, hx1⟩ := hall
      have hx2 : x * x = 1 := (Finset.mem_filter.mp hxS).2
      have ⟨y, hyS, hy1, hyx⟩ : ∃ y ∈ S, y ≠ 1 ∧ y ≠ x := by
        by_contra h
        push Not at h
        exact hnot ⟨x, ⟨hx1, hx2⟩, fun y ⟨hy1, hy2⟩ ↦
          h y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2⟩) hy1⟩
      have hmem (a : G) (ha1 : a ≠ 1) (ha2 : a * a = 1) :
          ∏ g ∈ S, g = 1 ∨ ∏ g ∈ S, g = a := by
        let P : Submonoid G :=
          { carrier := {1, a}
            mul_mem' := fun {u v} hu hv ↦ by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [ha2]
            one_mem' := Set.mem_insert 1 {a} }
        have hP : ∏ g ∈ S, g ∈ P :=
          Finset.prod_mem_of_involution (S := P) S (a * ·)
            (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [mul_mul_mul_comm, ha2, (Finset.mem_filter.mp hg).2, mul_one]⟩)
            (fun g _ ↦ by rw [← mul_assoc, ha2, one_mul])
            (fun g _ hg ↦ absurd (mul_eq_right.mp hg) ha1)
            (fun g hg _ ↦ by
              rw [mul_left_comm, (Finset.mem_filter.mp hg).2, mul_one]
              exact Submonoid.mem_carrier.mp (Set.mem_insert_of_mem 1 (Set.mem_singleton a)))
        simpa only [← Submonoid.mem_carrier, P, Set.mem_insert_iff,
          Set.mem_singleton_iff] using hP
      exact (hmem x hx1 hx2).elim id fun hx' ↦ (hmem y hy1 (Finset.mem_filter.mp hyS).2).elim id
        fun hy' ↦ absurd (hy'.symm.trans hx') hyx

end CommGroup
