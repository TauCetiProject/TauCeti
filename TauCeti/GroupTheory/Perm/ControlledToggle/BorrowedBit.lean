/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.ControlledToggle.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination

/-!
# Toggles controlled by many bits as words of Toffoli gates with borrowed bits

A word of gates *borrows* a bit if it may change the bit on the way but restores it, whatever the
values of all the bits. Borrowed bits are free working space: nothing has to be known about them
and nothing about them is lost. This file writes the `Cᵏ`-NOT of a bit, for every `k ≥ 3`, as a word
of Toffoli gates which borrows as little as one bit.

* *Doubling.* If the functions `f` and `g` read neither `b` nor `t`, the toggle of `t` by `f * g` is
  a product of two toggles of `t` by `g * b` and two toggles of `b` by `f`, in alternation. The bit
  `b` is borrowed.
* *The ladder.* With `m ≥ 3` controls and `m - 2` borrowed bits, the `Cᵐ`-NOT is a word of
  `4 (m - 2)` Toffoli gates.
* *One borrowed bit.* Doubling splits the controls into two halves, and each of the four resulting
  gates finds the bits it has to borrow among those it does not involve. So with `k ≥ 5` controls
  and one borrowed bit, the `Cᵏ`-NOT is a word of `8 (k - 3)` Toffoli gates. The same
  construction takes `4` gates for `k = 3` and `10` for `k = 4`.

That a bit is borrowed is part of the statement that the word equals the `Cᵏ`-NOT, which fixes every
bit but its target.

In a product of permutations the last factor acts first.

## Main definitions

* `TauCeti.toffoliLadder v c k`: the word `A k, …, A 1, A 0, A 1, …, A k` of `2 k + 1` gates, where
  `A 0` is the Toffoli gate of `c 0` by `v 0` and `v 1`, and `A (j + 1)` is that of `c (j + 1)` by
  `v (j + 2)` and `c j`.
* `TauCeti.toffoliLadderGate v c j`: the gate `A j`.

## Main results

* `TauCeti.sq_controlledToggle_mul_controlledToggle` and
  `TauCeti.sq_controlledToggle_mul_controlledToggle'`: doubling, in both alternations.
* `TauCeti.prod_toffoliLadder_apply`: the ladder adds `v 0 * ⋯ * v (j + 1)` to `c j`.
* `TauCeti.exists_toffoli_word_controlledNot_of_card_le_card_add_two`: the `Cᵐ`-NOT by `4 (m - 2)`
  Toffoli gates, with `m - 2` prescribed borrowed bits.
* `TauCeti.exists_toffoli_word_controlledNot`: the `Cᵏ`-NOT for `k ≥ 3`, with one prescribed
  borrowed bit.
* `TauCeti.exists_toffoli_word_controlledNot_of_two_mul_sub_one_le_card` and
  `TauCeti.exists_toffoli_word_controlledNot_of_add_two_le_card`: the same on every set of at least
  `2 m - 1`, respectively `k + 2`, positions.

## References

* A. Barenco, C. H. Bennett, R. Cleve, D. P. DiVincenzo, N. Margolus, P. Shor, T. Sleator,
  J. Smolin and H. Weinfurter, *Elementary gates for quantum computation*, Phys. Rev. A 52 (1995),
  3457, arXiv:quant-ph/9503016: Lemma 7.2 (the ladder), Lemma 7.3 (doubling) and Corollary 7.4
  (one borrowed bit).
-/

public section

open Equiv Function Finset

namespace TauCeti

variable {W : Type*} [DecidableEq W]

/-! ### Doubling -/

section Doubling

variable {b t : W} (h : b ≠ t) (f g : ({v // v ≠ b ∧ v ≠ t} → ZMod 2) → ZMod 2)
include h

/-- **Doubling.** Let `f` and `g` be functions of the bits other than `b` and `t`. Toggling `b` by
`f` and `t` by `g * b`, and then both again, toggles `t` by `f * g` and restores `b`. -/
theorem sq_controlledToggle_mul_controlledToggle :
    (controlledToggle t (fun y ↦ g (fun v ↦ y ⟨v, v.property.2⟩) * y ⟨b, h⟩) *
        controlledToggle b fun y ↦ f fun v ↦ y ⟨v, v.property.1⟩) ^ 2 =
      controlledToggle t fun y ↦
        f (fun v ↦ y ⟨v, v.property.2⟩) * g fun v ↦ y ⟨v, v.property.2⟩ := by
  ext x w
  have hb (v : {v // v ≠ b ∧ v ≠ t}) : (v : W) ≠ b := v.property.1
  have ht (v : {v // v ≠ b ∧ v ≠ t}) : (v : W) ≠ t := v.property.2
  obtain rfl | hwt := eq_or_ne w t
  · simp only [sq, Perm.mul_apply, controlledToggle_apply_self, controlledToggle_apply_of_ne _ h,
      controlledToggle_apply_of_ne _ h.symm, controlledToggle_apply_of_ne _ (hb _),
      controlledToggle_apply_of_ne _ (ht _)]
    grind
  · obtain rfl | hwb := eq_or_ne w b
    · simp only [sq, Perm.mul_apply, controlledToggle_apply_self, controlledToggle_apply_of_ne _ h,
        controlledToggle_apply_of_ne _ (hb _), controlledToggle_apply_of_ne _ (ht _)]
      grind
    · simp only [sq, Perm.mul_apply, controlledToggle_apply_of_ne _ hwt,
        controlledToggle_apply_of_ne _ hwb]

/-- **Doubling**, with the two kinds of toggles alternating the other way. -/
theorem sq_controlledToggle_mul_controlledToggle' :
    ((controlledToggle b fun y ↦ f fun v ↦ y ⟨v, v.property.1⟩) *
        controlledToggle t fun y ↦ g (fun v ↦ y ⟨v, v.property.2⟩) * y ⟨b, h⟩) ^ 2 =
      controlledToggle t fun y ↦
        f (fun v ↦ y ⟨v, v.property.2⟩) * g fun v ↦ y ⟨v, v.property.2⟩ := by
  -- This is the inverse of the other alternation, and all toggles are involutions.
  rw [← inv_inj, controlledToggle_inv, ← sq_controlledToggle_mul_controlledToggle h, ← inv_pow,
    mul_inv_rev, controlledToggle_inv, controlledToggle_inv]

end Doubling

/-! ### Controls as a set of positions

The words below move positions between the roles of target, control and borrowed bit, so their gates
are written with controls in a `Finset W`, restricted to the positions other than the target. -/

private theorem controlledNot_subtype_apply_self {u : W} {S : Finset W} (hu : u ∉ S)
    (x : W → ZMod 2) :
    controlledNot u (S.subtype (· ≠ u)) x u = x u + ∏ v ∈ S, x v := by
  rw [controlledNot_apply_self,
    prod_subtype_of_mem (fun v ↦ x v) fun v hv ↦ ne_of_mem_of_not_mem hv hu]

private theorem actsWithin_controlledNot_subtype (u : W) (S : Finset W) :
    ActsWithin (insert u (S : Set W)) (controlledNot u (S.subtype (· ≠ u))) := by
  refine (actsWithin_controlledNot u _).mono (Set.insert_subset_insert ?_)
  rintro _ ⟨v, hv, rfl⟩
  exact mem_subtype.1 hv

private theorem controlledNot_subtype_mem_toffoliGates {u : W} {S : Finset W} (hu : u ∉ S)
    (hS : #S = 2) : controlledNot u (S.subtype (· ≠ u)) ∈ toffoliGates W := by
  refine controlledNot_mem_toffoliGates ?_
  rw [card_subtype, filter_true_of_mem fun v hv ↦ ne_of_mem_of_not_mem hv hu, hS]

/-- A product of two bits, without assuming that their positions differ. -/
private theorem prod_pair_zmod_two (x : W → ZMod 2) (a b : W) :
    ∏ v ∈ ({a, b} : Finset W), x v = x a * x b := by
  obtain rfl | hab := eq_or_ne a b
  · have h (z : ZMod 2) : z = z * z := by decide +revert
    simpa using h (x a)
  · exact prod_pair hab

/-- Doubling for `Cᵏ`-NOT gates: splitting the controls into `S` and `T`. -/
private theorem sq_controlledNot_mul_controlledNot {b t : W} (h : b ≠ t) {S T : Finset W}
    (hbS : b ∉ S) (htS : t ∉ S) (hbT : b ∉ T) (htT : t ∉ T) (hST : Disjoint S T) :
    (controlledNot t ((insert b T).subtype (· ≠ t)) * controlledNot b (S.subtype (· ≠ b))) ^ 2 =
      controlledNot t ((S ∪ T).subtype (· ≠ t)) := by
  have key (u : W) (A : Finset W) (hbA : b ∉ A) (htA : t ∉ A)
      (hu : ∀ v : {v // v ≠ b ∧ v ≠ t}, (v : W) ≠ u) (y : {v // v ≠ u} → ZMod 2) :
      ∏ v ∈ A.subtype (fun v ↦ v ≠ b ∧ v ≠ t), y ⟨v, hu v⟩ = ∏ v ∈ A.subtype (· ≠ u), y v := by
    refine prod_nbij (fun v ↦ ⟨v, hu v⟩) (fun v hv ↦ by simpa using hv)
      (fun v _ w _ hvw ↦ Subtype.ext congr(($hvw : W))) (fun v hv ↦ ?_) fun _ _ ↦ rfl
    have hvA : (v : W) ∈ A := mem_subtype.1 hv
    exact ⟨⟨v, ne_of_mem_of_not_mem hvA hbA, ne_of_mem_of_not_mem hvA htA⟩, mem_subtype.2 hvA, rfl⟩
  have := sq_controlledToggle_mul_controlledToggle h
    (fun z ↦ ∏ v ∈ S.subtype (fun v ↦ v ≠ b ∧ v ≠ t), z v)
    (fun z ↦ ∏ v ∈ T.subtype (fun v ↦ v ≠ b ∧ v ≠ t), z v)
  simp only [controlledNot_def]
  convert this using 5 with y y y
  · rw [key t T hbT htT (fun v ↦ v.property.2), mul_comm]
    have : (insert b T).subtype (· ≠ t) = insert ⟨b, h⟩ (T.subtype (· ≠ t)) := by
      ext v; simp [Subtype.ext_iff]
    rw [this, prod_insert (by simpa using hbT)]
  · exact (key b S hbS htS (fun v ↦ v.property.1) y).symm
  · rw [key t S hbS htS (fun v ↦ v.property.2), key t T hbT htT (fun v ↦ v.property.2),
      ← prod_union]
    · congr 1; ext v; simp
    · exact disjoint_left.2 fun v hS hT ↦
        disjoint_left.1 hST (mem_subtype.1 hS) (mem_subtype.1 hT)

/-! ### The ladder -/

section Ladder

variable (v c : ℕ → W)

/-- The gates of the ladder: the `Cᵏ`-NOT of `c 0` by the positions `v 0` and `v 1`, and that of
`c (j + 1)` by `v (j + 2)` and `c j`. -/
def toffoliLadderGate : ℕ → Perm (W → ZMod 2)
  | 0 => controlledNot (c 0) (({v 0, v 1} : Finset W).subtype (· ≠ c 0))
  | j + 1 => controlledNot (c (j + 1)) (({v (j + 2), c j} : Finset W).subtype (· ≠ c (j + 1)))

/-- The ladder `A k, …, A 1, A 0, A 1, …, A k`, for the gates `A j = toffoliLadderGate v c j`. -/
def toffoliLadder : ℕ → List (Perm (W → ZMod 2))
  | 0 => [toffoliLadderGate v c 0]
  | k + 1 => toffoliLadderGate v c (k + 1) :: (toffoliLadder k ++ [toffoliLadderGate v c (k + 1)])

/-- The gate `0` of the ladder toggles `c 0` by `v 0` and `v 1`. -/
theorem toffoliLadderGate_zero :
    toffoliLadderGate v c 0 = controlledNot (c 0) (({v 0, v 1} : Finset W).subtype (· ≠ c 0)) :=
  (rfl)

/-- The gate `j + 1` of the ladder toggles `c (j + 1)` by `v (j + 2)` and `c j`. -/
theorem toffoliLadderGate_succ (j : ℕ) :
    toffoliLadderGate v c (j + 1) =
      controlledNot (c (j + 1)) (({v (j + 2), c j} : Finset W).subtype (· ≠ c (j + 1))) :=
  (rfl)

/-- The ladder begins with a single gate. -/
theorem toffoliLadder_zero : toffoliLadder v c 0 = [toffoliLadderGate v c 0] := (rfl)

/-- The ladder grows by the same gate at both ends. -/
theorem toffoliLadder_succ (k : ℕ) :
    toffoliLadder v c (k + 1) =
      toffoliLadderGate v c (k + 1) :: (toffoliLadder v c k ++ [toffoliLadderGate v c (k + 1)]) :=
  (rfl)

/-- The ladder up to `c k` has `2 k + 1` gates. -/
@[simp]
theorem length_toffoliLadder (k : ℕ) : (toffoliLadder v c k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toffoliLadder_succ, ih]; omega

variable {v c}

/-- Every gate of the ladder up to `c k` is one of the gates `toffoliLadderGate v c j`, `j ≤ k`. -/
theorem exists_eq_toffoliLadderGate_of_mem {k : ℕ} {g : Perm (W → ZMod 2)}
    (hg : g ∈ toffoliLadder v c k) : ∃ j ≤ k, g = toffoliLadderGate v c j := by
  induction k with
  | zero => exact ⟨0, le_rfl, List.mem_singleton.1 hg⟩
  | succ k ih =>
    simp only [toffoliLadder_succ, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hg
    obtain hg | hg | hg := hg
    · exact ⟨k + 1, le_rfl, hg⟩
    · obtain ⟨j, hj, rfl⟩ := ih hg
      exact ⟨j, by omega, rfl⟩
    · exact ⟨k + 1, le_rfl, hg⟩

/-- The ladder up to `c k` changes no bit other than `c 0, …, c k`. -/
theorem prod_toffoliLadder_apply_of_forall_ne {k : ℕ} {w : W} (hw : ∀ j ≤ k, w ≠ c j)
    (x : W → ZMod 2) : (toffoliLadder v c k).prod x w = x w := by
  induction k generalizing x with
  | zero =>
    rw [toffoliLadder_zero, List.prod_singleton, toffoliLadderGate_zero,
      controlledNot_apply_of_ne _ (hw 0 le_rfl)]
  | succ k ih =>
    simp only [toffoliLadder_succ, toffoliLadderGate_succ, List.prod_cons, List.prod_append,
      List.prod_nil, mul_one, Perm.mul_apply, controlledNot_apply_of_ne _ (hw (k + 1) le_rfl),
      ih fun j hj ↦ hw j (by omega)]

/-- **The ladder.** If the ladder bits `c 0, …, c k` are distinct from each other and from the
controls `v 0, …, v (k + 1)`, the ladder adds the product `v 0 * ⋯ * v (j + 1)` to the bit `c j`,
for every `j ≤ k`. -/
theorem prod_toffoliLadder_apply {k : ℕ} (hc : Set.InjOn c (Set.Iic k))
    (hvc : ∀ i ≤ k + 1, ∀ j ≤ k, v i ≠ c j) {j : ℕ} (hj : j ≤ k) (x : W → ZMod 2) :
    (toffoliLadder v c k).prod x (c j) = x (c j) + ∏ i ∈ range (j + 2), x (v i) := by
  induction k generalizing j x with
  | zero =>
    obtain rfl : j = 0 := by omega
    have h0 := hvc 0 (by omega) 0 le_rfl
    have h1 := hvc 1 (by omega) 0 le_rfl
    rw [toffoliLadder_zero, List.prod_singleton, toffoliLadderGate_zero,
      controlledNot_subtype_apply_self (by simp [h0.symm, h1.symm]), prod_pair_zmod_two,
      prod_range_succ, prod_range_one]
  | succ k ih =>
    have hcne (i : ℕ) (hi : i ≤ k) : c i ≠ c (k + 1) := fun h ↦ by
      have := hc (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 le_rfl) h
      omega
    have hvne (i : ℕ) (hi : i ≤ k + 2) : v i ≠ c (k + 1) := hvc i hi _ le_rfl
    have ih' := @ih (hc.mono (Set.Iic_subset_Iic.2 k.le_succ))
      (fun i hi l hl ↦ hvc i (by omega) l (by omega))
    -- The first gate to act changes only `c (k + 1)`, which the shorter ladder does not read.
    set A := toffoliLadderGate v c (k + 1) with hA
    have hAself (y : W → ZMod 2) : A y (c (k + 1)) = y (c (k + 1)) + y (v (k + 2)) * y (c k) := by
      rw [hA, toffoliLadderGate_succ, controlledNot_subtype_apply_self
        (by simp [(hcne k le_rfl).symm, (hvne (k + 2) le_rfl).symm]), prod_pair_zmod_two]
    have hAne (y : W → ZMod 2) {w : W} (hw : w ≠ c (k + 1)) : A y w = y w := by
      rw [hA, toffoliLadderGate_succ, controlledNot_apply_of_ne _ hw]
    have hprod (l : ℕ) (hl : l ≤ k) :
        (toffoliLadder v c k).prod (A x) (c l) = x (c l) + ∏ i ∈ range (l + 2), x (v i) := by
      rw [ih' hl, hAne x (hcne l hl)]
      congr 1
      refine prod_congr rfl fun i hi ↦ hAne x (hvne i ?_)
      have := mem_range.1 hi
      omega
    simp only [toffoliLadder_succ, List.prod_cons, List.prod_append, List.prod_nil, mul_one,
      Perm.mul_apply, ← hA]
    obtain hj' | rfl := Nat.le_succ_iff.1 hj
    · rw [hAne _ (hcne j hj'), hprod j hj']
    · rw [hAself, hprod k le_rfl,
        prod_toffoliLadder_apply_of_forall_ne (fun l hl ↦ (hcne l hl).symm),
        prod_toffoliLadder_apply_of_forall_ne (fun l hl ↦ hvc _ le_rfl l (by omega)),
        hAself, hAne x (hvne (k + 2) le_rfl), prod_range_succ _ (k + 2)]
      linear_combination x (v (k + 2)) * x (c k) * CharTwo.two_eq_zero (R := ZMod 2)

/-- The ladder up to `c (k + 1)`, followed on the right by the ladder up to `c k`, is the `Cᵐ`-NOT
of `c (k + 1)` by its `m = k + 3` controls `v 0, …, v (k + 2)`. The bits `c 0, …, c k` are
borrowed. -/
theorem prod_toffoliLadder_mul_prod_toffoliLadder {k : ℕ} (hv : Set.InjOn v (Set.Iic (k + 2)))
    (hc : Set.InjOn c (Set.Iic (k + 1))) (hvc : ∀ i ≤ k + 2, ∀ j ≤ k + 1, v i ≠ c j) :
    (toffoliLadder v c (k + 1)).prod * (toffoliLadder v c k).prod =
      controlledNot (c (k + 1)) (((range (k + 3)).image v).subtype (· ≠ c (k + 1))) := by
  have hc' : Set.InjOn c (Set.Iic k) := hc.mono (Set.Iic_subset_Iic.2 k.le_succ)
  have hvc' : ∀ i ≤ k + 1, ∀ j ≤ k, v i ≠ c j := fun i hi j hj ↦ hvc i (by omega) j (by omega)
  have hmem : c (k + 1) ∉ (range (k + 3)).image v := by
    simp only [mem_image, mem_range, not_exists, not_and]
    exact fun i hi ↦ hvc i (by omega) _ le_rfl
  have hfix (x : W → ZMod 2) (i : ℕ) (hi : i ≤ k + 2) :
      (toffoliLadder v c k).prod x (v i) = x (v i) :=
    prod_toffoliLadder_apply_of_forall_ne (fun j hj ↦ hvc i hi j (by omega)) x
  ext x w
  rw [Perm.mul_apply]
  by_cases hw : ∃ j ≤ k + 1, w = c j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [prod_toffoliLadder_apply hc hvc hj, prod_congr rfl fun i hi ↦ hfix x i (by
      have := mem_range.1 hi; omega)]
    obtain hj' | rfl := Nat.le_succ_iff.1 hj
    · have hne : c j ≠ c (k + 1) := fun h ↦ by
        have := hc (Set.mem_Iic.2 hj) (Set.mem_Iic.2 le_rfl) h
        omega
      rw [prod_toffoliLadder_apply hc' hvc' hj', controlledNot_apply_of_ne _ hne, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · rw [controlledNot_subtype_apply_self hmem, prod_image fun i hi l hl h ↦ hv
          (Set.mem_Iic.2 (by have := mem_range.1 (mem_coe.1 hi); omega))
          (Set.mem_Iic.2 (by have := mem_range.1 (mem_coe.1 hl); omega)) h,
        prod_toffoliLadder_apply_of_forall_ne]
      intro l hl h
      have := hc (Set.mem_Iic.2 le_rfl) (Set.mem_Iic.2 (by omega)) h
      omega
  · push Not at hw
    rw [prod_toffoliLadder_apply_of_forall_ne hw,
      prod_toffoliLadder_apply_of_forall_ne fun j hj ↦ hw j (by omega),
      controlledNot_apply_of_ne _ (hw _ le_rfl)]

/-- If the ladder bits and the controls are distinct, the gates of the ladder are Toffoli gates. -/
theorem toffoliLadderGate_mem_toffoliGates {k : ℕ} (hv : Set.InjOn v (Set.Iic (k + 1)))
    (hc : Set.InjOn c (Set.Iic k)) (hvc : ∀ i ≤ k + 1, ∀ j ≤ k, v i ≠ c j) {j : ℕ} (hj : j ≤ k) :
    toffoliLadderGate v c j ∈ toffoliGates W := by
  cases j with
  | zero =>
    refine controlledNot_subtype_mem_toffoliGates ?_
      (card_pair fun h ↦ zero_ne_one (hv (by simp) (by simp) h))
    simp [(hvc 0 (by omega) 0 hj).symm, (hvc 1 (by omega) 0 hj).symm]
  | succ j =>
    have hcc : c (j + 1) ≠ c j := fun h ↦ by
      have := hc (Set.mem_Iic.2 hj) (Set.mem_Iic.2 (by omega)) h
      omega
    refine controlledNot_subtype_mem_toffoliGates ?_ (card_pair (hvc _ (by omega) _ (by omega)))
    simp [(hvc (j + 2) (by omega) (j + 1) hj).symm, hcc]

/-- The gate `j` of the ladder acts within every set of positions that contains `v 0, …, v (j + 1)`
and `c 0, …, c j`. -/
theorem actsWithin_toffoliLadderGate {I : Set W} {j : ℕ} (hv : ∀ i ≤ j + 1, v i ∈ I)
    (hc : ∀ i ≤ j, c i ∈ I) : ActsWithin I (toffoliLadderGate v c j) := by
  cases j with
  | zero =>
    refine (actsWithin_controlledNot_subtype _ _).mono ?_
    simp [Set.insert_subset_iff, hc 0 le_rfl, hv 0 (by omega), hv 1 le_rfl]
  | succ j =>
    refine (actsWithin_controlledNot_subtype _ _).mono ?_
    simp [Set.insert_subset_iff, hc (j + 1) le_rfl, hc j (by omega), hv (j + 2) le_rfl]

end Ladder

/-! ### Words with borrowed bits -/

/-- A set of `n` positions is listed without repetition by the first `n` natural numbers. -/
private theorem exists_injOn_image_range_eq [Nonempty W] {S : Finset W} {n : ℕ} (hS : #S = n) :
    ∃ v : ℕ → W, Set.InjOn v (range n) ∧ (range n).image v = S := by
  obtain ⟨v, hv⟩ := (range n).finite_toSet.exists_bijOn_of_encard_eq (t := (S : Set W))
    (by rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, card_range, hS])
  exact ⟨v, hv.injOn, by exact_mod_cast hv.image_eq⟩

/-- The ladder with controls `S` and borrowed bits in `D`. -/
private theorem exists_ladder_word {u : W} {S D : Finset W} (huS : u ∉ S) (huD : u ∉ D)
    (hSD : Disjoint S D) (h3 : 3 ≤ #S) (hD : #S ≤ #D + 2) :
    ∃ l : List (Perm (W → ZMod 2)), l.length = 4 * (#S - 2) ∧
      (∀ g ∈ l, g ∈ toffoliGates W ∧ ActsWithin (insert u (S ∪ D : Set W)) g) ∧
      l.prod = controlledNot u (S.subtype (· ≠ u)) := by
  obtain ⟨k, hk⟩ : ∃ k, #S = k + 3 := ⟨#S - 3, by omega⟩
  have : Nonempty W := ⟨u⟩
  obtain ⟨v, hv, rfl⟩ := exists_injOn_image_range_eq hk
  obtain ⟨E, hED, hE⟩ := exists_subset_card_eq (show k + 1 ≤ #D by omega)
  obtain ⟨d, hd, rfl⟩ := exists_injOn_image_range_eq hE
  rw [hk]
  -- The ladder bits are the borrowed bits followed by the target.
  let c := update d (k + 1) u
  have hcu : c (k + 1) = u := update_self ..
  have hcd {j : ℕ} (hj : j ≤ k) : c j = d j := update_of_ne (by omega) ..
  have hvS {i : ℕ} (hi : i ≤ k + 2) : v i ∈ (range (k + 3)).image v :=
    mem_image_of_mem v (mem_range.2 (by omega))
  have hdD {j : ℕ} (hj : j ≤ k) : d j ∈ D := hED (mem_image_of_mem d (mem_range.2 (by omega)))
  have hv' : Set.InjOn v (Set.Iic (k + 2)) := hv.mono fun i hi ↦ by
    simpa [Nat.lt_succ_iff] using hi
  have hc : Set.InjOn c (Set.Iic (k + 1)) := by
    intro i hi j hj hij
    obtain hi' | rfl := Nat.le_succ_iff.1 (Set.mem_Iic.1 hi) <;>
      obtain hj' | rfl := Nat.le_succ_iff.1 (Set.mem_Iic.1 hj)
    · exact hd (by simpa [Nat.lt_succ_iff] using hi') (by simpa [Nat.lt_succ_iff] using hj')
        (by rwa [hcd hi', hcd hj'] at hij)
    · exact (huD (hcu ▸ hij ▸ hcd hi' ▸ hdD hi')).elim
    · exact (huD (hcu ▸ hij ▸ hcd hj' ▸ hdD hj')).elim
    · rfl
  have hvc : ∀ i ≤ k + 2, ∀ j ≤ k + 1, v i ≠ c j := by
    intro i hi j hj
    obtain hj' | rfl := Nat.le_succ_iff.1 hj
    · rw [hcd hj']
      exact fun h ↦ disjoint_left.1 hSD (hvS hi) (h ▸ hdD hj')
    · exact fun h ↦ huS (hcu ▸ h ▸ hvS hi)
  refine ⟨toffoliLadder v c (k + 1) ++ toffoliLadder v c k, ?_, fun g hg ↦ ?_, ?_⟩
  · simp only [List.length_append, length_toffoliLadder]
    omega
  · obtain ⟨j, hj, rfl⟩ : ∃ j ≤ k + 1, g = toffoliLadderGate v c j := by
      obtain hg | hg := List.mem_append.1 hg
      · exact exists_eq_toffoliLadderGate_of_mem hg
      · obtain ⟨j, hj, rfl⟩ := exists_eq_toffoliLadderGate_of_mem hg
        exact ⟨j, by omega, rfl⟩
    refine ⟨toffoliLadderGate_mem_toffoliGates hv' hc hvc hj, actsWithin_toffoliLadderGate
      (I := insert u (_ ∪ _)) (fun i hi ↦ .inr (.inl (hvS (by omega)))) fun i hi ↦ ?_⟩
    obtain hj' | rfl := Nat.le_succ_iff.1 (hi.trans hj)
    · exact .inr (.inr (hcd hj' ▸ hdD hj'))
    · exact .inl hcu
  · rw [List.prod_append, prod_toffoliLadder_mul_prod_toffoliLadder hv' hc hvc, hcu]

/-- A `Cᵐ`-NOT with controls `S` and borrowed bits in `D`, for every `m ≥ 2`: a single gate for
`m = 2`, and the ladder otherwise. -/
private theorem exists_word_of_two_le_card {u : W} {S D : Finset W} (huS : u ∉ S) (huD : u ∉ D)
    (hSD : Disjoint S D) (h2 : 2 ≤ #S) (hD : #S ≤ #D + 2) :
    ∃ l : List (Perm (W → ZMod 2)), l.length = (if #S = 2 then 1 else 4 * (#S - 2)) ∧
      (∀ g ∈ l, g ∈ toffoliGates W ∧ ActsWithin (insert u (S ∪ D : Set W)) g) ∧
      l.prod = controlledNot u (S.subtype (· ≠ u)) := by
  split_ifs with hS
  · refine ⟨[controlledNot u (S.subtype (· ≠ u))], rfl, fun g hg ↦ ?_, List.prod_singleton⟩
    obtain rfl := List.mem_singleton.1 hg
    exact ⟨controlledNot_subtype_mem_toffoliGates huS hS,
      (actsWithin_controlledNot_subtype u S).mono (Set.insert_subset_insert Set.subset_union_left)⟩
  · exact exists_ladder_word huS huD hSD (by omega) hD

section Controls

variable {u : W} (C : Finset {v // v ≠ u})

private theorem subtype_map_val : (C.map (Embedding.subtype _)).subtype (· ≠ u) = C := by
  ext v
  simp [v.property]

variable {C}

/-- **The ladder with prescribed borrowed bits.** For a set `C` of `m ≥ 3` controls and a set `D` of
at least `m - 2` further positions, the `Cᵐ`-NOT of `u` is a word of `4 (m - 2)` Toffoli gates which
act within `u`, `C` and `D`. The word borrows the bits in `D`. -/
theorem exists_toffoli_word_controlledNot_of_card_le_card_add_two {D : Finset W} (hu : u ∉ D)
    (hCD : ∀ v ∈ C, (v : W) ∉ D) (h3 : 3 ≤ #C) (hD : #C ≤ #D + 2) :
    ∃ l : List (Perm (W → ZMod 2)), l.length = 4 * (#C - 2) ∧
      (∀ g ∈ l, g ∈ toffoliGates W ∧
        ActsWithin (insert u (Subtype.val '' (C : Set {v // v ≠ u}) ∪ (D : Set W))) g) ∧
      l.prod = controlledNot u C := by
  have := exists_ladder_word (S := C.map (Embedding.subtype _)) (by simp) hu
    (disjoint_left.2 fun w hw ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hw
      exact hCD v hv) (by rwa [card_map]) (by rwa [card_map])
  rwa [card_map, subtype_map_val, coe_map] at this

/-- **One borrowed bit.** For a set `C` of `k ≥ 3` controls and one further position `b`, the
`Cᵏ`-NOT of `u` is a word of Toffoli gates which act within `u`, `b` and `C`, and borrow the bit
`b`: a word of `4` gates for `k = 3`, of `10` gates for `k = 4`, and of `8 (k - 3)` gates for
`k ≥ 5`. -/
theorem exists_toffoli_word_controlledNot {b : W} (hb : b ≠ u) (hbC : ∀ v ∈ C, (v : W) ≠ b)
    (h3 : 3 ≤ #C) :
    ∃ l : List (Perm (W → ZMod 2)),
      l.length = (if #C = 3 then 4 else if #C = 4 then 10 else 8 * (#C - 3)) ∧
      (∀ g ∈ l, g ∈ toffoliGates W ∧
        ActsWithin (insert u (insert b (Subtype.val '' (C : Set {v // v ≠ u})))) g) ∧
      l.prod = controlledNot u C := by
  -- Split the controls into `S`, of size `⌈(k + 1) / 2⌉`, and the rest `T`.
  set A := C.map (Embedding.subtype _) with hA
  have huA : u ∉ A := by simp [hA]
  have hbA : b ∉ A := fun h ↦ by
    obtain ⟨v, hv, h⟩ := mem_map.1 h
    exact hbC v hv h
  have hcard : #A = #C := card_map _
  obtain ⟨S, hSA, hS⟩ := exists_subset_card_eq (show (#C + 2) / 2 ≤ #A by omega)
  have hT : #(A \ S) = #C - (#C + 2) / 2 := by rw [card_sdiff_of_subset hSA, hS, hcard]
  have hbS : b ∉ S := fun h ↦ hbA (hSA h)
  have huS : u ∉ S := fun h ↦ huA (hSA h)
  have hbT : b ∉ A \ S := fun h ↦ hbA (mem_sdiff.1 h).1
  have huT : u ∉ A \ S := fun h ↦ huA (mem_sdiff.1 h).1
  have hbuT : #(insert b (A \ S)) = #C - (#C + 2) / 2 + 1 := by rw [card_insert_of_notMem hbT, hT]
  have huuT : #(insert u (A \ S)) = #C - (#C + 2) / 2 + 1 := by rw [card_insert_of_notMem huT, hT]
  -- The gates targeting `u` borrow bits of `S`, those targeting `b` borrow `u` and bits of `T`.
  obtain ⟨l₁, hl₁, hg₁, hp₁⟩ := exists_word_of_two_le_card (u := u) (S := insert b (A \ S)) (D := S)
    (by simp [hb.symm, huA]) huS (disjoint_insert_left.2 ⟨hbS, sdiff_disjoint⟩)
    (by omega) (by omega)
  obtain ⟨l₂, hl₂, hg₂, hp₂⟩ := exists_word_of_two_le_card (u := b) (S := S) (D := insert u (A \ S))
    hbS (by simp [hb, hbA]) (disjoint_insert_right.2 ⟨huS, disjoint_sdiff⟩) (by omega) (by omega)
  have hI₁ : (insert u (↑(insert b (A \ S)) ∪ ↑S) : Set W) ⊆ insert u (insert b (A : Set W)) :=
    fun w _ ↦ by have := @hSA w; simp_all only [coe_insert, coe_sdiff]; grind
  have hI₂ : (insert b (↑S ∪ ↑(insert u (A \ S))) : Set W) ⊆ insert u (insert b (A : Set W)) :=
    fun w _ ↦ by have := @hSA w; simp_all only [coe_insert, coe_sdiff]; grind
  refine ⟨(l₁ ++ l₂) ++ (l₁ ++ l₂), ?_, fun g hg ↦ ?_, ?_⟩
  · simp only [List.length_append, hl₁, hl₂, hbuT, hS]
    split_ifs <;> omega
  · rw [← Embedding.coe_subtype, ← coe_map, ← hA]
    obtain hg | hg : g ∈ l₁ ∨ g ∈ l₂ := by
      simp only [List.mem_append] at hg
      tauto
    · exact ⟨(hg₁ g hg).1, (hg₁ g hg).2.mono hI₁⟩
    · exact ⟨(hg₂ g hg).1, (hg₂ g hg).2.mono hI₂⟩
  · rw [List.prod_append, List.prod_append, hp₁, hp₂, ← sq,
      sq_controlledNot_mul_controlledNot hb hbS huS hbT huT disjoint_sdiff,
      union_sdiff_of_subset hSA, subtype_map_val]

variable [Fintype W]

/-- **The ladder** (Barenco et al., Lemma 7.2). On at least `2 m - 1` positions, `m ≥ 3`, a
`Cᵐ`-NOT is a word of `4 (m - 2)` Toffoli gates which act within its target, its controls and a set
`D` of `m - 2` further positions. The word borrows the bits in `D`. -/
theorem exists_toffoli_word_controlledNot_of_two_mul_sub_one_le_card (h3 : 3 ≤ #C)
    (hW : 2 * #C - 1 ≤ Fintype.card W) :
    ∃ (D : Finset W) (l : List (Perm (W → ZMod 2))), #D = #C - 2 ∧ u ∉ D ∧ (∀ v ∈ C, (v : W) ∉ D) ∧
      l.length = 4 * (#C - 2) ∧
      (∀ g ∈ l, g ∈ toffoliGates W ∧
        ActsWithin (insert u (Subtype.val '' (C : Set {v // v ≠ u}) ∪ (D : Set W))) g) ∧
      l.prod = controlledNot u C := by
  have hcard : #(insert u (C.map (Embedding.subtype _)))ᶜ = Fintype.card W - (#C + 1) := by
    rw [card_compl, card_insert_of_notMem (by simp), card_map]
  obtain ⟨D, hD, hDC⟩ := exists_subset_card_eq
    (show #C - 2 ≤ #(insert u (C.map (Embedding.subtype _)))ᶜ by omega)
  have huD : u ∉ D := fun h ↦ mem_compl.1 (hD h) (mem_insert_self _ _)
  have hCD : ∀ v ∈ C, (v : W) ∉ D := fun v hv h ↦
    mem_compl.1 (hD h) (mem_insert_of_mem (mem_map_of_mem _ hv))
  obtain ⟨l, hl⟩ := exists_toffoli_word_controlledNot_of_card_le_card_add_two huD hCD h3 (by omega)
  exact ⟨D, l, hDC, huD, hCD, hl⟩

/-- **One borrowed bit** (Barenco et al., Corollary 7.4). On at least `k + 2` positions, `k ≥ 5`, a
`Cᵏ`-NOT is a word of `8 (k - 3)` Toffoli gates which act within its target, its controls and one
further position `b`. The word borrows the bit `b`. -/
theorem exists_toffoli_word_controlledNot_of_add_two_le_card (h5 : 5 ≤ #C)
    (hW : #C + 2 ≤ Fintype.card W) :
    ∃ (b : W) (l : List (Perm (W → ZMod 2))), b ≠ u ∧ (∀ v ∈ C, (v : W) ≠ b) ∧
      l.length = 8 * (#C - 3) ∧
      (∀ g ∈ l, g ∈ toffoliGates W ∧
        ActsWithin (insert u (insert b (Subtype.val '' (C : Set {v // v ≠ u})))) g) ∧
      l.prod = controlledNot u C := by
  obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card
    (s := insert u (C.map (Embedding.subtype _))) (t := univ) (by
      rw [card_insert_of_notMem (by simp), card_map, card_univ]
      omega)
  have hbu : b ≠ u := fun h ↦ hb (mem_insert.2 (.inl h))
  have hbC : ∀ v ∈ C, (v : W) ≠ b := fun v hv h ↦
    hb (mem_insert_of_mem (mem_map.2 ⟨v, hv, h⟩))
  obtain ⟨l, hl, hl'⟩ := exists_toffoli_word_controlledNot hbu hbC (by omega)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hl
  exact ⟨b, l, hbu, hbC, hl, hl'⟩

end Controls

end TauCeti
