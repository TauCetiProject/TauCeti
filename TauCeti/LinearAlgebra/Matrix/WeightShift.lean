/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.UpperLower
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing

/-!
# Matrices which raise a weight

Let `w : n → M` give a weight in an ordered abelian group to each index. A matrix `X` shifts the
weight into a set `S` if `X i j ≠ 0` implies `w i - w j ∈ S`. For an upper set `S` of positive
elements, the invertible matrices `g` such that `g - 1` shifts the weight into `S` form a subgroup,
and the commutator of the subgroups for `S` and `T` lies in the subgroup for `S + T`.
With `S = Set.Ici s` this is the filtration of a filtration-preserving matrix group by the amount
by which `g - 1` raises the weight.

## Main definitions and results

* `Matrix.HasWeightShift`: the support condition.
* `Matrix.isNilpotent_of_forall_ne_zero_lt`: a matrix which strictly raises a weight is nilpotent.
* `Matrix.GeneralLinearGroup.weightShiftSubgroup`: the subgroup.
* `Matrix.GeneralLinearGroup.commutator_weightShiftSubgroup_le`: the commutator bound.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, Proposition 4.24.
-/

public section

open scoped Pointwise commutatorElement

/-- Adding a set of nonnegative elements to an upper set gives a subset of the upper set. -/
theorem IsUpperSet.add_subset_of_subset_Ici {M : Type*} [AddCommMonoid M] [Preorder M]
    [AddLeftMono M] {S T : Set M} (hS : IsUpperSet S) (hT : T ⊆ Set.Ici 0) : S + T ⊆ S := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hS (le_add_of_nonneg_right (hT hb)) ha

namespace Matrix

variable {n M R : Type*}

section Nilpotent

variable [Fintype n] [DecidableEq n] [Preorder M] [Semiring R] {w : n → M}

/-- A square matrix whose nonzero entries `X i j` all satisfy `w j < w i` is nilpotent. -/
theorem isNilpotent_of_forall_ne_zero_lt {X : Matrix n n R} (hX : ∀ i j, X i j ≠ 0 → w j < w i) :
    IsNilpotent X := by
  classical
  let r : n → ℕ := fun i ↦ (Finset.univ.filter fun l ↦ w l < w i).card
  have key : ∀ (k : ℕ) (i j : n), (X ^ k) i j ≠ 0 → k + r j ≤ r i := by
    intro k
    induction k with
    | zero =>
      intro i j h
      obtain rfl : i = j := by
        by_contra hij
        exact h (by rw [pow_zero, one_apply_ne hij])
      rw [Nat.zero_add]
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hlj := hX l j (right_ne_zero_of_mul hl)
      have hr : r j < r l := by
        refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          exact hm.trans hlj
        · have : j ∈ Finset.univ.filter fun m ↦ w m < w j :=
            hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlj⟩)
          exact lt_irrefl _ (Finset.mem_filter.1 this).2
      have := ih i l (left_ne_zero_of_mul hl)
      omega
  refine ⟨Fintype.card n, Matrix.ext fun i j ↦ ?_⟩
  by_contra h
  have h1 := key _ i j h
  have h2 : r i < Fintype.card n :=
    Finset.card_lt_univ_of_notMem (x := i) (by simp)
  omega

end Nilpotent

/-- The matrix `X` shifts the weight `w` into `S`: every nonzero entry `X i j` satisfies
`w i - w j ∈ S`. -/
def HasWeightShift [Sub M] [Zero R] (w : n → M) (S : Set M) (X : Matrix n n R) : Prop :=
  ∀ i j, X i j ≠ 0 → w i - w j ∈ S

/-- Characterization of `Matrix.HasWeightShift` by the entries. -/
theorem hasWeightShift_iff [Sub M] [Zero R] {w : n → M} {S : Set M} {X : Matrix n n R} :
    HasWeightShift w S X ↔ ∀ i j, X i j ≠ 0 → w i - w j ∈ S :=
  Iff.rfl

/-- A larger set of shifts gives a weaker condition. -/
theorem HasWeightShift.mono [Sub M] [Zero R] {w : n → M} {S T : Set M} {X : Matrix n n R}
    (hX : HasWeightShift w S X) (h : S ⊆ T) : HasWeightShift w T X :=
  fun i j hij ↦ h (hX i j hij)

/-- The zero matrix shifts every weight into every set. -/
@[simp]
theorem hasWeightShift_zero [Sub M] [Zero R] (w : n → M) (S : Set M) :
    HasWeightShift w S (0 : Matrix n n R) :=
  fun _ _ h ↦ (h rfl).elim

/-- The identity matrix has weight shift in any set containing `0`. -/
theorem hasWeightShift_one [DecidableEq n] [AddGroup M] [Zero R] [One R] (w : n → M) {S : Set M}
    (hS : (0 : M) ∈ S) : HasWeightShift w S (1 : Matrix n n R) := by
  intro i j h
  obtain rfl : i = j := by
    by_contra hij
    exact h (one_apply_ne hij)
  rwa [sub_self]

/-- Sums preserve the weight shift. -/
theorem HasWeightShift.add [Sub M] [AddZeroClass R] {w : n → M} {S : Set M} {X Y : Matrix n n R}
    (hX : HasWeightShift w S X) (hY : HasWeightShift w S Y) : HasWeightShift w S (X + Y) := by
  intro i j h
  by_cases hx : X i j = 0
  · exact hY i j (by simpa [hx] using h)
  · exact hX i j hx

/-- Negation preserves the weight shift. -/
theorem HasWeightShift.neg [Sub M] [Ring R] {w : n → M} {S : Set M}
    {X : Matrix n n R} (hX : HasWeightShift w S X) : HasWeightShift w S (-X) :=
  fun i j h ↦ hX i j fun h0 ↦ h (by rw [Matrix.neg_apply, h0, neg_zero])

/-- Products add the weight shifts. -/
theorem HasWeightShift.mul [Fintype n] [AddCommGroup M] [NonUnitalNonAssocSemiring R] {w : n → M}
    {S T : Set M} {X Y : Matrix n n R} (hX : HasWeightShift w S X) (hY : HasWeightShift w T Y) :
    HasWeightShift w (S + T) (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨_, hX i l (left_ne_zero_of_mul hl), _, hY l j (right_ne_zero_of_mul hl),
    sub_add_sub_cancel _ _ _⟩

namespace GeneralLinearGroup

variable [Fintype n] [DecidableEq n] [AddCommGroup M] [PartialOrder M] [IsOrderedAddMonoid M]
  [Ring R] {w : n → M} {S T : Set M}

variable (w) in
/-- The invertible matrices `g` such that `g - 1` shifts the weight `w` into the upper set `S` of
positive elements. -/
def weightShiftSubgroup (S : Set M) (hS : IsUpperSet S) (h0 : S ⊆ Set.Ioi 0) :
    Subgroup (GL n R) where
  carrier := {g | HasWeightShift w S ((g : Matrix n n R) - 1)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    have hSS := hS.add_subset_of_subset_Ici (h0.trans Set.Ioi_subset_Ici_self)
    have : ((g * h : GL n R) : Matrix n n R) - 1 =
        ((g : Matrix n n R) - 1) * ((h : Matrix n n R) - 1) + ((g : Matrix n n R) - 1) +
          ((h : Matrix n n R) - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [Set.mem_ofPred_eq, this]
    exact (((HasWeightShift.mul hg hh).mono hSS).add hg).add hh
  inv_mem' {g} hg := by
    have hI : S ⊆ Set.Ici 0 := h0.trans Set.Ioi_subset_Ici_self
    set X : Matrix n n R := (g : Matrix n n R) - 1 with hX
    have hnil : IsNilpotent (-X) :=
      (isNilpotent_of_forall_ne_zero_lt (w := w) fun i j h ↦ sub_pos.1 (h0 (hg i j h))).neg
    obtain ⟨N, hN⟩ := hnil
    have hpow : ∀ k, HasWeightShift w (Set.Ici 0) ((-X) ^ k) := by
      intro k
      induction k with
      | zero => rw [pow_zero]; exact hasWeightShift_one w Set.self_mem_Ici
      | succ k ih =>
        rw [pow_succ]
        exact (ih.mul (hg.neg.mono hI)).mono
          (IsUpperSet.add_subset_of_subset_Ici (fun _ _ h ha ↦ le_trans ha h) subset_rfl)
    have hsum : HasWeightShift w (Set.Ici 0) (∑ k ∈ Finset.range N, (-X) ^ k) :=
      Finset.sum_induction _ _ (fun _ _ ↦ HasWeightShift.add) (hasWeightShift_zero _ _)
        fun k _ ↦ hpow k
    have hinv : ((g⁻¹ : GL n R) : Matrix n n R) = ∑ k ∈ Finset.range N, (-X) ^ k := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      have h := mul_neg_geom_sum (-X) N
      rwa [hN, sub_zero, sub_neg_eq_add, hX, add_sub_cancel] at h
    have : ((g⁻¹ : GL n R) : Matrix n n R) - 1 = -X * ((g⁻¹ : GL n R) : Matrix n n R) := by
      rw [hX, neg_sub, sub_mul, one_mul, Units.mul_inv]
    rw [Set.mem_ofPred_eq, this, hinv]
    exact (hg.neg.mul hsum).mono (hS.add_subset_of_subset_Ici subset_rfl)

/-- Membership in `weightShiftSubgroup`. -/
@[simp]
theorem mem_weightShiftSubgroup {hS : IsUpperSet S} {h0 : S ⊆ Set.Ioi 0} {g : GL n R} :
    g ∈ weightShiftSubgroup w S hS h0 ↔ HasWeightShift w S ((g : Matrix n n R) - 1) :=
  Iff.rfl

/-- A smaller set of shifts gives a smaller subgroup. -/
theorem weightShiftSubgroup_mono {hS : IsUpperSet S} {h0 : S ⊆ Set.Ioi 0} {hT : IsUpperSet T}
    {h0' : T ⊆ Set.Ioi 0} (h : S ⊆ T) :
    weightShiftSubgroup (R := R) w S hS h0 ≤ weightShiftSubgroup w T hT h0' :=
  fun _ hg ↦ HasWeightShift.mono hg h

/-- The commutator of the subgroups for the shifts `S` and `T` lies in the subgroup for `S + T`. -/
theorem commutator_weightShiftSubgroup_le (hS : IsUpperSet S) (h0 : S ⊆ Set.Ioi 0)
    (hT : IsUpperSet T) (h0' : T ⊆ Set.Ioi 0) :
    ⁅weightShiftSubgroup (R := R) w S hS h0, weightShiftSubgroup (R := R) w T hT h0'⁆ ≤
      weightShiftSubgroup (R := R) w (S + T) hT.add_left
        ((hS.add_subset_of_subset_Ici (h0'.trans Set.Ioi_subset_Ici_self)).trans h0) := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  have nonneg : ∀ k ∈ weightShiftSubgroup (R := R) w S hS h0 ⊔ weightShiftSubgroup w T hT h0',
      HasWeightShift w (Set.Ici 0) (k : Matrix n n R) := by
    have hle : weightShiftSubgroup (R := R) w S hS h0 ⊔ weightShiftSubgroup w T hT h0' ≤
        weightShiftSubgroup w (Set.Ioi 0) (fun _ _ h ha ↦ lt_of_lt_of_le ha h) subset_rfl :=
      sup_le (weightShiftSubgroup_mono h0) (weightShiftSubgroup_mono h0')
    intro k hk
    have := ((mem_weightShiftSubgroup.1 (hle hk)).mono Set.Ioi_subset_Ici_self).add
      (hasWeightShift_one w (Set.self_mem_Ici (a := (0 : M))))
    rwa [sub_add_cancel] at this
  have hXY := HasWeightShift.mul (mem_weightShiftSubgroup.1 hg) (mem_weightShiftSubgroup.1 hh)
  have hYX := HasWeightShift.mul (mem_weightShiftSubgroup.1 hh) (mem_weightShiftSubgroup.1 hg)
  rw [add_comm T S] at hYX
  have : ((⁅g, h⁆ : GL n R) : Matrix n n R) - 1 =
      (((g : Matrix n n R) - 1) * ((h : Matrix n n R) - 1) +
        -(((h : Matrix n n R) - 1) * ((g : Matrix n n R) - 1))) *
          ((g⁻¹ * h⁻¹ : GL n R) : Matrix n n R) := by
    have e : ((g : Matrix n n R) - 1) * ((h : Matrix n n R) - 1) +
        -(((h : Matrix n n R) - 1) * ((g : Matrix n n R) - 1)) =
          ((g * h : GL n R) : Matrix n n R) - ((h * g : GL n R) : Matrix n n R) := by
      rw [Units.val_mul, Units.val_mul]; noncomm_ring
    rw [e, sub_mul, ← Units.val_mul, ← Units.val_mul, commutatorElement_def]
    simp [mul_assoc]
  rw [mem_weightShiftSubgroup, this]
  refine ((hXY.add hYX.neg).mul (nonneg _ (mul_mem ?_ ?_))).mono
    (hT.add_left.add_subset_of_subset_Ici subset_rfl)
  · exact inv_mem (Subgroup.mem_sup_left hg)
  · exact inv_mem (Subgroup.mem_sup_right hh)

end GeneralLinearGroup

end Matrix
