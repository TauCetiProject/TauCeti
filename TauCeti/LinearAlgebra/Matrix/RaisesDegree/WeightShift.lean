/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Algebra.Order.UpperLower
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Algebra.Quasiregular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Matrices which shift a weight into a set

Let `w : n → M` give a weight in an additive group to each index. A matrix `X` shifts the weight
into a set `S` if `X i j ≠ 0` implies `w i - w j ∈ S`. Weight shifts add under multiplication. For
an ordered group `M` and a set `S` of positive elements such a matrix is nilpotent, and if `S` is
moreover an upper set, `g⁻¹ - 1` shifts the weight into `S` whenever `g - 1` does.

For `M = ℤ` and `S = Set.Ici d` the condition is `Matrix.RaisesDegree w d X`, by
`Matrix.raisesDegree_iff_hasWeightShift`. For `S = {p}` it is the support in the weight `p` of
`TauCeti.LinearAlgebra.Matrix.WeightSupport`.

## Main definitions and results

* `Matrix.HasWeightShift`: the support condition.
* `Matrix.HasWeightShift.mul`: the weight shifts add under multiplication.
* `Matrix.HasWeightShift.mem_add_of_mulVec_ne_zero`: the action on vectors with supported weights.
* `Matrix.HasWeightShift.isNilpotent`: a matrix with positive weight shifts is nilpotent.
* `Matrix.HasWeightShift.units_inv_sub_one`: passage to the inverse.
* `Matrix.HasWeightShift.commutator_sub_one`: the weight shifts of a commutator.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, Proposition 4.24.
-/

public section

open scoped Pointwise commutatorElement

namespace Matrix

variable {n M R : Type*} {w : n → M} {S T : Set M}

section Sub

variable [Sub M]

/-- The matrix `X` shifts the weight `w` into `S`: every nonzero entry `X i j` satisfies
`w i - w j ∈ S`. -/
def HasWeightShift [Zero R] (w : n → M) (S : Set M) (X : Matrix n n R) : Prop :=
  ∀ i j, X i j ≠ 0 → w i - w j ∈ S

/-- Characterization of `Matrix.HasWeightShift` by the entries. -/
theorem hasWeightShift_iff [Zero R] {X : Matrix n n R} :
    HasWeightShift w S X ↔ ∀ i j, X i j ≠ 0 → w i - w j ∈ S :=
  Iff.rfl

/-- The entries of a matrix vanish where the weight difference is not an allowed shift. -/
theorem HasWeightShift.apply_eq_zero [Zero R] {X : Matrix n n R} (hX : HasWeightShift w S X)
    {i j : n} (hij : w i - w j ∉ S) : X i j = 0 :=
  not_not.1 fun h ↦ hij (hX i j h)

/-- A larger set of shifts gives a weaker condition. -/
theorem HasWeightShift.mono [Zero R] {X : Matrix n n R} (hX : HasWeightShift w S X) (h : S ⊆ T) :
    HasWeightShift w T X :=
  fun i j hij ↦ h (hX i j hij)

variable (w S) in
/-- The zero matrix shifts every weight into every set. -/
@[simp]
theorem hasWeightShift_zero [Zero R] : HasWeightShift w S (0 : Matrix n n R) :=
  fun _ _ h ↦ (h rfl).elim

/-- Sums preserve the weight shift. -/
theorem HasWeightShift.add [AddZeroClass R] {X Y : Matrix n n R} (hX : HasWeightShift w S X)
    (hY : HasWeightShift w S Y) : HasWeightShift w S (X + Y) := by
  intro i j h
  by_cases hx : X i j = 0
  · exact hY i j (by simpa [hx] using h)
  · exact hX i j hx

/-- Negation preserves the weight shift. -/
theorem HasWeightShift.neg [NegZeroClass R] {X : Matrix n n R} (hX : HasWeightShift w S X) :
    HasWeightShift w S (-X) :=
  fun i j h ↦ hX i j fun h0 ↦ h (by rw [Matrix.neg_apply, h0, neg_zero])

/-- Differences preserve the weight shift. -/
theorem HasWeightShift.sub [SubNegZeroMonoid R] {X Y : Matrix n n R} (hX : HasWeightShift w S X)
    (hY : HasWeightShift w S Y) : HasWeightShift w S (X - Y) := by
  intro i j h
  by_cases hx : X i j = 0
  · exact hY i j fun hy ↦ h (by rw [Matrix.sub_apply, hx, hy, sub_zero])
  · exact hX i j hx

/-- Scalar multiples preserve the weight shift. -/
theorem HasWeightShift.smul {A : Type*} [Zero R] [SMulZeroClass A R] {X : Matrix n n R}
    (hX : HasWeightShift w S X) (c : A) : HasWeightShift w S (c • X) :=
  fun i j h ↦ hX i j fun h0 ↦ h (by rw [Matrix.smul_apply, h0, smul_zero])

/-- Finite sums preserve the weight shift. -/
theorem HasWeightShift.sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {X : ι → Matrix n n R}
    (hX : ∀ i ∈ s, HasWeightShift w S (X i)) : HasWeightShift w S (∑ i ∈ s, X i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ HasWeightShift.add) (hasWeightShift_zero _ _) hX

end Sub

section AddGroup

variable [AddGroup M]

variable (w) in
/-- The identity matrix has weight shift in any set containing `0`. -/
theorem hasWeightShift_one [DecidableEq n] [Zero R] [One R] (hS : (0 : M) ∈ S) :
    HasWeightShift w S (1 : Matrix n n R) := by
  intro i j h
  obtain rfl : i = j := by
    by_contra hij
    exact h (one_apply_ne hij)
  rwa [sub_self]

/-- Products add the weight shifts. -/
theorem HasWeightShift.mul [Fintype n] [NonUnitalNonAssocSemiring R] {X Y : Matrix n n R}
    (hX : HasWeightShift w S X) (hY : HasWeightShift w T Y) :
    HasWeightShift w (S + T) (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨_, hX i l (left_ne_zero_of_mul hl), _, hY l j (right_ne_zero_of_mul hl),
    sub_add_sub_cancel _ _ _⟩

/-- Powers preserve the weight shift into a set which contains `0` and is closed under addition. -/
theorem HasWeightShift.pow [Fintype n] [DecidableEq n] [Semiring R] {X : Matrix n n R}
    (hX : HasWeightShift w S X) (h0 : (0 : M) ∈ S) (hS : S + S ⊆ S) (k : ℕ) :
    HasWeightShift w S (X ^ k) := by
  induction k with
  | zero => exact pow_zero X ▸ hasWeightShift_one w h0
  | succ k ih => exact pow_succ X k ▸ (ih.mul hX).mono hS

/-- If `X` shifts the weight into `S` and `v` is supported on the indices with weight in `T`, then
`X *ᵥ v` is supported on the indices with weight in `S + T`. -/
theorem HasWeightShift.mem_add_of_mulVec_ne_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    {X : Matrix n n R} (hX : HasWeightShift w S X) {v : n → R} (hv : ∀ j, v j ≠ 0 → w j ∈ T)
    {i : n} (hi : (X *ᵥ v) i ≠ 0) : w i ∈ S + T := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact ⟨_, hX i j (left_ne_zero_of_mul hj), _, hv j (right_ne_zero_of_mul hj),
    sub_add_cancel _ _⟩

end AddGroup

section Ordered

variable [DecidableEq n]

section AddGroup

variable [AddGroup M] [Preorder M]

/-- If `X - 1` has nonnegative weight shifts, so has `X`. -/
theorem HasWeightShift.of_sub_one [AddGroupWithOne R] {X : Matrix n n R}
    (hX : HasWeightShift w S (X - 1)) (hS : S ⊆ Set.Ici 0) : HasWeightShift w (Set.Ici 0) X :=
  sub_add_cancel X 1 ▸ (hX.mono hS).add (hasWeightShift_one w Set.self_mem_Ici)

variable [Fintype n]

/-- A matrix with positive weight shifts is nilpotent. -/
theorem HasWeightShift.isNilpotent [AddRightStrictMono M] [Semiring R] {X : Matrix n n R}
    (hX : HasWeightShift w S X) (hS : S ⊆ Set.Ioi 0) : IsNilpotent X := by
  -- Compare the weights in a linear extension of the partial order attached to `M`.
  let f : M → LinearExtension (Antisymmetrization M (· ≤ ·)) :=
    fun a ↦ toLinearExtension (toAntisymmetrization (· ≤ ·) a)
  have hmono : StrictMono f :=
    (toLinearExtension.monotone.strictMono_of_injective fun _ _ h ↦ h).comp fun _ _ h ↦ h
  refine isNilpotent_of_apply_eq_zero_of_le
    (b := fun i ↦ OrderDual.toDual (f (w i))) fun i j hij ↦ ?_
  exact hX.apply_eq_zero fun h ↦
    (hmono (sub_pos.1 (hS h))).not_ge (OrderDual.toDual_le_toDual.1 hij)

variable [AddLeftMono M] [Ring R]

/-- If `X - 1` and `Y - 1` shift the weight into an upper set of nonnegative elements, so does
`X * Y - 1`. -/
theorem HasWeightShift.mul_sub_one {X Y : Matrix n n R} (hX : HasWeightShift w S (X - 1))
    (hY : HasWeightShift w S (Y - 1)) (hS : IsUpperSet S) (h0 : S ⊆ Set.Ici 0) :
    HasWeightShift w S (X * Y - 1) := by
  rw [TauCeti.mul_sub_one_eq_add_add_mul]
  exact (hX.add hY).add ((hX.mul hY).mono (hS.add_subset_of_subset_Ici h0))

/-- If `g - 1` shifts the weight into an upper set of positive elements, so does `g⁻¹ - 1`. -/
theorem HasWeightShift.units_inv_sub_one [AddRightStrictMono M] {g : (Matrix n n R)ˣ}
    (hg : HasWeightShift w S ((g : Matrix n n R) - 1)) (hS : IsUpperSet S)
    (h0 : S ⊆ Set.Ioi 0) : HasWeightShift w S (((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) - 1) := by
  have hI : S ⊆ Set.Ici 0 := h0.trans Set.Ioi_subset_Ici_self
  set X : Matrix n n R := (g : Matrix n n R) - 1 with hX
  obtain ⟨N, hN⟩ := (hg.isNilpotent h0).neg
  have hsum : HasWeightShift w (Set.Ici 0) (∑ k ∈ Finset.range N, (-X) ^ k) :=
    HasWeightShift.sum fun k _ ↦ (hg.neg.mono hI).pow Set.self_mem_Ici
      ((IsUpperSet.Ici 0).add_subset_of_subset_Ici subset_rfl) k
  have hinv : ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) = ∑ k ∈ Finset.range N, (-X) ^ k := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    have h := mul_neg_geom_sum (-X) N
    rwa [hN, sub_zero, sub_neg_eq_add, hX, add_sub_cancel] at h
  have : ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) - 1 =
      -X * ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) := by
    rw [hX, neg_sub, sub_mul, one_mul, Units.mul_inv]
  rw [this, hinv]
  exact (hg.neg.mul hsum).mono (hS.add_subset_of_subset_Ici subset_rfl)

end AddGroup

variable [Fintype n] [AddCommGroup M] [Preorder M] [IsOrderedAddMonoid M] [Ring R]

/-- If `g - 1` and `h - 1` shift the weight into `S` and `T`, and `g⁻¹` and `h⁻¹` have nonnegative
weight shifts, then `⁅g, h⁆ - 1` shifts the weight into `S + T`. -/
theorem HasWeightShift.commutator_sub_one {g h : (Matrix n n R)ˣ}
    (hg : HasWeightShift w S ((g : Matrix n n R) - 1))
    (hh : HasWeightShift w T ((h : Matrix n n R) - 1)) (hT : IsUpperSet T)
    (hg' : HasWeightShift w (Set.Ici 0) ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R))
    (hh' : HasWeightShift w (Set.Ici 0) ((h⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) :
    HasWeightShift w (S + T) (((⁅g, h⁆ : (Matrix n n R)ˣ) : Matrix n n R) - 1) := by
  have key : ((⁅g, h⁆ : (Matrix n n R)ˣ) : Matrix n n R) - 1 =
      (((g : Matrix n n R) - 1) * ((h : Matrix n n R) - 1) -
        ((h : Matrix n n R) - 1) * ((g : Matrix n n R) - 1)) *
          ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * ((h⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) := by
    have e : ((g : Matrix n n R) - 1) * ((h : Matrix n n R) - 1) -
        ((h : Matrix n n R) - 1) * ((g : Matrix n n R) - 1) =
          (g : Matrix n n R) * h - (h : Matrix n n R) * g := by noncomm_ring
    rw [e, commutatorElement_def]
    simp only [Units.val_mul, sub_mul, Units.mul_inv_cancel_right, Units.mul_inv]
  have hST : IsUpperSet (S + T) := hT.add_left
  have habs := hST.add_subset_of_subset_Ici (T := Set.Ici (0 : M)) subset_rfl
  rw [key]
  exact ((((hg.mul hh).sub (add_comm T S ▸ hh.mul hg)).mul hg').mono habs |>.mul hh').mono habs

end Ordered

end Matrix
