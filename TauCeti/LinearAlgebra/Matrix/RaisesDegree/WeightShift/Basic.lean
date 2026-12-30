/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Matrix.Mul
import TauCeti.Data.Matrix.Mul

/-!
# Matrices which shift a weight into a set

Let `w : n → M` give a weight in an additive group to each index. A matrix `X` shifts the weight
into a set `S` if `X i j ≠ 0` implies `w i - w j ∈ S`. Weight shifts are kept by sums, differences
and scalar multiples, and they add under multiplication.

Special cases are `Matrix.RaisesDegree w d X`, with `M = ℤ` and `S = Set.Ici d`
(`Matrix.raisesDegree_iff_hasWeightShift`), and `Matrix.VanishesBelow r X` for matrices indexed by
`Fin n`, with the weight `-i` of the index `i` and `S = Set.Ici r`
(`Matrix.vanishesBelow_iff_hasWeightShift`). For `S = {p}` it is the support in the weight `p` of
`TauCeti.LinearAlgebra.Matrix.WeightSupport`.

The results for an ordered group of weights are in
`TauCeti.LinearAlgebra.Matrix.RaisesDegree.WeightShift`.

## Main definitions and results

* `Matrix.HasWeightShift`: the support condition.
* `Matrix.HasWeightShift.of_sub_one`: adding the identity when zero is an allowed shift.
* `Matrix.HasWeightShift.mul`: the weight shifts add under multiplication.
* `Matrix.HasWeightShift.mem_add_of_mulVec_ne_zero`: the action on vectors with supported weights.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, Proposition 4.24.
-/

public section

open scoped Pointwise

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
  simpa only [hasWeightShift_iff, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    sub_eq_add_neg] using hX.add hY.neg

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
  rwa [Matrix.eq_of_one_apply_ne_zero (g := w) i j h, sub_self]

/-- If `X - 1` shifts into a set containing zero, so does `X`. -/
theorem HasWeightShift.of_sub_one [DecidableEq n] [AddGroupWithOne R] {X : Matrix n n R}
    (hX : HasWeightShift w S (X - 1)) (h0 : (0 : M) ∈ S) : HasWeightShift w S X :=
  sub_add_cancel X 1 ▸ hX.add (hasWeightShift_one w h0)

/-- Products add the weight shifts. -/
theorem HasWeightShift.mul [Fintype n] [NonUnitalNonAssocSemiring R] {X Y : Matrix n n R}
    (hX : HasWeightShift w S X) (hY : HasWeightShift w T Y) :
    HasWeightShift w (S + T) (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨_, hX i l (left_ne_zero_of_mul hl), _, hY l j (right_ne_zero_of_mul hl),
    sub_add_sub_cancel _ _ _⟩

/-- Positive powers preserve shifts into an additively closed set, even if it excludes zero. -/
theorem HasWeightShift.pow_succ [Fintype n] [DecidableEq n] [Semiring R] {X : Matrix n n R}
    (hX : HasWeightShift w S X) (hS : S + S ⊆ S) (k : ℕ) :
    HasWeightShift w S (X ^ (k + 1)) := by
  induction k with
  | zero => simpa only [Nat.zero_add, pow_one] using hX
  | succ k ih =>
    rw [_root_.pow_succ X (k + 1)]
    exact (ih.mul hX).mono hS

/-- Powers preserve the weight shift into a set which contains `0` and is closed under addition. -/
theorem HasWeightShift.pow [Fintype n] [DecidableEq n] [Semiring R] {X : Matrix n n R}
    (hX : HasWeightShift w S X) (h0 : (0 : M) ∈ S) (hS : S + S ⊆ S) (k : ℕ) :
    HasWeightShift w S (X ^ k) := by
  cases k with
  | zero => exact pow_zero X ▸ hasWeightShift_one w h0
  | succ k => exact hX.pow_succ hS k

/-- If `X` shifts the weight into `S` and `v` is supported on the indices with weight in `T`, then
`X *ᵥ v` is supported on the indices with weight in `S + T`. -/
theorem HasWeightShift.mem_add_of_mulVec_ne_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    {X : Matrix n n R} (hX : HasWeightShift w S X) {v : n → R} (hv : ∀ j, v j ≠ 0 → w j ∈ T)
    {i : n} (hi : (X *ᵥ v) i ≠ 0) : w i ∈ S + T := by
  rw [Matrix.mulVec_apply_eq_sum] at hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact ⟨_, hX i j (left_ne_zero_of_mul hj), _, hv j (right_ne_zero_of_mul hj),
    sub_add_cancel _ _⟩

end AddGroup

end Matrix
