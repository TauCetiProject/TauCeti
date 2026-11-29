/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Monovary
public import TauCeti.Algebra.BigOperators.Finset.WeightedVariance
public import TauCeti.Algebra.Order.Ring.Basic
public import TauCeti.Logic.Function.Basic
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Weighted Chebyshev inequalities

For nonnegative weights, similarly ordered vectors in a linearly ordered commutative semiring
with `IsOrderedRing` and `ExistsAddOfLE` satisfy the weighted Chebyshev inequality.
Oppositely ordered vectors satisfy the reverse inequality. Under `IsStrictOrderedRing`, equality
holds exactly when one vector is constant on the indices of positive weight within the summation
set. Both finite-set
forms allow arbitrary total weight; normalized whole-type forms are provided through the
`Monovary` and `Antivary` dot-notation APIs. Their equality criteria likewise concern the
positive-weight support, giving global constancy when every weight is positive.

The proofs compare diagonal terms and transposed pairs in the weighted double sums without
cancellation. Thus the weak bounds also apply to extended natural numbers. The equality criteria
apply to natural numbers and nonnegative real numbers as well as linearly ordered rings.

## References

Hardy, Littlewood and Pólya, *Inequalities*, Theorem 43;
Bullen, *Handbook of Means and Their Inequalities*, Chapter II, §5.3, Theorem 4.
-/

public section

open Finset
section WeightedPairs

variable {ι R : Type*} [CommSemiring R]

private theorem weighted_cross_pair (u v a b c d : R) :
    (u * a) * (v * d) + (v * b) * (u * c) = u * v * (a * d + b * c) := by
  ring

private theorem weighted_diagonal_pair (u v a b c d : R) :
    u * (v * b * d) + v * (u * a * c) = u * v * (a * c + b * d) := by
  ring

-- Applying the same ordered-additive argument to the order dual gives the reverse bound.
-- Multiplication monotonicity is supplied explicitly, so the dual need not be an ordered ring.
private theorem weighted_pair_le [Preorder R] [IsOrderedAddMonoid R]
    {s : Finset ι} {w a b : ι → R}
    (hmul : ∀ i ∈ s, ∀ j ∈ s, Monotone fun t : R ↦ w i * w j * t)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, a i * b j + a j * b i ≤ a i * b i + a j * b j) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) ≤
      (∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i * b i) := by
  have h := sum_sum_le_sum_sum_of_diag_le_of_pairwise_add_le (s := s)
    (f := fun i j ↦ (w i * a i) * (w j * b j))
    (g := fun i j ↦ w i * (w j * a j * b j))
    (fun i _ ↦ le_of_eq (by ac_rfl)) (fun i hi j hj _ ↦ ?_)
  · simpa only [← mul_sum, ← sum_mul] using h
  · rw [weighted_cross_pair, weighted_diagonal_pair]
    exact hmul i hi j hj (hpair i hi j hj)

end WeightedPairs

variable {ι R : Type*} [CommSemiring R] [LinearOrder R] [ExistsAddOfLE R]

private theorem weighted_pair_eq_iff
    [IsStrictOrderedRing R] {s : Finset ι} {w a b : ι → R}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpair : (∀ i ∈ s, ∀ j ∈ s, a i * b j + a j * b i ≤ a i * b i + a j * b j) ∨
      (∀ i ∈ s, ∀ j ∈ s, a i * b i + a j * b j ≤ a i * b j + a j * b i)) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) =
      (∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i * b i) ↔
      (∀ i ∈ s, 0 < w i → ∀ j ∈ s, 0 < w j → a i = a j) ∨
      (∀ i ∈ s, 0 < w i → ∀ j ∈ s, 0 < w j → b i = b j) := by
  constructor
  · intro heq
    have hs : (∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i * b j + a j * b i)) =
        ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i * b i + a j * b j) := by
      rw [sum_sum_mul_add_cross_eq_two_mul_sum_mul_sum,
        sum_sum_mul_add_diagonal_eq_two_mul_sum_mul_sum, heq]
    have extract {f g : ι → ι → R} (hle : ∀ i ∈ s, ∀ j ∈ s, f i j ≤ g i j)
        (heq : (∑ i ∈ s, ∑ j ∈ s, f i j) = ∑ i ∈ s, ∑ j ∈ s, g i j) :
        ∀ i ∈ s, ∀ j ∈ s, f i j = g i j := by
      rw [← sum_product', ← sum_product'] at heq
      intro i hi j hj
      exact (sum_eq_sum_iff_of_le fun p hp ↦
        hle p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2).mp heq (i, j)
        (mem_product.mpr ⟨hi, hj⟩)
    have hterm (i : ι) (hi : i ∈ s) (hwi : 0 < w i)
        (j : ι) (hj : j ∈ s) (hwj : 0 < w j) :
        a i * b j + a j * b i = a i * b i + a j * b j := by
      apply mul_left_cancel₀ (mul_pos hwi hwj).ne'
      rcases hpair with hp | hp
      · exact extract (fun i hi j hj ↦ mul_le_mul_of_nonneg_left (hp i hi j hj)
          (mul_nonneg (hw i hi) (hw j hj))) hs i hi j hj
      · exact (extract (fun i hi j hj ↦ mul_le_mul_of_nonneg_left (hp i hi j hj)
          (mul_nonneg (hw i hi) (hw j hj))) hs.symm i hi j hj).symm
    have hp := TauCeti.forall_eq_or_forall_eq_of_forall_eq_or_eq
      (a := fun i : {i // i ∈ s ∧ 0 < w i} ↦ a i)
      (b := fun i : {i // i ∈ s ∧ 0 < w i} ↦ b i)
      (fun i j ↦ TauCeti.mul_add_mul_eq_mul_add_mul_iff.mp
        (hterm i i.property.1 i.property.2 j j.property.1 j.property.2))
    rcases hp with ha | hb
    · exact Or.inl fun i hi hwi j hj hwj ↦ ha ⟨i, hi, hwi⟩ ⟨j, hj, hwj⟩
    · exact Or.inr fun i hi hwi j hj hwj ↦ hb ⟨i, hi, hwi⟩ ⟨j, hj, hwj⟩
  · intro hconst
    apply (mul_left_cancel₀ (two_ne_zero : (2 : R) ≠ 0))
    rw [← sum_sum_mul_add_cross_eq_two_mul_sum_mul_sum,
      ← sum_sum_mul_add_diagonal_eq_two_mul_sum_mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rcases (hw i hi).eq_or_lt with hwi | hwi
    · simp [← hwi]
    rcases (hw j hj).eq_or_lt with hwj | hwj
    · simp [← hwj]
    congr 1
    exact TauCeti.mul_add_mul_eq_mul_add_mul_iff.mpr
      (hconst.elim (fun ha ↦ Or.inl (ha i hi hwi j hj hwj))
        (fun hb ↦ Or.inr (hb i hi hwi j hj hwj)))

/-- Weighted Chebyshev inequality on a finite set, with arbitrary nonnegative total weight. -/
theorem MonovaryOn.sum_mul_sum_le_sum_mul_sum [IsOrderedRing R] {s : Finset ι} {w a b : ι → R}
    (hab : MonovaryOn a b s) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) ≤
      (∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i * b i) := by
  exact weighted_pair_le
    (fun i hi j hj ↦ monotone_mul_left_of_nonneg (mul_nonneg (hw i hi) (hw j hj)))
    (fun _ hi _ hj ↦ hab.mul_add_mul_le_mul_add_mul_of_existsAddOfLE hi hj)

/-- Equality in finite weighted Chebyshev for nonnegative weights holds exactly when one
vector is constant on the positive-weight indices in the summation set. -/
theorem MonovaryOn.sum_mul_sum_eq_sum_mul_sum_iff
    [IsStrictOrderedRing R] {s : Finset ι} {w a b : ι → R}
    (hab : MonovaryOn a b s) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) =
      (∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i * b i) ↔
      (∀ i ∈ s, 0 < w i → ∀ j ∈ s, 0 < w j → a i = a j) ∨
      (∀ i ∈ s, 0 < w i → ∀ j ∈ s, 0 < w j → b i = b j) :=
  weighted_pair_eq_iff hw
    (Or.inl fun _ hi _ hj ↦ hab.mul_add_mul_le_mul_add_mul_of_existsAddOfLE hi hj)

/-- Reversed weighted Chebyshev inequality on a finite set, without normalized weights. -/
theorem AntivaryOn.sum_mul_sum_le_sum_mul_sum [IsOrderedRing R] {s : Finset ι} {w a b : ι → R}
    (hab : AntivaryOn a b s) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i * b i) ≤
      (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) := by
  exact weighted_pair_le (R := OrderDual R)
    (fun i hi j hj ↦ (monotone_mul_left_of_nonneg (mul_nonneg (hw i hi) (hw j hj))).dual)
    (fun _ hi _ hj ↦ hab.mul_add_mul_le_mul_add_mul_of_existsAddOfLE hi hj)

/-- Equality in the reversed finite weighted inequality for nonnegative weights holds exactly
when one vector is constant on the positive-weight indices in the summation set. -/
theorem AntivaryOn.sum_mul_sum_eq_sum_mul_sum_iff
    [IsStrictOrderedRing R] {s : Finset ι} {w a b : ι → R}
    (hab : AntivaryOn a b s) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i * b i) =
      (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) ↔
      (∀ i ∈ s, 0 < w i → ∀ j ∈ s, 0 < w j → a i = a j) ∨
      (∀ i ∈ s, 0 < w i → ∀ j ∈ s, 0 < w j → b i = b j) :=
  eq_comm.trans (weighted_pair_eq_iff hw
    (Or.inr fun _ hi _ hj ↦ hab.mul_add_mul_le_mul_add_mul_of_existsAddOfLE hi hj))

variable [Fintype ι]

/-- Chebyshev's inequality for nonnegative weights of total mass one. -/
theorem Monovary.sum_mul_sum_le_sum_mul [IsOrderedRing R] {w a b : ι → R} (hab : Monovary a b)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ i, w i * a i) * (∑ i, w i * b i) ≤ ∑ i, w i * (a i * b i) := by
  simpa only [hw1, one_mul, mul_assoc] using
    (hab.monovaryOn (↑(univ : Finset ι))).sum_mul_sum_le_sum_mul_sum (fun i _ ↦ hw i)

/-- The reversed weighted Chebyshev inequality for oppositely ordered vectors. -/
theorem Antivary.sum_mul_le_sum_mul_sum [IsOrderedRing R] {w a b : ι → R} (hab : Antivary a b)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ i, w i * (a i * b i)) ≤ (∑ i, w i * a i) * (∑ i, w i * b i) := by
  simpa only [hw1, one_mul, mul_assoc] using
    (hab.antivaryOn (↑(univ : Finset ι))).sum_mul_sum_le_sum_mul_sum (fun i _ ↦ hw i)

/-- Equality in normalized weighted Chebyshev for nonnegative weights holds exactly when one
vector is constant on the positive-weight support. -/
theorem Monovary.sum_mul_sum_eq_sum_mul_iff
    [IsStrictOrderedRing R] {w a b : ι → R} (hab : Monovary a b)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ i, w i * a i) * (∑ i, w i * b i) = (∑ i, w i * (a i * b i)) ↔
      (∀ i, 0 < w i → ∀ j, 0 < w j → a i = a j) ∨
      (∀ i, 0 < w i → ∀ j, 0 < w j → b i = b j) := by
  simpa only [hw1, one_mul, mul_assoc, mem_univ, forall_true_left] using
    (hab.monovaryOn (↑(univ : Finset ι))).sum_mul_sum_eq_sum_mul_sum_iff (fun i _ ↦ hw i)

/-- Equality in the reversed normalized weighted inequality for nonnegative weights holds
exactly when one vector is constant on the positive-weight support. -/
theorem Antivary.sum_mul_eq_sum_mul_sum_iff
    [IsStrictOrderedRing R] {w a b : ι → R} (hab : Antivary a b)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ i, w i * (a i * b i)) = (∑ i, w i * a i) * (∑ i, w i * b i) ↔
      (∀ i, 0 < w i → ∀ j, 0 < w j → a i = a j) ∨
      (∀ i, 0 < w i → ∀ j, 0 < w j → b i = b j) := by
  simpa only [hw1, one_mul, mul_assoc, mem_univ, forall_true_left] using
    (hab.antivaryOn (↑(univ : Finset ι))).sum_mul_sum_eq_sum_mul_sum_iff (fun i _ ↦ hw i)
