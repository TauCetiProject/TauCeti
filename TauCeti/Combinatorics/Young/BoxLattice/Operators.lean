/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BoxLattice.Basic
public import TauCeti.Order.Peck.Proctor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.ModularLattice

/-!
# Weighted operators on Young's lattice in a rectangle

In Proctor's construction the coefficient of an addition depends only on the cell added.
For any such weights, the commutator of weighted addition and unweighted removal is
diagonal. Its eigenvalue on a diagram is the weight of the removable corners minus that
of the addable corners. This reduces the Proctor relations to a scalar identity.

Rows are indexed from zero and columns from one, so that the last cell in a nonempty
row has column equal to its length.

## References

* R. A. Proctor, *Solution of two difficult combinatorial problems with linear algebra*,
  Amer. Math. Monthly 89 (1982), 721–734.
* B. Ek, *q-Binomials and related symmetric unimodal polynomials*, §3.
-/

open Finset Matrix

namespace TauCeti.YoungBox

variable {m n : ℕ} {K : Type*}

section Addition

variable [AddCommMonoid K] (w : Fin m → ℕ → K)

/-- Sum of the weights at the ends of the rows that grew from `x` to `y`.
On a cover there is exactly one such row. -/
public def edgeWeight (x y : YoungBox m n) : K :=
  ∑ r : Fin m, if x.val r < y.val r then w r (y.val r) else 0

public theorem edgeWeight_eq_sum (x y : YoungBox m n) :
    edgeWeight w x y = ∑ r : Fin m, if x.val r < y.val r then w r (y.val r) else 0 :=
  (rfl)

@[simp]
public theorem edgeWeight_addCell (x : YoungBox m n) (r : Fin m) (h : x.IsAddable r) :
    edgeWeight w x (x.addCell r h) = w r (x.val r + 1) := by
  rw [edgeWeight_eq_sum, sum_eq_single r]
  · simp [Fin.lt_def]
  · intro s _ hs
    simp [hs]
  · simp

@[simp]
public theorem edgeWeight_removeCell (x : YoungBox m n) (r : Fin m) (h : x.IsRemovable r) :
    edgeWeight w (x.removeCell r h) x = w r (x.val r) := by
  rw [edgeWeight_eq_sum, sum_eq_single r]
  · have := (isRemovable_iff.mp h).1
    rw [ite_eq_left (by rw [Fin.lt_def, removeCell_apply_self]; omega)]
  · intro s _ hs
    simp [hs]
  · simp

/-- Opposite edges of a diamond add the same cell. -/
public theorem edgeWeight_inf_left (x y : YoungBox m n) :
    edgeWeight w (x ⊓ y) y = edgeWeight w x (x ⊔ y) := by
  simp only [edgeWeight_eq_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  -- The subtype lattice inherits the pointwise minimum and maximum on rows.
  change (if min (x.val r) (y.val r) < y.val r then w r (y.val r) else 0) =
    if x.val r < max (x.val r) (y.val r) then w r (max (x.val r) (y.val r)) else 0
  rcases le_total (x.val r) (y.val r) with h | h <;> simp [h]

end Addition

section Operators

variable [Semiring K] (w : Fin m → ℕ → K)

open Classical in
/-- Add one cell, with coefficient given by its row and column. -/
public noncomputable def raising : Module.End K (YoungBox m n → K) :=
  (of fun x y ↦ if x ⋖ y then edgeWeight w x y else 0).vecMulLinear

open Classical in
/-- Remove one cell with unit coefficient. -/
public noncomputable def lowering (K : Type*) [Semiring K] :
    Module.End K (YoungBox m n → K) :=
  (of fun x y ↦ if y ⋖ x then (1 : K) else 0).vecMulLinear

open Classical in
/-- Each coordinate receives weighted contributions from the diagrams it covers. -/
public theorem raising_apply (v : YoungBox m n → K) (y : YoungBox m n) :
    raising w v y = ∑ x with x ⋖ y, v x * edgeWeight w x y := by
  simp [raising, vecMul, dotProduct, sum_filter, mul_ite]

open Classical in
/-- Each coordinate receives unit contributions from the diagrams covering it. -/
public theorem lowering_apply (v : YoungBox m n → K) (y : YoungBox m n) :
    lowering K v y = ∑ x with y ⋖ x, v x := by
  simp [lowering, vecMul, dotProduct, sum_filter, mul_ite]

open Classical in
@[simp]
public theorem raising_single_one_apply (x y : YoungBox m n) :
    raising w (Pi.single x 1) y = if x ⋖ y then edgeWeight w x y else 0 := by
  simp [raising]

open Classical in
@[simp]
public theorem lowering_single_one_apply (x y : YoungBox m n) :
    lowering K (Pi.single x 1) y = if y ⋖ x then 1 else 0 := by
  simp [lowering]

public theorem isOrderRaising_raising :
    (raising (n := n) w).IsOrderRaising := by
  simp +contextual [Module.End.isOrderRaising_iff]

public theorem isOrderLowering_lowering :
    (lowering (m := m) (n := n) K).IsOrderLowering := by
  simp +contextual [Module.End.isOrderLowering_iff]

/-- Away from the starting diagram, the two orders of addition and removal agree. -/
public theorem raising_mul_lowering_apply_of_ne (x y : YoungBox m n) (h : x ≠ y) :
    raising w (lowering K (Pi.single x 1)) y =
      lowering K (raising w (Pi.single x 1)) y := by
  classical
  rw [raising_apply, lowering_apply (raising w (Pi.single x 1))]
  simp only [lowering_single_one_apply, raising_single_one_apply, sum_filter]
  -- The only possible common predecessor and successor are the meet and join.
  rw [sum_eq_single (x ⊓ y), sum_eq_single (x ⊔ y)]
  · have h₁ : x ⊓ y ⋖ y ↔ x ⋖ x ⊔ y :=
      ⟨covBy_sup_of_inf_covBy_right, inf_covBy_of_covBy_sup_left⟩
    have h₂ : x ⊓ y ⋖ x ↔ y ⋖ x ⊔ y :=
      ⟨covBy_sup_of_inf_covBy_left, inf_covBy_of_covBy_sup_right⟩
    simp only [h₁, h₂, edgeWeight_inf_left]
    split_ifs <;> simp
  · intro z _ hz
    by_cases hx : x ⋖ z
    · have hy : ¬ y ⋖ z := fun hy ↦ hz (hx.wcovBy.sup_eq hy.wcovBy h).symm
      simp [hy]
    · simp [hx]
  · simp
  · intro z _ hz
    by_cases hx : z ⋖ x
    · have hy : ¬ z ⋖ y := fun hy ↦ hz (hx.wcovBy.inf_eq hy.wcovBy h).symm
      simp [hy]
    · simp [hx]
  · simp

/-- Removing and then adding back contributes the weight of each removable corner. -/
public theorem raising_mul_lowering_apply_self (x : YoungBox m n) :
    raising w (lowering K (Pi.single x 1)) x =
      ∑ r with x.IsRemovable r, w r (x.val r) := by
  classical
  rw [raising_apply]
  symm
  refine sum_bij (fun r hr ↦ x.removeCell r (mem_filter.mp hr).2)
    (fun r hr ↦ mem_filter.mpr ⟨mem_univ _, removeCell_covBy _⟩)
    (fun _ _ _ _ h ↦ removeCell_inj.mp h) ?_ ?_
  · intro y hy
    obtain ⟨r, hr, he⟩ := covBy_iff_exists_removeCell.mp (mem_filter.mp hy).2
    exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩, he⟩
  · intro r hr
    simp [removeCell_covBy (mem_filter.mp hr).2]

/-- Adding and then removing contributes the weight of each addable corner. -/
public theorem lowering_mul_raising_apply_self (x : YoungBox m n) :
    lowering K (raising w (Pi.single x 1)) x =
      ∑ r with x.IsAddable r, w r (x.val r + 1) := by
  classical
  rw [lowering_apply]
  symm
  refine sum_bij (fun r hr ↦ x.addCell r (mem_filter.mp hr).2)
    (fun r hr ↦ mem_filter.mpr ⟨mem_univ _, covBy_addCell _⟩)
    (fun _ _ _ _ h ↦ addCell_inj.mp h) ?_ ?_
  · intro y hy
    obtain ⟨r, hr, he⟩ := covBy_iff_exists_addCell.mp (mem_filter.mp hy).2
    exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩, he⟩
  · intro r hr
    simp [covBy_addCell (mem_filter.mp hr).2]

end Operators

section Commutator

variable [Ring K] (w : Fin m → ℕ → K)

/-- The weighted commutator is diagonal in the basis of diagrams. Its eigenvalue is
the weight of removable cells minus the weight of addable cells. -/
public theorem raising_mul_lowering_sub_lowering_mul_raising_single (x : YoungBox m n) :
    (raising (n := n) w * lowering (m := m) (n := n) K -
      lowering (m := m) (n := n) K * raising (n := n) w)
      (Pi.single x 1) =
    ((∑ r with x.IsRemovable r, w r (x.val r)) -
      ∑ r with x.IsAddable r, w r (x.val r + 1)) • Pi.single x 1 := by
  ext y
  rcases eq_or_ne x y with rfl | h
  · simp [mul_apply_eq_comp, raising_mul_lowering_apply_self,
      lowering_mul_raising_apply_self]
  · simp [mul_apply_eq_comp, raising_mul_lowering_apply_of_ne w x y h, h.symm]

end Commutator

variable [CommRing K] (w : Fin m → ℕ → K)

/-- The weighted operators form a Proctor structure exactly when the corner sums
have the prescribed difference on every diagram. -/
public theorem isProctorStructure_raising_lowering_iff (R : ℕ) :
    (raising (n := n) w).IsProctorStructure (lowering K) R ↔
      ∀ x : YoungBox m n, (∑ r with x.IsRemovable r, w r (x.val r)) -
        (∑ r with x.IsAddable r, w r (x.val r + 1)) = 2 * (grade ℕ x : K) - R := by
  constructor
  · intro h x
    have he := DFunLike.congr_fun h.mul_sub_mul (Pi.single x 1)
    rw [raising_mul_lowering_sub_lowering_mul_raising_single, gradeOp_single] at he
    simpa using congrFun he x
  · intro h
    refine ⟨isOrderRaising_raising w, isOrderLowering_lowering, ?_⟩
    apply (Pi.basisFun K (YoungBox m n)).ext
    intro x
    rw [Pi.basisFun_apply, raising_mul_lowering_sub_lowering_mul_raising_single,
      gradeOp_single, h]

end TauCeti.YoungBox
