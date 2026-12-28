/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BoxLattice.CornerWeights
public import TauCeti.Order.Peck.Proctor
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Weighted operators on Young's lattice in a rectangle

We adapt Proctor's commutator calculation to weighted addition and unit removal.
The coefficient of an addition depends only on the cell added.
For any such weights, the commutator of weighted addition and unweighted removal is
diagonal. Its diagonal entry for a diagram is the weight of the removable corners minus that
of the addable corners. This reduces the Proctor relations to a scalar identity.

Rows are indexed from zero and columns from one, so that the last cell in a nonempty
row has column equal to its length.

With the weight `(n - k)(m + k)` at content `k`, the operators form a Proctor structure
of total rank `m * n` over any commutative ring
(`TauCeti.YoungBox.isProctorStructure_raising_cornerWeight_lowering`).
Over `ℚ`, Proctor's criterion implies that Young's lattice in the rectangle is Peck
(`TauCeti.YoungBox.isPeck`).

## References

* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*,
  SIAM J. Algebraic Discrete Methods 1 (1980), 168–184.
* R. A. Proctor, *Representations of sl(2, ℂ) on posets and the Sperner property*,
  SIAM J. Algebraic Discrete Methods 3 (1982), 275–280, Theorem 1.
* R. A. Proctor, *Solution of two difficult combinatorial problems with linear algebra*,
  Amer. Math. Monthly 89 (1982), 721–734.
* B. Ek, *q-Binomials and related symmetric unimodal polynomials*,
  arXiv:1711.11252v5 (manuscript dated 20 November 2018), §3.
-/

open Finset Matrix

namespace TauCeti.YoungBox

variable {m n : ℕ} {K : Type*}

section Addition

variable [AddCommMonoid K] (w : Fin m → ℕ → K)

/-- Sum of the weights at the ends of the rows that grew from `x` to `y`.
On a cover there is exactly one such row. -/
public def sumGrowingRowEndWeights (x y : YoungBox m n) : K :=
  ∑ r : Fin m, if x.val r < y.val r then w r (y.val r) else 0

public theorem sumGrowingRowEndWeights_eq_sum (x y : YoungBox m n) :
    sumGrowingRowEndWeights w x y = ∑ r : Fin m, if x.val r < y.val r then w r (y.val r) else 0 :=
  (rfl)

@[simp]
public theorem sumGrowingRowEndWeights_addCell (x : YoungBox m n) (r : Fin m) (h : x.IsAddable r) :
    sumGrowingRowEndWeights w x (x.addCell r h) = w r (x.val r + 1) := by
  rw [sumGrowingRowEndWeights_eq_sum, sum_eq_single r]
  · simp [Fin.lt_def]
  · intro s _ hs
    simp [hs]
  · simp

@[simp]
public theorem sumGrowingRowEndWeights_removeCell (x : YoungBox m n) (r : Fin m)
    (h : x.IsRemovable r) :
    sumGrowingRowEndWeights w (x.removeCell r h) x = w r (x.val r) := by
  have ha := isAddable_removeCell h
  have he := sumGrowingRowEndWeights_addCell w _ r ha
  rwa [← addCell_apply_self ha, addCell_removeCell h] at he

/-- For any diagrams `x` and `y`, the weight from `x ⊓ y` to `y` equals that from `x` to
`x ⊔ y`. In the cover case both steps add the same cell. -/
public theorem sumGrowingRowEndWeights_inf_left_eq_sup_right (x y : YoungBox m n) :
    sumGrowingRowEndWeights w (x ⊓ y) y = sumGrowingRowEndWeights w x (x ⊔ y) := by
  simp only [sumGrowingRowEndWeights_eq_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  simp only [inf_apply, sup_apply]
  rcases le_total (x.val r) (y.val r) with h | h <;> simp [h]

end Addition

section Operators

variable [Semiring K] (w : Fin m → ℕ → K)

open Classical in
/-- Add one cell, with coefficient given by its row and column. -/
public noncomputable def raising (n : ℕ) : Module.End K (YoungBox m n → K) :=
  (of fun x y ↦ if x ⋖ y then sumGrowingRowEndWeights w x y else 0).vecMulLinear

open Classical in
/-- Remove one cell with unit coefficient. -/
public noncomputable def lowering (K : Type*) [Semiring K] (m n : ℕ) :
    Module.End K (YoungBox m n → K) :=
  (of fun x y ↦ if y ⋖ x then (1 : K) else 0).vecMulLinear

open Classical in
/-- Each coordinate receives weighted contributions from the diagrams it covers. -/
public theorem raising_apply (v : YoungBox m n → K) (y : YoungBox m n) :
    raising w n v y = ∑ x with x ⋖ y, v x * sumGrowingRowEndWeights w x y := by
  rw [raising, Matrix.vecMulLinear_apply]
  simp [vecMul, dotProduct, sum_filter, mul_ite]

open Classical in
/-- Each coordinate receives unit contributions from the diagrams covering it. -/
public theorem lowering_apply (v : YoungBox m n → K) (y : YoungBox m n) :
    lowering K m n v y = ∑ x with y ⋖ x, v x := by
  rw [lowering, Matrix.vecMulLinear_apply]
  simp [vecMul, dotProduct, sum_filter, mul_ite]

open Classical in
@[simp]
public theorem raising_single_apply (x y : YoungBox m n) (c : K) :
    raising w n (Pi.single x c) y = if x ⋖ y then c * sumGrowingRowEndWeights w x y else 0 := by
  rw [raising, Matrix.vecMulLinear_apply]
  simp [single_vecMul, mul_ite]

open Classical in
@[simp]
public theorem lowering_single_apply (x y : YoungBox m n) (c : K) :
    lowering K m n (Pi.single x c) y = if y ⋖ x then c else 0 := by
  rw [lowering, Matrix.vecMulLinear_apply]
  simp [single_vecMul, mul_ite]

@[simp high]
public theorem raising_single_apply_addCell (x : YoungBox m n) (r : Fin m)
    (h : x.IsAddable r) (c : K) :
    raising w n (Pi.single x c) (x.addCell r h) = c * w r (x.val r + 1) := by
  simp [covBy_addCell h]

@[simp high]
public theorem lowering_single_apply_removeCell (x : YoungBox m n) (r : Fin m)
    (h : x.IsRemovable r) (c : K) :
    lowering K m n (Pi.single x c) (x.removeCell r h) = c := by
  simp [removeCell_covBy h]

public theorem isOrderRaising_raising :
    (raising w n).IsOrderRaising := by
  simp +contextual [Module.End.isOrderRaising_iff]

public theorem isOrderLowering_lowering :
    (lowering K m n).IsOrderLowering := by
  simp +contextual [Module.End.isOrderLowering_iff]

/-- Away from the starting diagram, the two orders of addition and removal agree. -/
private theorem raising_lowering_single_one_apply_of_ne (x y : YoungBox m n) (h : x ≠ y) :
    raising w n (lowering K m n (Pi.single x 1)) y =
      lowering K m n (raising w n (Pi.single x 1)) y := by
  classical
  rw [raising_apply, lowering_apply (raising w n (Pi.single x 1))]
  simp only [lowering_single_apply, raising_single_apply, one_mul, sum_filter]
  -- The only possible common predecessor and successor are the meet and join.
  rw [sum_eq_single (x ⊓ y), sum_eq_single (x ⊔ y)]
  · have h₁ : x ⊓ y ⋖ y ↔ x ⋖ x ⊔ y :=
      ⟨covBy_sup_of_inf_covBy_right, inf_covBy_of_covBy_sup_left⟩
    have h₂ : x ⊓ y ⋖ x ↔ y ⋖ x ⊔ y :=
      ⟨covBy_sup_of_inf_covBy_left, inf_covBy_of_covBy_sup_right⟩
    simp only [h₁, h₂, sumGrowingRowEndWeights_inf_left_eq_sup_right]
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

end Operators

section Corners

variable [AddCommMonoid K] (w : Fin m → ℕ → K)

open Classical in
/-- The total weight of incoming covers is the sum over removable rows. -/
public theorem sum_sumGrowingRowEndWeights_eq_sum_removable (x : YoungBox m n) :
    ∑ y with y ⋖ x, sumGrowingRowEndWeights w y x =
      ∑ r with x.IsRemovable r, w r (x.val r) := by
  rw [sum_filter_eq_sum_subtype_of_injective x.IsRemovable (· ⋖ x) x.removeCell
      (fun h ↦ removeCell_inj.mp h) (fun _ ↦ covBy_iff_exists_removeCell),
    sum_subtype _ (p := x.IsRemovable) (F := inferInstance) (by simp)]
  simp

open Classical in
/-- The total weight of outgoing covers is the sum over addable rows. -/
public theorem sum_sumGrowingRowEndWeights_eq_sum_addable (x : YoungBox m n) :
    ∑ y with x ⋖ y, sumGrowingRowEndWeights w x y =
      ∑ r with x.IsAddable r, w r (x.val r + 1) := by
  rw [sum_filter_eq_sum_subtype_of_injective x.IsAddable (x ⋖ ·) x.addCell
      (fun h ↦ addCell_inj.mp h) (fun _ ↦ covBy_iff_exists_addCell),
    sum_subtype _ (p := x.IsAddable) (F := inferInstance) (by simp)]
  simp

end Corners

section Operators

variable [Semiring K] (w : Fin m → ℕ → K)

/-- The image of a basis diagram is a sum over its addable rows. -/
public theorem raising_single_one (x : YoungBox m n) :
    raising w n (Pi.single x 1) =
      ∑ r : {r // x.IsAddable r},
        Pi.single (x.addCell r.val r.property) (w r.val (x.val r.val + 1)) := by
  classical
  calc
    _ = ∑ y with x ⋖ y, Pi.single y (sumGrowingRowEndWeights w x y) := by
      ext z
      simp [Pi.single_apply]
    _ = _ := by
      rw [sum_filter_eq_sum_subtype_of_injective x.IsAddable (x ⋖ ·) x.addCell
        (fun h ↦ addCell_inj.mp h) (fun _ ↦ covBy_iff_exists_addCell)]
      simp

/-- The image of a basis diagram is a sum over its removable rows. -/
public theorem lowering_single_one (x : YoungBox m n) :
    lowering K m n (Pi.single x 1) =
      ∑ r : {r // x.IsRemovable r}, Pi.single (x.removeCell r.val r.property) (1 : K) := by
  classical
  calc
    _ = ∑ y with y ⋖ x, Pi.single y (1 : K) := by
      ext z
      simp [Pi.single_apply]
    _ = _ := by
      rw [sum_filter_eq_sum_subtype_of_injective x.IsRemovable (· ⋖ x) x.removeCell
        (fun h ↦ removeCell_inj.mp h) (fun _ ↦ covBy_iff_exists_removeCell)]

end Operators

section Commutator

variable [Ring K] (w : Fin m → ℕ → K)

/-- The weighted commutator is diagonal in the basis of diagrams. Each diagonal entry is
the weight of removable cells minus the weight of addable cells. -/
@[simp high]
public theorem raising_mul_lowering_sub_lowering_mul_raising_single_one (x : YoungBox m n) :
    (raising w n * lowering K m n -
      lowering K m n * raising w n)
      (Pi.single x 1) =
    ((∑ r with x.IsRemovable r, w r (x.val r)) -
      ∑ r with x.IsAddable r, w r (x.val r + 1)) • Pi.single x 1 := by
  ext y
  rcases eq_or_ne x y with rfl | h
  · classical
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, Pi.sub_apply, raising_apply,
      lowering_apply (raising w n (Pi.single x 1))]
    rw [← sum_sumGrowingRowEndWeights_eq_sum_removable,
      ← sum_sumGrowingRowEndWeights_eq_sum_addable]
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    congr 1 <;> refine sum_congr rfl fun y hy ↦ ?_ <;> simp [(mem_filter.mp hy).2]
  · simp [mul_apply_eq_comp, raising_lowering_single_one_apply_of_ne w x y h, h.symm]

/-- The commutator acts by right multiplication by the corner-weight difference. -/
public theorem raising_mul_lowering_sub_lowering_mul_raising (n : ℕ) :
    raising w n * lowering K m n - lowering K m n * raising w n =
      LinearMap.mulRight K (fun x : YoungBox m n ↦
        (∑ r with x.IsRemovable r, w r (x.val r)) -
          ∑ r with x.IsAddable r, w r (x.val r + 1)) := by
  apply (Pi.basisFun K (YoungBox m n)).ext
  intro x
  rw [Pi.basisFun_apply, raising_mul_lowering_sub_lowering_mul_raising_single_one]
  ext y
  by_cases h : y = x <;> simp [h]

/-- At each diagram the commutator scales the input coordinate by the corner difference. -/
public theorem raising_mul_lowering_sub_lowering_mul_raising_apply (v : YoungBox m n → K)
    (x : YoungBox m n) :
    (raising w n * lowering K m n - lowering K m n * raising w n) v x =
      v x * ((∑ r with x.IsRemovable r, w r (x.val r)) -
        ∑ r with x.IsAddable r, w r (x.val r + 1)) := by
  rw [raising_mul_lowering_sub_lowering_mul_raising, LinearMap.mulRight_apply, Pi.mul_apply]

end Commutator

variable [CommRing K] (w : Fin m → ℕ → K)

/-- The weighted operators form a Proctor structure exactly when the corner sums
have the prescribed difference on every diagram. -/
public theorem isProctorStructure_raising_lowering_iff (R : ℕ) :
    (raising w n).IsProctorStructure (lowering K m n) R ↔
      ∀ x : YoungBox m n, (∑ r with x.IsRemovable r, w r (x.val r)) -
        (∑ r with x.IsAddable r, w r (x.val r + 1)) = 2 * (grade ℕ x : K) - R := by
  constructor
  · intro h x
    have he := DFunLike.congr_fun h.mul_sub_mul (Pi.single x 1)
    rw [raising_mul_lowering_sub_lowering_mul_raising_single_one, gradeOp_single] at he
    simpa using congrFun he x
  · intro h
    refine ⟨isOrderRaising_raising w, isOrderLowering_lowering, ?_⟩
    apply (Pi.basisFun K (YoungBox m n)).ext
    intro x
    rw [Pi.basisFun_apply, raising_mul_lowering_sub_lowering_mul_raising_single_one,
      gradeOp_single, h]

/-- Adding a cell of content `k` with weight `(n - k)(m + k)` and removing a cell with
unit weight form a Proctor structure of total rank `m * n`. Row `r` has index `r.val`
starting at zero, so the content of its cell in column `c` is `c - r.val - 1`. -/
public theorem isProctorStructure_raising_cornerWeight_lowering (m n : ℕ) :
    (raising (fun (r : Fin m) c ↦ cornerWeight m n ((c : K) - r.val - 1)) n).IsProctorStructure
      (lowering K m n) (m * n) := by
  rw [isProctorStructure_raising_lowering_iff]
  intro x
  -- The corner identity counts additions minus removals, opposite to the commutator.
  rw [sub_eq_sub_iff_comm]
  simpa [sum_filter, add_sub_right_comm _ (1 : K)] using x.sum_addable_sub_sum_removable K

/-- Young's lattice in an `m × n` rectangle is Peck of total rank `m * n`. -/
public theorem isPeck (m n : ℕ) : IsPeck (YoungBox m n) (m * n) :=
  (isProctorStructure_raising_cornerWeight_lowering (K := ℚ) m n).isPeck

end TauCeti.YoungBox
