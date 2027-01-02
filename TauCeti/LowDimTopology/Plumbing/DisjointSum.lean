/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.LowDimTopology.Plumbing.SpinC
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Pi.Sum
import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# Marked disjoint sums of plumbing graphs

The sum type retains both original vertex label sets. Restriction to its two parts splits the
integral intersection pairing, the characteristic covectors, and the cokernel of the
boundary-relation matrix. The splitting applies to empty and degenerate summands. The
orientation-reversed double E₈ example is in `TauCeti.LowDimTopology.Plumbing.DoubleE8`.

## References

* Bastl et al., *Algorithms in 4-manifold topology*,
  [arXiv:2411.08775v2](https://arxiv.org/abs/2411.08775v2), p. 6, Definitions 3.1 and 3.3
  and Remark 3.4(2), for the framed-link intersection matrix and the unimodular boundary case.
* A. Némethi, [arXiv:0709.0841v1](https://arxiv.org/abs/0709.0841v1), p. 3,
  §§2.1.1–2.2.2, for the intersection lattice and characteristic covectors.
-/

public section

namespace TauCeti.PlumbingGraph

variable {V W : Type*} (P : PlumbingGraph V) (Q : PlumbingGraph W)

/-- Disjoint union of the native graphs, retaining the two original framing functions. -/
def disjointSum : PlumbingGraph (V ⊕ W) where
  toSimpleGraph := P.toSimpleGraph.sum Q.toSimpleGraph
  decidableAdj := fun i j => by cases i <;> cases j <;> dsimp [SimpleGraph.sum] <;> infer_instance
  weight := Sum.elim P.weight Q.weight

/-- The underlying graph is the disjoint sum of the underlying simple graphs. -/
@[simp]
theorem disjointSum_toSimpleGraph :
    (P.disjointSum Q).toSimpleGraph = P.toSimpleGraph.sum Q.toSimpleGraph := by
  unfold disjointSum
  rfl

/-- The framing at a left vertex is its original framing. -/
@[simp]
theorem disjointSum_weight_inl (i : V) : (P.disjointSum Q).weight (.inl i) = P.weight i := by
  unfold disjointSum
  rfl

/-- The framing at a right vertex is its original framing. -/
@[simp]
theorem disjointSum_weight_inr (i : W) : (P.disjointSum Q).weight (.inr i) = Q.weight i := by
  unfold disjointSum
  rfl

/-- The native characteristic parity condition is independent on the two families. -/
@[simp]
theorem isCharacteristicVector_disjointSum (k : (V ⊕ W) → ℤ) :
    (P.disjointSum Q).IsCharacteristicVector k ↔
      P.IsCharacteristicVector (k ∘ Sum.inl) ∧ Q.IsCharacteristicVector (k ∘ Sum.inr) := by
  simp [isCharacteristicVector_iff, Sum.forall, Function.comp_def]

/-- Restriction and reassembly on the actual native characteristic subtypes. -/
def characteristicVectorsDisjointSumEquiv :
    (P.disjointSum Q).characteristicVectors ≃
      P.characteristicVectors × Q.characteristicVectors := by
  refine ((Equiv.sumArrowEquivProdArrow V W ℤ).subtypeEquiv
    (q := fun p => P.IsCharacteristicVector p.1 ∧ Q.IsCharacteristicVector p.2)
    ?_).trans Equiv.subtypeProdEquivProd
  exact isCharacteristicVector_disjointSum P Q

/-- The first component is restriction to the left vertex labels. -/
@[simp]
theorem characteristicVectorsDisjointSumEquiv_fst_val
    (k : (P.disjointSum Q).characteristicVectors) :
    ((P.characteristicVectorsDisjointSumEquiv Q k).1).val = k.val ∘ Sum.inl := by
  unfold characteristicVectorsDisjointSumEquiv
  rfl

/-- The second component is restriction to the right vertex labels. -/
@[simp]
theorem characteristicVectorsDisjointSumEquiv_snd_val
    (k : (P.disjointSum Q).characteristicVectors) :
    ((P.characteristicVectorsDisjointSumEquiv Q k).2).val = k.val ∘ Sum.inr := by
  unfold characteristicVectorsDisjointSumEquiv
  rfl

/-- The inverse puts the two characteristic covectors back on the original labels. -/
@[simp]
theorem characteristicVectorsDisjointSumEquiv_symm_val
    (k : P.characteristicVectors × Q.characteristicVectors) :
    ((P.characteristicVectorsDisjointSumEquiv Q).symm k).val = Sum.elim k.1.val k.2.val := by
  unfold characteristicVectorsDisjointSumEquiv
  rfl

variable [DecidableEq V] [DecidableEq W]

/-- The marked intersection matrix is block diagonal in the original vertex labels. -/
theorem intersectionMatrix_disjointSum :
    (P.disjointSum Q).intersectionMatrix =
      Matrix.fromBlocks P.intersectionMatrix 0 0 Q.intersectionMatrix := by
  ext (i | i) (j | j) <;>
    simp [intersectionMatrix_apply, disjointSum, SimpleGraph.sum, Matrix.fromBlocks]

/-- A left-left entry of the marked intersection matrix is an entry of the left matrix. -/
@[simp]
theorem intersectionMatrix_disjointSum_inl_inl (i j : V) :
    (P.disjointSum Q).intersectionMatrix (.inl i) (.inl j) = P.intersectionMatrix i j := by
  rw [intersectionMatrix_disjointSum, Matrix.fromBlocks_apply₁₁]

/-- A right-right entry of the marked intersection matrix is an entry of the right matrix. -/
@[simp]
theorem intersectionMatrix_disjointSum_inr_inr (i j : W) :
    (P.disjointSum Q).intersectionMatrix (.inr i) (.inr j) = Q.intersectionMatrix i j := by
  rw [intersectionMatrix_disjointSum, Matrix.fromBlocks_apply₂₂]

/-- The marked intersection matrix has no entries between a left and a right vertex. -/
@[simp]
theorem intersectionMatrix_disjointSum_inl_inr (i : V) (j : W) :
    (P.disjointSum Q).intersectionMatrix (.inl i) (.inr j) = 0 := by
  rw [intersectionMatrix_disjointSum, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- The marked intersection matrix has no entries between a right and a left vertex. -/
@[simp]
theorem intersectionMatrix_disjointSum_inr_inl (i : W) (j : V) :
    (P.disjointSum Q).intersectionMatrix (.inr i) (.inl j) = 0 := by
  rw [intersectionMatrix_disjointSum, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- **A disjoint sum is negative definite exactly when both summands are.** The marked
intersection matrix is block diagonal, so its negative is positive definite exactly when both
diagonal blocks are. Exposed to `grind` as a rewrite, like the other `IsNegativeDefinite`
characterizations. -/
@[grind =]
theorem isNegativeDefinite_disjointSum_iff :
    (P.disjointSum Q).IsNegativeDefinite ↔ P.IsNegativeDefinite ∧ Q.IsNegativeDefinite := by
  rw [isNegativeDefinite_iff, intersectionMatrix_disjointSum, Matrix.fromBlocks_neg,
    neg_zero, neg_zero, Matrix.posDef_fromBlocks_zero₁₂_zero₂₁_iff, P.isNegativeDefinite_iff,
    Q.isNegativeDefinite_iff]

variable [Fintype V] [Fintype W]

/-- The pairing splits on the two marked restrictions, even for degenerate inputs. In particular
the inclusion of either marked family is isometric. -/
@[simp]
theorem intersectionForm_disjointSum (x y : (V ⊕ W) → ℤ) :
    (P.disjointSum Q).intersectionForm x y =
      P.intersectionForm (x ∘ Sum.inl) (y ∘ Sum.inl) +
        Q.intersectionForm (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y]
  simp only [intersectionForm_eq_toBilin', Matrix.toBilin'_apply', intersectionMatrix_disjointSum,
    Matrix.sumElim_dotProduct_fromBlocks_zero₁₂_zero₂₁_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]

/-- Multiplication by the actual boundary-relation matrix respects the marked blocks. -/
@[simp]
theorem mulVec_disjointSum (x : (V ⊕ W) → ℤ) :
    (P.disjointSum Q).intersectionMatrix.mulVec x =
      Sum.elim (P.intersectionMatrix.mulVec (x ∘ Sum.inl))
        (Q.intersectionMatrix.mulVec (x ∘ Sum.inr)) := by
  rw [intersectionMatrix_disjointSum, Matrix.fromBlocks_mulVec]
  simp

/-- Membership in the actual matrix range splits into membership in the two ranges. -/
theorem mem_range_mulVecLin_disjointSum (x : (V ⊕ W) → ℤ) :
    x ∈ LinearMap.range (P.disjointSum Q).intersectionMatrix.mulVecLin ↔
      x ∘ Sum.inl ∈ LinearMap.range P.intersectionMatrix.mulVecLin ∧
        x ∘ Sum.inr ∈ LinearMap.range Q.intersectionMatrix.mulVecLin := by
  rw [intersectionMatrix_disjointSum]
  simpa only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.mulVecBilin_apply] using
    (Matrix.mem_range_mulVecBilin_fromBlocks_iff (e := P.intersectionMatrix)
      (f := Q.intersectionMatrix) (v := x))

/-- The marked coordinates conjugate the boundary-relation map to the product map. -/
private theorem disjointSum_mulVecLin_comp :
    (LinearEquiv.sumArrowLequivProdArrow V W ℤ ℤ).toLinearMap ∘ₗ
        (P.disjointSum Q).intersectionMatrix.mulVecLin =
      (P.intersectionMatrix.mulVecLin.prodMap Q.intersectionMatrix.mulVecLin) ∘ₗ
        (LinearEquiv.sumArrowLequivProdArrow V W ℤ ℤ).toLinearMap := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply,
    mulVec_disjointSum, LinearEquiv.sumArrowLequivProdArrow_apply_sumElim]
  rw [LinearEquiv.sumArrowLequivProdArrow_apply]
  simp only [LinearMap.prodMap_apply, Matrix.mulVecLin_apply]

/-- The actual integer boundary-relation cokernel splits on the two marked vertex families. -/
noncomputable def intersectionCokernelDisjointSumEquiv :
    (P.disjointSum Q).intersectionCokernel ≃ₗ[ℤ]
      P.intersectionCokernel × Q.intersectionCokernel :=
  (LinearMap.cokerEquivOfComp (LinearEquiv.sumArrowLequivProdArrow V W ℤ ℤ)
    (LinearEquiv.sumArrowLequivProdArrow V W ℤ ℤ) (disjointSum_mulVecLin_comp P Q)).trans
    (LinearMap.cokerProdMapEquiv P.intersectionMatrix.mulVecLin Q.intersectionMatrix.mulVecLin)

/-- The cokernel equivalence sends each representative to its two marked restrictions. -/
@[simp]
theorem intersectionCokernelDisjointSumEquiv_mk (x : (V ⊕ W) → ℤ) :
    P.intersectionCokernelDisjointSumEquiv Q (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (x ∘ Sum.inl), Submodule.Quotient.mk (x ∘ Sum.inr)) := by
  simp [intersectionCokernelDisjointSumEquiv, LinearEquiv.sumArrowLequivProdArrow_apply]

/-- The inverse cokernel equivalence reassembles two boundary classes on the marked labels. -/
@[simp]
theorem intersectionCokernelDisjointSumEquiv_symm_mk (x : V → ℤ) (y : W → ℤ) :
    (P.intersectionCokernelDisjointSumEquiv Q).symm
        (Submodule.Quotient.mk x, Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (Sum.elim x y) := by
  rw [LinearEquiv.symm_apply_eq, intersectionCokernelDisjointSumEquiv_mk, Sum.elim_comp_inl,
    Sum.elim_comp_inr]

end TauCeti.PlumbingGraph
