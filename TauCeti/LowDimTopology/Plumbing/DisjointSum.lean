/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LowDimTopology.Plumbing.SpinC
public import TauCeti.LowDimTopology.Plumbing.E8
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import Mathlib.Algebra.Order.Star.Rat

/-!
# Marked disjoint sums of plumbing graphs

The two original vertex labels are retained in the sum type. Restriction to its two
parts splits both the intersection pairing and the boundary-relation matrix map.
No nondegeneracy or nonempty vertex hypothesis is imposed.
-/

public section

namespace TauCeti.PlumbingGraph

variable {V W : Type*} (P : PlumbingGraph V) (Q : PlumbingGraph W)

/-- Disjoint union of the native graphs, retaining the two original framing functions. -/
@[expose]
def disjointSum : PlumbingGraph (V ⊕ W) where
  toSimpleGraph := P.toSimpleGraph.sum Q.toSimpleGraph
  decidableAdj := fun i j => by cases i <;> cases j <;> dsimp [SimpleGraph.sum] <;> infer_instance
  weight := Sum.elim P.weight Q.weight

/-- The native characteristic parity condition is independent on the two families. -/
theorem isCharacteristicVector_disjointSum (k : (V ⊕ W) → ℤ) :
    (P.disjointSum Q).IsCharacteristicVector k ↔
      P.IsCharacteristicVector (k ∘ Sum.inl) ∧ Q.IsCharacteristicVector (k ∘ Sum.inr) := by
  simp only [isCharacteristicVector_iff]
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun i => h (Sum.inr i)⟩
  · rintro ⟨hP, hQ⟩ (i | i)
    · exact hP i
    · exact hQ i

/-- Restriction and reassembly on the actual native characteristic subtypes. -/
@[expose]
def characteristicVectorsDisjointSumEquiv :
    (P.disjointSum Q).characteristicVectors ≃
      P.characteristicVectors × Q.characteristicVectors where
  toFun k :=
    (⟨k.val ∘ Sum.inl, (isCharacteristicVector_disjointSum P Q k.val).mp k.property |>.1⟩,
      ⟨k.val ∘ Sum.inr, (isCharacteristicVector_disjointSum P Q k.val).mp k.property |>.2⟩)
  invFun k := ⟨Sum.elim k.1.val k.2.val, by
    apply (isCharacteristicVector_iff _ _).mpr
    rintro (i | i)
    · exact (isCharacteristicVector_iff _ _).mp k.1.property i
    · exact (isCharacteristicVector_iff _ _).mp k.2.property i⟩
  left_inv k := by
    apply Subtype.ext
    funext i
    cases i <;> rfl
  right_inv k := by
    rcases k with ⟨kP, kQ⟩
    rfl

variable [DecidableEq V] [DecidableEq W]

/-- The first marked basis vector becomes the first product basis vector. -/
theorem disjointSumCoordinates_single_inl (i : V) :
    LinearEquiv.sumArrowLequivProdArrow V W ℤ ℤ (Pi.single (Sum.inl i) 1) =
      (Pi.single i 1, 0) := by
  ext j <;> simp [LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply]

/-- The second marked basis vector becomes the second product basis vector. -/
theorem disjointSumCoordinates_single_inr (i : W) :
    LinearEquiv.sumArrowLequivProdArrow V W ℤ ℤ (Pi.single (Sum.inr i) 1) =
      (0, Pi.single i 1) := by
  ext j <;> simp [LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply]

/-- The exact marked block matrix; in particular, the cross entries are zero. -/
theorem intersectionMatrix_disjointSum :
    (P.disjointSum Q).intersectionMatrix =
      Matrix.fromBlocks P.intersectionMatrix 0 0 Q.intersectionMatrix := by
  ext (i | i) (j | j) <;>
    simp [intersectionMatrix_apply, disjointSum, SimpleGraph.sum, Matrix.fromBlocks]

variable [Fintype V] [Fintype W]

/-- The pairing splits on the two marked restrictions, even for degenerate inputs. -/
theorem intersectionForm_disjointSum (x y : (V ⊕ W) → ℤ) :
    (P.disjointSum Q).intersectionForm x y =
      P.intersectionForm (x ∘ Sum.inl) (y ∘ Sum.inl) +
        Q.intersectionForm (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp only [intersectionForm_apply, intersectionMatrix_disjointSum, Fintype.sum_sum_type]
  simp [Matrix.fromBlocks]

/-- Inclusion of the first marked family is isometric for the integral pairing. -/
theorem intersectionForm_disjointSum_inl (x y : V → ℤ) :
    (P.disjointSum Q).intersectionForm (Sum.elim x 0) (Sum.elim y 0) =
      P.intersectionForm x y := by
  rw [intersectionForm_disjointSum]
  change P.intersectionForm x y + Q.intersectionForm 0 0 = _
  simp

/-- Inclusion of the second marked family is isometric for the integral pairing. -/
theorem intersectionForm_disjointSum_inr (x y : W → ℤ) :
    (P.disjointSum Q).intersectionForm (Sum.elim 0 x) (Sum.elim 0 y) =
      Q.intersectionForm x y := by
  rw [intersectionForm_disjointSum]
  change P.intersectionForm 0 0 + Q.intersectionForm x y = _
  simp

/-- Multiplication by the actual boundary-relation matrix respects the marked blocks. -/
theorem mulVec_disjointSum (x : (V ⊕ W) → ℤ) :
    (P.disjointSum Q).intersectionMatrix.mulVec x =
      Sum.elim (P.intersectionMatrix.mulVec (x ∘ Sum.inl))
        (Q.intersectionMatrix.mulVec (x ∘ Sum.inr)) := by
  ext (i | i) <;>
    simp [intersectionMatrix_disjointSum, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks, Function.comp_def]

/-- Membership in the actual matrix range splits into membership in the two ranges. -/
theorem mem_range_mulVecLin_disjointSum (x : (V ⊕ W) → ℤ) :
    x ∈ LinearMap.range (P.disjointSum Q).intersectionMatrix.mulVecLin ↔
      x ∘ Sum.inl ∈ LinearMap.range P.intersectionMatrix.mulVecLin ∧
        x ∘ Sum.inr ∈ LinearMap.range Q.intersectionMatrix.mulVecLin := by
  constructor
  · rintro ⟨v, rfl⟩
    constructor
    · refine ⟨v ∘ Sum.inl, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [mulVec_disjointSum]
      rfl
    · refine ⟨v ∘ Sum.inr, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [mulVec_disjointSum]
      rfl
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    refine ⟨Sum.elim v w, ?_⟩
    rw [Matrix.mulVecLin_apply, mulVec_disjointSum]
    ext (i | i)
    · exact congrFun hv i
    · exact congrFun hw i

/-- The two marked boundary classes of an integral covector. -/
@[expose]
def disjointSumBoundaryMap : ((V ⊕ W) → ℤ) →ₗ[ℤ]
    P.intersectionCokernel × Q.intersectionCokernel :=
  ((LinearMap.range P.intersectionMatrix.mulVecLin).mkQ.prodMap
    (LinearMap.range Q.intersectionMatrix.mulVecLin).mkQ).comp
      (LinearEquiv.sumArrowLequivProdArrow V W ℤ ℤ).toLinearMap

/-- The kernel consists exactly of the actual native boundary relations. -/
theorem ker_disjointSumBoundaryMap :
    LinearMap.ker (P.disjointSumBoundaryMap Q) =
      LinearMap.range (P.disjointSum Q).intersectionMatrix.mulVecLin := by
  ext x
  rw [LinearMap.mem_ker]
  change (Submodule.Quotient.mk (x ∘ Sum.inl), Submodule.Quotient.mk (x ∘ Sum.inr)) =
    (0 : P.intersectionCokernel × Q.intersectionCokernel) ↔ _
  rw [Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  exact (mem_range_mulVecLin_disjointSum P Q x).symm

/-- Every pair of boundary classes has a reassembled marked covector representative. -/
theorem disjointSumBoundaryMap_surjective : Function.Surjective (P.disjointSumBoundaryMap Q) := by
  rintro ⟨x, y⟩
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  exact ⟨Sum.elim x y, rfl⟩

/-- The actual integer boundary-relation cokernel splits on the two marked vertex families. -/
noncomputable def intersectionCokernelDisjointSumEquiv :
    (P.disjointSum Q).intersectionCokernel ≃ₗ[ℤ]
      P.intersectionCokernel × Q.intersectionCokernel :=
  (Submodule.quotEquivOfEq _ _ (ker_disjointSumBoundaryMap P Q).symm).trans
    ((P.disjointSumBoundaryMap Q).quotKerEquivOfSurjective
      (disjointSumBoundaryMap_surjective P Q))

/-- The cokernel equivalence sends each representative to its two marked restrictions. -/
@[simp]
theorem intersectionCokernelDisjointSumEquiv_mk (x : (V ⊕ W) → ℤ) :
    P.intersectionCokernelDisjointSumEquiv Q (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (x ∘ Sum.inl), Submodule.Quotient.mk (x ∘ Sum.inr)) := by
  simp only [intersectionCokernelDisjointSumEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The first summand's representative remains the first boundary class. -/
theorem intersectionCokernelDisjointSumEquiv_inl (x : V → ℤ) :
    P.intersectionCokernelDisjointSumEquiv Q (Submodule.Quotient.mk (Sum.elim x 0)) =
      (Submodule.Quotient.mk x, 0) := by
  rw [intersectionCokernelDisjointSumEquiv_mk]
  rfl

/-- The second summand's representative remains the second boundary class. -/
theorem intersectionCokernelDisjointSumEquiv_inr (x : W → ℤ) :
    P.intersectionCokernelDisjointSumEquiv Q (Submodule.Quotient.mk (Sum.elim 0 x)) =
      (0, Submodule.Quotient.mk x) := by
  rw [intersectionCokernelDisjointSumEquiv_mk]
  rfl

end TauCeti.PlumbingGraph

namespace TauCeti

open PlumbingGraph Matrix

/-- Two copies of the native negative plumbing, with independent original core labels. -/
@[expose]
def doubleE8Plumbing : PlumbingGraph (Fin 8 ⊕ Fin 8) :=
  e8Plumbing.disjointSum e8Plumbing

/-- The matrix after reversing the orientation of both marked negative blocks. -/
@[expose]
def positiveDoubleE8Matrix : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℤ :=
  -doubleE8Plumbing.intersectionMatrix

/-- The integral pairing after orientation reversal. -/
@[expose]
noncomputable def positiveDoubleE8Form : LinearMap.BilinForm ℤ ((Fin 8 ⊕ Fin 8) → ℤ) :=
  -doubleE8Plumbing.intersectionForm

/-- The two marked positive E₈ blocks, with all cross entries zero. -/
theorem positiveDoubleE8Matrix_eq_fromBlocks :
    positiveDoubleE8Matrix =
      Matrix.fromBlocks (-e8Plumbing.intersectionMatrix) 0 0 (-e8Plumbing.intersectionMatrix) := by
  rw [positiveDoubleE8Matrix, doubleE8Plumbing, intersectionMatrix_disjointSum]
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]

/-- The reversed pairing is the sum of the two reversed original pairings. -/
theorem positiveDoubleE8Form_apply (x y : (Fin 8 ⊕ Fin 8) → ℤ) :
    positiveDoubleE8Form x y =
      -e8Plumbing.intersectionForm (x ∘ Sum.inl) (y ∘ Sum.inl) -
        e8Plumbing.intersectionForm (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp only [positiveDoubleE8Form, LinearMap.neg_apply, doubleE8Plumbing,
    intersectionForm_disjointSum]
  ring

/-- The native double negative plumbing is negative definite. -/
theorem doubleE8Plumbing_isNegativeDefinite : doubleE8Plumbing.IsNegativeDefinite := by
  rw [isNegativeDefinite_iff_forall_intersectionForm_self_neg]
  intro x hx
  have hP := e8Plumbing_isNegativeDefinite.intersectionForm_self_nonpos (x ∘ Sum.inl)
  have hQ := e8Plumbing_isNegativeDefinite.intersectionForm_self_nonpos (x ∘ Sum.inr)
  have hne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    funext i
    cases i with
    | inl i => exact congrFun h.1 i
    | inr i => exact congrFun h.2 i
  change (e8Plumbing.disjointSum e8Plumbing).intersectionForm x x < 0
  rw [intersectionForm_disjointSum]
  rcases hne with h | h
  · have := e8Plumbing_isNegativeDefinite.intersectionForm_self_neg h
    linarith
  · have := e8Plumbing_isNegativeDefinite.intersectionForm_self_neg h
    linarith

/-- Positivity of the actual marked orientation-reversed matrix. -/
theorem positiveDoubleE8Matrix_posDef : positiveDoubleE8Matrix.PosDef :=
  doubleE8Plumbing.isNegativeDefinite_iff.mp doubleE8Plumbing_isNegativeDefinite

private def e8InverseCertificate : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 7, 10, 8, 6, 4, 2, 5;
     7, 14, 20, 16, 12, 8, 4, 10;
     10, 20, 30, 24, 18, 12, 6, 15;
     8, 16, 24, 20, 15, 10, 5, 12;
     6, 12, 18, 15, 12, 8, 4, 9;
     4, 8, 12, 10, 8, 6, 3, 6;
     2, 4, 6, 5, 4, 3, 2, 3;
     5, 10, 15, 12, 9, 6, 3, 8]

private theorem e8_mul_inverseCertificate :
    (-e8Plumbing.intersectionMatrix) * e8InverseCertificate = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_eight, e8InverseCertificate,
      intersectionMatrix_apply, e8Plumbing_weight, e8Plumbing_adj, Matrix.one_apply]

/-- The marked double positive matrix has determinant one. -/
theorem positiveDoubleE8Matrix_det : positiveDoubleE8Matrix.det = 1 := by
  have hu : IsUnit (-e8Plumbing.intersectionMatrix).det := by
    apply isUnit_iff_dvd_one.mpr
    refine ⟨e8InverseCertificate.det, ?_⟩
    rw [← Matrix.det_mul, e8_mul_inverseCertificate, Matrix.det_one]
  have hdouble : IsUnit positiveDoubleE8Matrix.det := by
    rw [positiveDoubleE8Matrix_eq_fromBlocks, Matrix.det_fromBlocks_zero₂₁]
    exact hu.mul hu
  have hp := positiveDoubleE8Matrix_posDef.det_pos
  rcases Int.isUnit_iff.mp hdouble with h | h
  · exact h
  · linarith

/-- The positive integral form is precisely the bilinear form of its marked matrix. -/
theorem positiveDoubleE8Form_eq_toBilin :
    positiveDoubleE8Form = Matrix.toBilin' positiveDoubleE8Matrix := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [positiveDoubleE8Form, LinearMap.neg_apply]
  rw [intersectionForm_apply, Matrix.toBilin'_apply]
  simp only [positiveDoubleE8Matrix, Matrix.neg_apply, mul_neg, neg_mul,
    Finset.sum_neg_distrib]

/-- Unimodularity as an actual integral perfect pairing, without a root-lattice dependency. -/
theorem positiveDoubleE8Form_isPerfPair : positiveDoubleE8Form.IsPerfPair := by
  rw [positiveDoubleE8Form_eq_toBilin, Matrix.isPerfPair_toBilin'_iff,
    Matrix.isUnit_iff_isUnit_det, positiveDoubleE8Matrix_det]
  exact isUnit_one

private theorem e8_intersectionForm_even (x : Fin 8 → ℤ) :
    2 ∣ e8Plumbing.intersectionForm x x := by
  refine ⟨-(∑ i, x i ^ 2) + (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 +
    x 3 * x 4 + x 4 * x 5 + x 5 * x 6 + x 2 * x 7), ?_⟩
  rw [e8Plumbing_intersectionForm_self]
  ring

/-- Every integral self-pairing of the doubled positive form is even. -/
theorem positiveDoubleE8Form_even (x : (Fin 8 ⊕ Fin 8) → ℤ) :
    2 ∣ positiveDoubleE8Form x x := by
  rw [positiveDoubleE8Form_apply]
  exact dvd_sub (dvd_neg.mpr (e8_intersectionForm_even _)) (e8_intersectionForm_even _)

/-- The two original marked families give sixteen integral generators. -/
theorem positiveDoubleE8Form_rank : Module.finrank ℤ ((Fin 8 ⊕ Fin 8) → ℤ) = 16 := by
  simp

/-- The rational quadratic form used to state the indices of inertia. -/
@[expose]
noncomputable def positiveDoubleE8QuadraticForm : QuadraticForm ℚ ((Fin 8 ⊕ Fin 8) → ℚ) :=
  (positiveDoubleE8Matrix.map (Int.cast : ℤ → ℚ)).toQuadraticForm'

/-- Positivity persists on the actual rational scalar extension of the marked matrix. -/
theorem positiveDoubleE8QuadraticForm_posDef : positiveDoubleE8QuadraticForm.PosDef := by
  apply Matrix.PosDef.toQuadraticForm'
  exact (Matrix.posDef_map_intCast_iff (K := ℚ)).mpr positiveDoubleE8Matrix_posDef

/-- The positive, negative and null indices of the marked form are sixteen, zero and zero. -/
theorem positiveDoubleE8Form_inertia :
    sigPos positiveDoubleE8QuadraticForm = 16 ∧ sigNeg positiveDoubleE8QuadraticForm = 0 ∧
      Module.finrank ℚ positiveDoubleE8QuadraticForm.radical = 0 := by
  have hd : Module.finrank ℚ ((Fin 8 ⊕ Fin 8) → ℚ) = 16 := by simp
  have hp : 16 ≤ sigPos positiveDoubleE8QuadraticForm := by
    have h : (positiveDoubleE8QuadraticForm.restrict (⊤ : Submodule ℚ _)).PosDef := by
      intro x hx
      exact positiveDoubleE8QuadraticForm_posDef x.val (by simpa using hx)
    simpa using (le_sigPos_of_posDef positiveDoubleE8QuadraticForm h)
  have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := positiveDoubleE8QuadraticForm)
  omega

/-- An even form cannot be integrally isometric to the odd rank-sixteen unit diagonal. -/
theorem positiveDoubleE8Form_not_unitDiagonal :
    ¬ ∃ e : ((Fin 8 ⊕ Fin 8) → ℤ) ≃ₗ[ℤ] (Fin 16 → ℤ),
      ∀ x y, positiveDoubleE8Form x y = dotProduct (e x) (e y) := by
  rintro ⟨e, he⟩
  have h := positiveDoubleE8Form_even (e.symm (Pi.single 0 1))
  rw [he, e.apply_symm_apply] at h
  norm_num [dotProduct, Pi.single_apply] at h

end TauCeti
