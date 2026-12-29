/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.E8
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.Unimodular
public import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.Matrix.LU
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.BilinearForm.BasisToDual
public import TauCeti.LowDimTopology.Plumbing.EdgeSign
import all TauCeti.LowDimTopology.Plumbing.IntersectionForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The marked E₈ plumbing form

The plumbing labels are the chain `0,…,6`, with `7` attached to `2`. The positive root
lattice uses the Bourbaki labels. The marking below identifies the negative of the plumbing
form with its integral form, retaining the labelled generators. Changing only the signs of
edges instead retains the negative diagonal and is an integral diagonal congruence; this is the
`E₈` case of the general plumbing statement
`PlumbingGraph.diagonal_mul_intersectionMatrix_mul_diagonal`.

Characteristic covectors are transported by evaluation, then represented using the native
integral perfect pairing. This comparison concerns the lattices, not a geometric identification
of the plumbing boundary.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter V, §1.4.3, pp. 50–51.
* A. Némethi, *Lattice Cohomology of Normal Surface Singularities*, arXiv:0709.0841v1,
  §§2.1.1–2.2.2, p. 3.
* L. Brillon, R. Ramazashvili, V. Schechtman and A. Varchenko,
  *Vanishing Cycles and Cartan Eigenvectors*, §4.8, Lemma 2 and Figure 2.
-/

public section

namespace TauCeti

open Matrix IntegralLattice

/-- The plumbing-to-Bourbaki relabelling: `0,2,3,4,5,6,7,1`. -/
def e8PlumbingRootPermutation : Fin 8 ≃ Fin 8 :=
  { toFun := ![0, 2, 3, 4, 5, 6, 7, 1]
    invFun := ![0, 7, 1, 2, 3, 4, 5, 6]
    left_inv := by decide
    right_inv := by decide }

/-- The marking sends core `i` to the Bourbaki label in the displayed table. -/
@[simp]
theorem e8PlumbingRootPermutation_apply (i : Fin 8) :
    e8PlumbingRootPermutation i = ![0, 2, 3, 4, 5, 6, 7, 1] i :=
  (rfl)

/-- The inverse marking reads the displayed table backwards. -/
@[simp]
theorem e8PlumbingRootPermutation_symm_apply (i : Fin 8) :
    e8PlumbingRootPermutation.symm i = ![0, 7, 1, 2, 3, 4, 5, 6] i :=
  (rfl)

/-- The positive Cartan matrix in the marked plumbing order. -/
theorem e8Plumbing_cartan_submatrix :
    (CartanMatrix.E 8).submatrix e8PlumbingRootPermutation e8PlumbingRootPermutation =
      -e8Plumbing.intersectionMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e8PlumbingRootPermutation, CartanMatrix.E,
      PlumbingGraph.intersectionMatrix_apply, e8Plumbing_weight, e8Plumbing_adj]

/-- The linear marking sends plumbing coordinates to the positive native root lattice. -/
noncomputable def e8PlumbingRootEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] typeE₈RootLattice :=
  (LinearEquiv.piCongrLeft ℤ (fun _ : Fin 8 ↦ ℤ) e8PlumbingRootPermutation).trans
    typeE₈CoordinateEquiv

/-- The marking sends the `i`-th core to the simple root with label `p(i)`. -/
@[simp]
theorem e8PlumbingRootEquiv_single (i : Fin 8) :
    e8PlumbingRootEquiv (Pi.single i 1) =
      typeE₈SimpleRootBasis (e8PlumbingRootPermutation i) := by
  rw [typeE₈SimpleRootBasis_apply, e8PlumbingRootEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrLeft_single]

/-- Equality of the forms, on all vectors, with the orientation-reversal sign. -/
@[simp]
theorem integralForm_e8PlumbingRootEquiv (x y : Fin 8 → ℤ) :
    typeE₈RootLattice.integralForm (e8PlumbingRootEquiv x) (e8PlumbingRootEquiv y) =
      -e8Plumbing.intersectionForm x y := by
  have h : typeE₈RootLattice.integralForm.compl₁₂
      e8PlumbingRootEquiv.toLinearMap e8PlumbingRootEquiv.toLinearMap =
        -e8Plumbing.intersectionForm := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ (Fin 8))
    intro i j
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply,
      Pi.basisFun_apply, e8PlumbingRootEquiv_single, integralForm_typeE₈SimpleRootBasis,
      PlumbingGraph.intersectionForm_single]
    exact congrFun (congrFun e8Plumbing_cartan_submatrix i) j
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The branch entry, the last chain entry, and a nonedge in the marked negative form. -/
theorem e8Plumbing_marked_entries :
    e8Plumbing.intersectionMatrix 2 7 = 1 ∧
      e8Plumbing.intersectionMatrix 5 6 = 1 ∧
        e8Plumbing.intersectionMatrix 0 2 = 0 := by
  norm_num [PlumbingGraph.intersectionMatrix_apply, e8Plumbing_weight, e8Plumbing_adj]

/-- The same marked entries in the positive form have the opposite signs. -/
theorem e8Plumbing_positive_marked_entries :
    (-e8Plumbing.intersectionMatrix) 2 7 = -1 ∧
      (-e8Plumbing.intersectionMatrix) 5 6 = -1 ∧
        (-e8Plumbing.intersectionMatrix) 0 2 = 0 := by
  simp only [Matrix.neg_apply, e8Plumbing_marked_entries.1,
    e8Plumbing_marked_entries.2.1, e8Plumbing_marked_entries.2.2, neg_zero, and_self]

/-- Simultaneous relabelling preserves the determinant of the positive form. -/
@[simp]
theorem e8Plumbing_neg_intersectionMatrix_det : (-e8Plumbing.intersectionMatrix).det = 1 := by
  rw [← e8Plumbing_cartan_submatrix,
    Matrix.det_submatrix_equiv_self, CartanMatrix.E₈_det]

/-- The negative form also has determinant one, since its rank is eight. -/
@[simp]
theorem e8Plumbing_intersectionMatrix_det : e8Plumbing.intersectionMatrix.det = 1 := by
  have h := e8Plumbing_neg_intersectionMatrix_det
  simpa [Matrix.det_neg] using h

/-- Unimodularity of the marked plumbing form, expressed by the native perfect-pairing API. -/
theorem e8Plumbing_isPerfPair_intersectionForm : e8Plumbing.intersectionForm.IsPerfPair := by
  rw [PlumbingGraph.intersectionForm, Matrix.isPerfPair_toBilin'_iff,
    Matrix.isUnit_iff_isUnit_det, e8Plumbing_intersectionMatrix_det]
  exact isUnit_one

private theorem e8Plumbing_adj_chain (i j : Fin 7) :
    e8Plumbing.toSimpleGraph.Adj (Fin.castLE (by decide : 7 ≤ 8) i)
      (Fin.castLE (by decide : 7 ≤ 8) j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  fin_cases i <;> fin_cases j <;> norm_num [e8Plumbing_adj]

/-- Before the off-chain leaf 7 is included, the positive block is the native chain Cartan
matrix. -/
theorem e8Plumbing_neg_leadingBlock_eq_A (k : ℕ) (hk : k ≤ 7) :
    -e8Plumbing.intersectionMatrix.leadingBlock k (hk.trans (by decide)) = CartanMatrix.A k := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.leadingBlock_apply, PlumbingGraph.intersectionMatrix_diag,
      e8Plumbing_weight, CartanMatrix.A]
  · have hc : Fin.castLE (hk.trans (by decide : 7 ≤ 8)) i ≠
        Fin.castLE (hk.trans (by decide : 7 ≤ 8)) j :=
      (Fin.castLE_injective _).ne hij
    have ha : e8Plumbing.toSimpleGraph.Adj
        (Fin.castLE (hk.trans (by decide : 7 ≤ 8)) i)
        (Fin.castLE (hk.trans (by decide : 7 ≤ 8)) j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
      simpa only [Fin.castLE_castLE, Fin.val_castLE] using
        e8Plumbing_adj_chain (Fin.castLE hk i) (Fin.castLE hk j)
    simp only [Matrix.neg_apply, Matrix.leadingBlock_apply,
      e8Plumbing.intersectionMatrix_apply_of_ne hc, ha, CartanMatrix.A,
      Matrix.of_apply, ite_eq_right hij]
    split_ifs <;> norm_num

/-- The positive leading determinants, including the empty block. -/
theorem e8Plumbing_neg_leadingBlock_det (k : ℕ) (hk : k ≤ 7) :
    (-e8Plumbing.intersectionMatrix.leadingBlock k (hk.trans (by decide))).det = (k : ℤ) + 1 := by
  rw [e8Plumbing_neg_leadingBlock_eq_A k hk, CartanMatrix.A_det]

/-- The positive leading chain determinants satisfy the second-order chain recurrence. -/
theorem e8Plumbing_neg_leadingBlock_det_recurrence (k : ℕ) (hk : k + 2 ≤ 7) :
    (-e8Plumbing.intersectionMatrix.leadingBlock (k + 2) ((hk.trans (by decide)))).det =
      2 * (-e8Plumbing.intersectionMatrix.leadingBlock (k + 1) (by omega)).det -
        (-e8Plumbing.intersectionMatrix.leadingBlock k (by omega)).det := by
  rw [e8Plumbing_neg_leadingBlock_det _ hk, e8Plumbing_neg_leadingBlock_det _ (by omega),
    e8Plumbing_neg_leadingBlock_det _ (by omega)]
  push_cast
  ring

/-- The signed leading determinants in negative plumbing convention. -/
theorem e8Plumbing_leadingBlock_det (k : ℕ) (hk : k ≤ 7) :
    (e8Plumbing.intersectionMatrix.leadingBlock k (hk.trans (by decide))).det =
      (-1 : ℤ) ^ k * ((k : ℤ) + 1) := by
  calc
    _ = (-(-e8Plumbing.intersectionMatrix.leadingBlock k (hk.trans (by decide)))).det := by
      rw [neg_neg]
    _ = _ := by
      rw [Matrix.det_neg, Fintype.card_fin, e8Plumbing_neg_leadingBlock_det k hk]

/-- The alternating integer units in the marked plumbing order. -/
def e8PlumbingColorSigns : Fin 8 → ℤˣ := ![1, -1, 1, -1, 1, -1, 1, -1]

/-- The marked sign of core `i` is read from the displayed table; it is `(-1) ^ i`. -/
@[simp]
theorem e8PlumbingColorSigns_apply (i : Fin 8) :
    e8PlumbingColorSigns i = ![1, -1, 1, -1, 1, -1, 1, -1] i :=
  (rfl)

/-- Changing all edge signs keeps diagonal `-2`; it does not negate the whole form. -/
def e8PlumbingNegativeEdgeMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.diagonal e8Plumbing.weight - e8Plumbing.toSimpleGraph.adjMatrix ℤ

/-- An entry of the all-negative-edge matrix is the diagonal framing minus the adjacency
indicator. -/
theorem e8PlumbingNegativeEdgeMatrix_apply (i j : Fin 8) :
    e8PlumbingNegativeEdgeMatrix i j =
      (if i = j then e8Plumbing.weight i else 0) -
        (if e8Plumbing.toSimpleGraph.Adj i j then 1 else 0) := by
  rw [e8PlumbingNegativeEdgeMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]

/-- The diagonal entries of the all-negative-edge matrix are the framing `-2`. -/
@[simp]
theorem e8PlumbingNegativeEdgeMatrix_diag (i : Fin 8) : e8PlumbingNegativeEdgeMatrix i i = -2 := by
  rw [e8PlumbingNegativeEdgeMatrix_apply, ite_eq_left rfl,
    ite_eq_right (e8Plumbing.toSimpleGraph.loopless.irrefl i), e8Plumbing_weight, sub_zero]

/-- Diagonal change of basis gives the all-negative-edge matrix. This is the `E₈` case of
`PlumbingGraph.diagonal_mul_intersectionMatrix_mul_diagonal`. -/
theorem e8PlumbingNegativeEdgeMatrix_eq_conjugate :
    e8PlumbingNegativeEdgeMatrix =
      Matrix.diagonal (fun i ↦ (e8PlumbingColorSigns i : ℤ)) * e8Plumbing.intersectionMatrix *
        Matrix.diagonal (fun i ↦ (e8PlumbingColorSigns i : ℤ)) := by
  rw [e8PlumbingNegativeEdgeMatrix]
  refine (e8Plumbing.diagonal_mul_intersectionMatrix_mul_diagonal fun i j hij ↦ ?_).symm
  fin_cases i <;> fin_cases j <;> norm_num [e8PlumbingColorSigns, e8Plumbing_adj] at *

/-- Marked entries distinguish changing the edges from reversing orientation. -/
theorem e8PlumbingNegativeEdgeMatrix_marked_entries :
    e8PlumbingNegativeEdgeMatrix 0 0 = -2 ∧
      e8PlumbingNegativeEdgeMatrix 2 7 = -1 ∧
        e8PlumbingNegativeEdgeMatrix 5 6 = -1 ∧
          e8PlumbingNegativeEdgeMatrix 0 2 = 0 := by
  norm_num [e8PlumbingNegativeEdgeMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, e8Plumbing_weight, e8Plumbing_adj]

/-- Transport a covector's evaluation along the inverse marking and represent it by the
positive lattice's integral perfect pairing. This is a linear equivalence on all covectors. -/
noncomputable def e8PlumbingCovectorRootEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] typeE₈RootLattice := by
  letI := isUnimodular_typeE₈RootLattice.isPerfPair_integralForm
  exact ((Pi.basisFun ℤ (Fin 8)).toDualEquiv.trans e8PlumbingRootEquiv.symm.dualMap).trans
    typeE₈RootLattice.integralForm.toPerfPair.symm

/-- Representation preserves the original covector evaluation on each marked vector. -/
@[simp]
theorem integralForm_e8PlumbingCovectorRootEquiv (k x : Fin 8 → ℤ) :
    typeE₈RootLattice.integralForm (e8PlumbingCovectorRootEquiv k)
      (e8PlumbingRootEquiv x) = ∑ i, k i * x i := by
  let := isUnimodular_typeE₈RootLattice.isPerfPair_integralForm
  simp only [e8PlumbingCovectorRootEquiv, LinearEquiv.trans_apply,
    LinearMap.apply_symm_toPerfPair_self, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply, _root_.Module.Basis.toDualEquiv_apply,
    _root_.Module.Basis.toDual_apply_eq_sum, Pi.basisFun_repr]

/-- The representing vector is unique for evaluation on all marked lattice vectors. -/
theorem e8PlumbingCovectorRootEquiv_unique (k : Fin 8 → ℤ) (w : typeE₈RootLattice)
    (hw : ∀ x, typeE₈RootLattice.integralForm w (e8PlumbingRootEquiv x) =
      ∑ i, k i * x i) : w = e8PlumbingCovectorRootEquiv k := by
  let := isUnimodular_typeE₈RootLattice.isPerfPair_integralForm
  apply typeE₈RootLattice.integralForm.toPerfPair.injective
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e8PlumbingRootEquiv.surjective y
  exact (hw x).trans (integralForm_e8PlumbingCovectorRootEquiv k x).symm

/-- A characteristic plumbing covector corresponds exactly to a native characteristic vector. -/
@[simp]
theorem e8PlumbingCovectorRootEquiv_isCharacteristicVector_iff (k : Fin 8 → ℤ) :
    typeE₈RootLattice.IsCharacteristicVector (e8PlumbingCovectorRootEquiv k) ↔
      e8Plumbing.IsCharacteristicVector k := by
  rw [IntegralLattice.isCharacteristicVector_iff,
    PlumbingGraph.isCharacteristicVector_iff_forall_modEq_intersectionForm,
    e8PlumbingRootEquiv.surjective.forall]
  simp only [integralForm_e8PlumbingCovectorRootEquiv, IntegralLattice.integralNorm_apply,
    integralForm_e8PlumbingRootEquiv, Int.ModEq, Int.neg_emod_two]

/-- The native characteristic subtypes are equivalent through covector evaluation. -/
noncomputable def e8PlumbingCharacteristicEquiv : e8Plumbing.characteristicVectors ≃
    {w : typeE₈RootLattice // typeE₈RootLattice.IsCharacteristicVector w} :=
  e8PlumbingCovectorRootEquiv.toEquiv.subtypeEquiv
    (fun k ↦ (e8PlumbingCovectorRootEquiv_isCharacteristicVector_iff k).symm)

/-- The forward characteristic comparison is covector representation. -/
@[simp]
theorem e8PlumbingCharacteristicEquiv_apply_coe (k : e8Plumbing.characteristicVectors) :
    ((e8PlumbingCharacteristicEquiv k : typeE₈RootLattice)) = e8PlumbingCovectorRootEquiv k :=
  (rfl)

/-- The inverse characteristic comparison is the inverse covector representation. -/
@[simp]
theorem e8PlumbingCharacteristicEquiv_symm_apply_coe
    (w : {w : typeE₈RootLattice // typeE₈RootLattice.IsCharacteristicVector w}) :
    ((e8PlumbingCharacteristicEquiv.symm w : Fin 8 → ℤ)) = e8PlumbingCovectorRootEquiv.symm w :=
  (rfl)

/-- The characteristic-subtype comparison retains the marked evaluation identity. -/
theorem integralForm_e8PlumbingCharacteristicEquiv
    (k : e8Plumbing.characteristicVectors) (x : Fin 8 → ℤ) :
    typeE₈RootLattice.integralForm (e8PlumbingCharacteristicEquiv k).val
      (e8PlumbingRootEquiv x) = ∑ i, k.val i * x i := by
  rw [e8PlumbingCharacteristicEquiv_apply_coe, integralForm_e8PlumbingCovectorRootEquiv]

/-- The zero plumbing covector is characteristic, since the root lattice is even. -/
theorem e8Plumbing_zero_isCharacteristicVector : e8Plumbing.IsCharacteristicVector 0 := by
  rw [← e8PlumbingCovectorRootEquiv_isCharacteristicVector_iff, map_zero]
  exact (typeE₈RootLattice.isEven_iff_isCharacteristicVector_zero).mp isEven_typeE₈RootLattice

/-- The comparison sends the zero characteristic covector to zero. -/
theorem e8PlumbingCharacteristicEquiv_zero :
    (e8PlumbingCharacteristicEquiv ⟨0, e8Plumbing_zero_isCharacteristicVector⟩).val = 0 := by
  rw [e8PlumbingCharacteristicEquiv_apply_coe, map_zero]

end TauCeti
