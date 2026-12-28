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
import all TauCeti.LowDimTopology.Plumbing.IntersectionForm
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The marked E₈ plumbing form

The plumbing labels are the chain `0,…,6`, with `7` attached to `2`. The positive root
lattice uses the Bourbaki labels. The marking below identifies the negative of the plumbing
form with its integral form, retaining the labelled generators. Changing only the signs of
edges instead retains the negative diagonal and is an integral diagonal congruence.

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
  rw [typeE₈SimpleRootBasis_apply]
  change typeE₈CoordinateEquiv
    ((LinearEquiv.piCongrLeft ℤ (fun _ : Fin 8 ↦ ℤ)
      e8PlumbingRootPermutation) (Pi.single i 1)) = _
  rw [LinearEquiv.piCongrLeft_single]

/-- Equality of the forms, on all vectors, with the orientation-reversal sign. -/
theorem integralForm_e8PlumbingRootEquiv (x y : Fin 8 → ℤ) :
    typeE₈RootLattice.integralForm (e8PlumbingRootEquiv x) (e8PlumbingRootEquiv y) =
      -e8Plumbing.intersectionForm x y := by
  have h : typeE₈RootLattice.integralForm.compl₁₂
      e8PlumbingRootEquiv.toLinearMap e8PlumbingRootEquiv.toLinearMap =
        -e8Plumbing.intersectionForm := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ (Fin 8))
    intro i j
    simp only [LinearMap.compl₁₂_apply, Pi.basisFun_apply, LinearMap.neg_apply]
    change typeE₈RootLattice.integralForm
      (e8PlumbingRootEquiv (Pi.single i 1)) (e8PlumbingRootEquiv (Pi.single j 1)) =
        -e8Plumbing.intersectionForm (Pi.single i 1) (Pi.single j 1)
    rw [e8PlumbingRootEquiv_single, e8PlumbingRootEquiv_single,
      integralForm_typeE₈SimpleRootBasis, PlumbingGraph.intersectionForm_single]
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
theorem e8Plumbing_neg_intersectionMatrix_det : (-e8Plumbing.intersectionMatrix).det = 1 := by
  rw [← e8Plumbing_cartan_submatrix,
    Matrix.det_submatrix_equiv_self, CartanMatrix.E₈_det]

/-- The negative form also has determinant one, since its rank is eight. -/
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

/-- Before the branch vertex is included, the positive block is the native chain Cartan matrix. -/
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
      have hcast (a : Fin k) :
          Fin.castLE (by decide : 7 ≤ 8) (Fin.castLE hk a) =
            Fin.castLE (hk.trans (by decide : 7 ≤ 8)) a := by
        apply Fin.ext
        simp only [Fin.val_castLE]
      simpa only [hcast, Fin.val_castLE] using
        e8Plumbing_adj_chain (Fin.castLE hk i) (Fin.castLE hk j)
    simp only [Matrix.neg_apply, Matrix.leadingBlock_apply,
      e8Plumbing.intersectionMatrix_apply_of_ne hc, ha, CartanMatrix.A,
      Matrix.of_apply, ite_eq_right hij]
    split_ifs <;> norm_num

/-- The positive leading chain determinants satisfy the second-order chain recurrence. -/
theorem e8Plumbing_neg_leadingBlock_det_recurrence (k : ℕ) (hk : k + 2 ≤ 7) :
    (-e8Plumbing.intersectionMatrix.leadingBlock (k + 2) ((hk.trans (by decide)))).det =
      2 * (-e8Plumbing.intersectionMatrix.leadingBlock (k + 1) (by omega)).det -
        (-e8Plumbing.intersectionMatrix.leadingBlock k (by omega)).det := by
  rw [e8Plumbing_neg_leadingBlock_eq_A _ hk,
    e8Plumbing_neg_leadingBlock_eq_A _ (by omega),
    e8Plumbing_neg_leadingBlock_eq_A _ (by omega), CartanMatrix.A_det,
    CartanMatrix.A_det, CartanMatrix.A_det]
  push_cast
  ring

/-- The positive leading determinants, including the empty block. -/
theorem e8Plumbing_neg_leadingBlock_det (k : ℕ) (hk : k ≤ 7) :
    (-e8Plumbing.intersectionMatrix.leadingBlock k (hk.trans (by decide))).det = (k : ℤ) + 1 := by
  rw [e8Plumbing_neg_leadingBlock_eq_A k hk, CartanMatrix.A_det]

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
def e8PlumbingColourSigns : Fin 8 → ℤˣ := ![1, -1, 1, -1, 1, -1, 1, -1]

/-- Changing all edge signs keeps diagonal `-2`; it does not negate the whole form. -/
def e8PlumbingNegativeEdgeMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.diagonal e8Plumbing.weight - e8Plumbing.toSimpleGraph.adjMatrix ℤ

/-- Diagonal change of basis gives the all-negative-edge matrix. -/
theorem e8PlumbingNegativeEdgeMatrix_eq_conjugate :
    e8PlumbingNegativeEdgeMatrix =
      Matrix.diagonal (fun i ↦ (e8PlumbingColourSigns i : ℤ)) * e8Plumbing.intersectionMatrix *
        Matrix.diagonal (fun i ↦ (e8PlumbingColourSigns i : ℤ)) := by
  let D : Matrix (Fin 8) (Fin 8) ℤ := diagonal fun i ↦ (e8PlumbingColourSigns i : ℤ)
  have hD : D * D = 1 := diagonal_intCast_units_mul_self e8PlumbingColourSigns
  have hanti : D * e8Plumbing.toSimpleGraph.adjMatrix ℤ =
      -(e8Plumbing.toSimpleGraph.adjMatrix ℤ * D) := by
    apply e8Plumbing.toSimpleGraph.diagonal_mul_eq_neg_mul_diagonal_of_forall_not_adj
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        norm_num [e8PlumbingColourSigns, e8Plumbing_adj] at *
    · intro i j hij
      simp only [SimpleGraph.adjMatrix_apply, ite_eq_right hij]
    · intro i j
      exact Commute.all _ _
  have hdiag : D * diagonal e8Plumbing.weight * D = diagonal e8Plumbing.weight := by
    change diagonal (fun i ↦ (e8PlumbingColourSigns i : ℤ)) *
      diagonal e8Plumbing.weight * diagonal (fun i ↦ (e8PlumbingColourSigns i : ℤ)) = _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext i
    rw [mul_right_comm, Int.isUnit_mul_self (e8PlumbingColourSigns i).isUnit, one_mul]
  change diagonal e8Plumbing.weight - e8Plumbing.toSimpleGraph.adjMatrix ℤ =
    D * (diagonal e8Plumbing.weight + e8Plumbing.toSimpleGraph.adjMatrix ℤ) * D
  rw [mul_add, add_mul, hdiag, hanti, Matrix.neg_mul, mul_assoc, hD, mul_one]
  rfl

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
theorem integralForm_e8PlumbingCovectorRootEquiv (k x : Fin 8 → ℤ) :
    typeE₈RootLattice.integralForm (e8PlumbingCovectorRootEquiv k)
      (e8PlumbingRootEquiv x) = ∑ i, k i * x i := by
  let := isUnimodular_typeE₈RootLattice.isPerfPair_integralForm
  change typeE₈RootLattice.integralForm
    (typeE₈RootLattice.integralForm.toPerfPair.symm
      (e8PlumbingRootEquiv.symm.dualMap ((Pi.basisFun ℤ (Fin 8)).toDualEquiv k)))
    (e8PlumbingRootEquiv x) = _
  rw [LinearMap.apply_symm_toPerfPair_self, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply, _root_.Module.Basis.toDualEquiv_apply]
  simp only [_root_.Module.Basis.toDual_apply_eq_sum, Pi.basisFun_repr]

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
theorem e8PlumbingCovectorRootEquiv_isCharacteristicVector_iff (k : Fin 8 → ℤ) :
    typeE₈RootLattice.IsCharacteristicVector (e8PlumbingCovectorRootEquiv k) ↔
      e8Plumbing.IsCharacteristicVector k := by
  rw [IntegralLattice.isCharacteristicVector_iff,
    PlumbingGraph.isCharacteristicVector_iff_forall_modEq_intersectionForm]
  constructor
  · intro hk x
    have h := hk (e8PlumbingRootEquiv x)
    rw [integralForm_e8PlumbingCovectorRootEquiv, IntegralLattice.integralNorm_apply,
      integralForm_e8PlumbingRootEquiv] at h
    exact h.trans (Int.modEq_iff_dvd.mpr ⟨e8Plumbing.intersectionForm x x, by ring⟩)
  · intro hk y
    obtain ⟨x, rfl⟩ := e8PlumbingRootEquiv.surjective y
    rw [integralForm_e8PlumbingCovectorRootEquiv, IntegralLattice.integralNorm_apply,
      integralForm_e8PlumbingRootEquiv]
    exact (hk x).trans (Int.modEq_iff_dvd.mpr ⟨-e8Plumbing.intersectionForm x x, by ring⟩)

/-- The native characteristic subtypes are equivalent through covector evaluation. -/
noncomputable def e8PlumbingCharacteristicEquiv : e8Plumbing.characteristicVectors ≃
    {w : typeE₈RootLattice // typeE₈RootLattice.IsCharacteristicVector w} :=
  e8PlumbingCovectorRootEquiv.toEquiv.subtypeEquiv
    (fun k ↦ (e8PlumbingCovectorRootEquiv_isCharacteristicVector_iff k).symm)

/-- The characteristic-subtype comparison retains the marked evaluation identity. -/
theorem integralForm_e8PlumbingCharacteristicEquiv
    (k : e8Plumbing.characteristicVectors) (x : Fin 8 → ℤ) :
    typeE₈RootLattice.integralForm (e8PlumbingCharacteristicEquiv k).val
      (e8PlumbingRootEquiv x) = ∑ i, k.val i * x i :=
  integralForm_e8PlumbingCovectorRootEquiv k.val x

/-- Zero is characteristic on both sides, since the root lattice is even. -/
theorem e8Plumbing_zero_isCharacteristicVector : e8Plumbing.IsCharacteristicVector 0 := by
  rw [← e8PlumbingCovectorRootEquiv_isCharacteristicVector_iff,
    map_zero]
  exact (typeE₈RootLattice.isEven_iff_isCharacteristicVector_zero).mp isEven_typeE₈RootLattice

/-- The comparison sends the zero characteristic covector to zero. -/
@[simp]
theorem e8PlumbingCharacteristicEquiv_zero :
    (e8PlumbingCharacteristicEquiv ⟨0, e8Plumbing_zero_isCharacteristicVector⟩).val = 0 :=
  map_zero e8PlumbingCovectorRootEquiv

end TauCeti
