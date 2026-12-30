/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Opposite
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Weight.Blocks
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Weight blocks of positive and negative Chevalley points

Every positive point of a Chevalley datum is upper unitriangular in the blocks of its
actual weight spaces. In particular, its restriction to each weight block is the identity,
including weight spaces of multiplicity greater than one. This is useful for separating
the positive subgroup from the torus centralizer, without assuming root coordinates or
Bruhat decomposition. Dually, every negative point is lower unitriangular for the same
numbering of the weight blocks, which places the big-cell factors `U⁻`, `T` and `U` in the
block `LDU` shape. For an invertible diagonal matrix `d`, not necessarily in the torus of the
datum, a product in `U⁻ d U` therefore determines its factors and has unit leading weight-block
minors.

The root-matrix calculations are `blockUnitriangular_kostantRootSubgroupMatrix` and
`blockUnitriangular_toDual_kostantRootSubgroupMatrix`; closure under group operations extends
them to all positive and all negative points. The results hold over every commutative value
ring.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 17.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (A : Type v) [CommRing A]

attribute [local instance high] Algebra.toModule

/-- Positive Chevalley points are upper unitriangular in their weight-space blocks.
The blocks are indexed by distinct weights, not by individual basis vectors. -/
theorem blockUnitriangular_of_mem_positivePoints {g : D.points A}
    (hg : g ∈ D.positivePoints A) :
    Matrix.BlockUnitriangular
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)
      (orderedWeightBlock (t.weightDegree ht) D.weight) := by
  rw [D.positivePoints_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨γ, hγ, u, rfl⟩ := hg
    rw [D.coe_rootSubgroupPoints,
      ← kostantRootSubgroupParam_chevalleySystem D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator,
      basisMatrix_kostantRootSubgroupParam]
    exact blockUnitriangular_kostantRootSubgroupMatrix (t.chevalleySystem ht)
      (t.lieBasis ht).h D.representation D.lattice
      (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
      D.basis D.weight (t.weightDegree ht) γ _ D.isCartanWeightVector_basis
      (t.lie_lieBasis_h_chevalleySystem ht γ) (t.weightDegree_root_pos ht hγ) _
  -- The characterization also reconciles the order instances on the finite block index.
  | one => simpa only [Subgroup.coe_one, Units.val_one, Matrix.blockUnitriangular_iff] using
      (Matrix.blockUnitriangular_one
        (R := A) (b := orderedWeightBlock (t.weightDegree ht) D.weight))
  | mul g h _ _ hg hh =>
    simpa only [Subgroup.coe_mul, Units.val_mul, Matrix.blockUnitriangular_iff] using hg.mul hh
  | inv g _ hg =>
    simpa only [Subgroup.coe_inv, Matrix.coe_units_inv, Matrix.blockUnitriangular_iff] using hg.inv

/-- On each entire weight space, a positive point has the identity matrix block. -/
theorem coe_apply_eq_one_apply_of_mem_positivePoints_of_weight_eq {g : D.points A}
    (hg : g ∈ D.positivePoints A) {i j : Fin D.dim} (hij : D.weight i = D.weight j) :
    ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) i j =
      (1 : Matrix (Fin D.dim) (Fin D.dim) A) i j :=
  (D.blockUnitriangular_of_mem_positivePoints A hg).apply_of_eq
    ((orderedWeightBlock_eq_iff _ _).mpr hij)

/-- Negative Chevalley points are lower unitriangular in their weight-space blocks, for the same
numbering of the blocks as the positive points. -/
theorem blockUnitriangular_toDual_of_mem_negativePoints {g : D.points A}
    (hg : g ∈ D.negativePoints A) :
    Matrix.BlockUnitriangular
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)
      (OrderDual.toDual ∘ orderedWeightBlock (t.weightDegree ht) D.weight) := by
  rw [D.negativePoints_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨γ, hγ, u, rfl⟩ := hg
    rw [D.coe_rootSubgroupPoints,
      ← kostantRootSubgroupParam_chevalleySystem D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator,
      basisMatrix_kostantRootSubgroupParam]
    exact blockUnitriangular_toDual_kostantRootSubgroupMatrix (t.chevalleySystem ht)
      (t.lieBasis ht).h D.representation D.lattice
      (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
      D.basis D.weight (t.weightDegree ht) γ _ D.isCartanWeightVector_basis
      (t.lie_lieBasis_h_chevalleySystem ht γ) (t.weightDegree_root_neg ht hγ) _
  -- As for positive points, the characterization reconciles the order instances on the blocks.
  | one => simpa only [Subgroup.coe_one, Units.val_one, Matrix.blockUnitriangular_iff] using
      (Matrix.blockUnitriangular_one
        (R := A) (b := OrderDual.toDual ∘ orderedWeightBlock (t.weightDegree ht) D.weight))
  | mul g h _ _ hg hh =>
    simpa only [Subgroup.coe_mul, Units.val_mul, Matrix.blockUnitriangular_iff] using hg.mul hh
  | inv g _ hg =>
    simpa only [Subgroup.coe_inv, Matrix.coe_units_inv, Matrix.blockUnitriangular_iff] using hg.inv

variable {A}

/-- **Uniqueness of the block `LDU` factorization of a big-cell matrix.** If `v * diag(d) * u`, with
`v` negative and `u` positive, equals a block `LDU` product for the weight blocks, then the factors
agree. The diagonal matrix need not come from the torus of the datum. -/
theorem eq_of_negativePoints_mul_diagonal_mul_positivePoints_eq {v u : D.points A}
    (hv : v ∈ D.negativePoints A) (hu : u ∈ D.positivePoints A) (d : Fin D.dim → Aˣ)
    {L M U : Matrix (Fin D.dim) (Fin D.dim) A}
    (hL : L.BlockUnitriangular (OrderDual.toDual ∘ orderedWeightBlock (t.weightDegree ht) D.weight))
    (hM : M.BlockTriangular (orderedWeightBlock (t.weightDegree ht) D.weight))
    (hM' : M.BlockTriangular (OrderDual.toDual ∘ orderedWeightBlock (t.weightDegree ht) D.weight))
    (hU : U.BlockUnitriangular (orderedWeightBlock (t.weightDegree ht) D.weight))
    (h : ((v.val * Matrix.GeneralLinearGroup.diagonal d * u.val :
      Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) = L * M * U) :
    (v.val : Matrix (Fin D.dim) (Fin D.dim) A) = L ∧
      (Matrix.GeneralLinearGroup.diagonal d : Matrix (Fin D.dim) (Fin D.dim) A) = M ∧
      (u.val : Matrix (Fin D.dim) (Fin D.dim) A) = U := by
  have hd := Matrix.GeneralLinearGroup.coe_diagonal_apply d
  exact Matrix.eq_of_blockLDU_eq (D.blockUnitriangular_toDual_of_mem_negativePoints A hv)
    (hd ▸ Matrix.blockTriangular_diagonal _) (hd ▸ Matrix.blockTriangular_diagonal _)
    (D.blockUnitriangular_of_mem_positivePoints A hu) hL hM hM' hU
    ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)) (by simpa only [Units.val_mul] using h)

/-- **Uniqueness of the factors of `v * diag(d) * u`**, with `v` negative and `u` positive. The
diagonal matrices need not come from the torus of the datum. -/
theorem negativePoints_mul_diagonal_mul_positivePoints_inj {v v' u u' : D.points A}
    (hv : v ∈ D.negativePoints A) (hv' : v' ∈ D.negativePoints A)
    (hu : u ∈ D.positivePoints A) (hu' : u' ∈ D.positivePoints A) {d d' : Fin D.dim → Aˣ} :
    v.val * Matrix.GeneralLinearGroup.diagonal d * u.val =
        v'.val * Matrix.GeneralLinearGroup.diagonal d' * u'.val ↔
      v = v' ∧ d = d' ∧ u = u' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  obtain ⟨hv, hd, hu⟩ := D.eq_of_negativePoints_mul_diagonal_mul_positivePoints_eq hv hu d
    (D.blockUnitriangular_toDual_of_mem_negativePoints A hv')
    (Matrix.blockTriangular_diagonal fun j => (d' j : A)) (Matrix.blockTriangular_diagonal _)
    (D.blockUnitriangular_of_mem_positivePoints A hu')
    (by rw [h, Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_diagonal_apply])
  rw [Matrix.GeneralLinearGroup.coe_diagonal_apply] at hd
  exact ⟨Subtype.ext (Units.ext hv),
    funext fun j => Units.ext (congrFun (Matrix.diagonal_injective hd) j),
    Subtype.ext (Units.ext hu)⟩

/-- The leading weight-block minors of `v * diag(d) * u`, with `v` negative and `u` positive, are
units. The diagonal matrix need not come from the torus of the datum. -/
theorem isUnit_det_toBlock_negativePoints_mul_diagonal_mul_positivePoints {v u : D.points A}
    (hv : v ∈ D.negativePoints A) (hu : u ∈ D.positivePoints A) (d : Fin D.dim → Aˣ)
    (a : Fin (Nat.card (Set.range D.weight))) :
    IsUnit (((v.val * Matrix.GeneralLinearGroup.diagonal d * u.val :
      Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A).toBlock
        (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
        (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)).det := by
  have hL := D.blockUnitriangular_toDual_of_mem_negativePoints A hv
  have hU := D.blockUnitriangular_of_mem_positivePoints A hu
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  rw [Matrix.isUnit_det_toSquareBlockProp_mul_mul_iff hL.blockTriangular hU.blockTriangular
    hL.isUnit_det hU.isUnit_det fun _ _ hji hi => hji.trans hi, Matrix.toBlock_diagonal_self,
    Matrix.det_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun j => (d j).isUnit

end TauCeti.DynkinType.ChevalleyDatum
