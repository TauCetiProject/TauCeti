/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.Decoration
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# Simple changes of basis

For a decoration `X ⊆ K₁(R)` of a ring with involution, an invertible matrix is `X`-simple when its
class in `K₁(R)` lies in `X`. These are the changes of basis allowed between the based modules of
the `X`-decorated L-groups. Besides being a subgroup, the `X`-simple matrices are stable under
conjugate transposition and contain block diagonal sums, block unipotent matrices and permutation
matrices.

## Main definitions

* `TauCeti.Decoration.simpleGL`: the subgroup of `X`-simple invertible matrices.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §5.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.Decoration

variable {R : Type*} [Ring R] [StarRing R] (X : Decoration R)
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (ι) in
/-- The subgroup of `X`-simple invertible matrices: those whose class in `K₁(R)` lies in the
decoration `X`. -/
def simpleGL : Subgroup (GL ι R) :=
  X.carrier.comap (AlgebraicK1.mkOfFintype R ι)

/-- A matrix is `X`-simple when its class in `K₁(R)` lies in `X`. -/
theorem mem_simpleGL_iff {u : GL ι R} :
    u ∈ X.simpleGL ι ↔ AlgebraicK1.mkOfFintype R ι u ∈ X.carrier :=
  Iff.rfl

/-- Over the index type `Fin n`, simplicity is a condition on `TauCeti.AlgebraicK1.mk`. -/
theorem mem_simpleGL_fin_iff {n : ℕ} {u : GL (Fin n) R} :
    u ∈ X.simpleGL (Fin n) ↔ AlgebraicK1.mk R n u ∈ X.carrier := by
  rw [mem_simpleGL_iff, AlgebraicK1.mkOfFintype_fin]

/-- Relabelling the indices preserves simplicity. -/
@[simp]
theorem reindexGL_mem_simpleGL_iff (e : ι ≃ κ) {u : GL ι R} :
    e.reindexGL R u ∈ X.simpleGL κ ↔ u ∈ X.simpleGL ι := by
  rw [mem_simpleGL_iff, mem_simpleGL_iff, AlgebraicK1.mkOfFintype_reindexGL]

/-- The conjugate transpose of a simple matrix is simple. -/
theorem star_mem_simpleGL {u : GL ι R} (hu : u ∈ X.simpleGL ι) : star u ∈ X.simpleGL ι := by
  have h : AlgebraicK1.mkOfFintype R ι (star u) = star (AlgebraicK1.mkOfFintype R ι u) := by
    rw [AlgebraicK1.mkOfFintype_apply, AlgebraicK1.mkOfFintype_apply, AlgebraicK1.star_mk]
    refine congrArg _ (Units.ext ?_)
    ext i j
    simp [star_eq_conjTranspose]
  rw [mem_simpleGL_iff, h]
  exact X.star_mem hu

/-- A block diagonal sum of simple matrices is simple. -/
theorem fromBlocksGL_mem_simpleGL {u : GL ι R} {v : GL κ R} (hu : u ∈ X.simpleGL ι)
    (hv : v ∈ X.simpleGL κ) : fromBlocksGL (u, v) ∈ X.simpleGL (ι ⊕ κ) := by
  rw [mem_simpleGL_iff, AlgebraicK1.mkOfFintype_fromBlocksGL]
  exact mul_mem hu hv

/-- Elementary matrices are simple. -/
theorem elementarySubgroup_le_simpleGL : elementarySubgroup ι R ≤ X.simpleGL ι := fun u hu => by
  have h := AlgebraicK1.elementarySubgroup_le_ker_mkOfFintype hu
  rw [mem_simpleGL_iff, MonoidHom.mem_ker.1 h]
  exact one_mem _

/-- Upper block unipotent matrices are simple. -/
theorem upperBlockGL_mem_simpleGL (M : Matrix ι κ R) : upperBlockGL M ∈ X.simpleGL (ι ⊕ κ) :=
  X.elementarySubgroup_le_simpleGL (upperBlockGL_mem_elementarySubgroup M)

/-- Lower block unipotent matrices are simple. -/
theorem lowerBlockGL_mem_simpleGL (M : Matrix κ ι R) : lowerBlockGL M ∈ X.simpleGL (ι ⊕ κ) :=
  X.elementarySubgroup_le_simpleGL (lowerBlockGL_mem_elementarySubgroup M)

/-- The matrix `-1` is simple, since the class of `-1` belongs to every decoration. -/
theorem neg_one_mem_simpleGL : (-1 : GL ι R) ∈ X.simpleGL ι := by
  have h : GeneralLinearGroup.scalar ι (-1 : Rˣ) = -1 := by
    refine Units.ext ?_
    change Matrix.scalar ι (-1 : R) = -1
    rw [map_neg, map_one]
  rw [mem_simpleGL_iff, ← h, AlgebraicK1.mkOfFintype_scalar]
  exact pow_mem X.ofUnits_neg_one_mem _

/-- The negative of a simple matrix is simple. -/
theorem neg_mem_simpleGL {u : GL ι R} (hu : u ∈ X.simpleGL ι) : -u ∈ X.simpleGL ι := by
  rw [← neg_one_mul]
  exact mul_mem X.neg_one_mem_simpleGL hu

/-- A sign times a simple matrix is simple. -/
theorem units_smul_mem_simpleGL (ε : ℤˣ) :
    GeneralLinearGroup.scalar ι (Units.map (Int.castRingHom R : ℤ →* R) ε) ∈ X.simpleGL ι := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [map_one, map_one]
    exact one_mem _
  · have h : Units.map (Int.castRingHom R : ℤ →* R) (-1) = -1 := Units.ext (by simp)
    rw [h, mem_simpleGL_iff, AlgebraicK1.mkOfFintype_scalar]
    exact pow_mem X.ofUnits_neg_one_mem _

/-- Permutation matrices are simple: a transposition is a product of elementary matrices and a
diagonal matrix with entries `±1`. -/
theorem permutationGL_mem_simpleGL (σ : Equiv.Perm ι) :
    permutationGL (k := R) σ ∈ X.simpleGL ι := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [map_one]
    exact one_mem _
  | swap_mul σ a b hab ih =>
    rw [map_mul]
    refine mul_mem ?_ ih
    have h : permutationGL (k := R) (Equiv.swap a b) =
        transvectionUnit hab (1 : R) * transvectionUnit hab.symm (-1) * transvectionUnit hab 1 *
          GeneralLinearGroup.diagonal (Pi.mulSingle a (-1)) := by
      refine Units.ext (Matrix.ext_of_mulVec_single fun k => ?_)
      simp only [permutationGL_coe, Equiv.swap_inv, Units.val_mul, ← mulVec_mulVec,
        transvectionUnit_mulVec, GeneralLinearGroup.coe_diagonal_apply]
      ext l
      by_cases hla : l = a <;> by_cases hlb : l = b <;> by_cases hka : k = a <;>
        by_cases hkb : k = b <;>
        simp_all [Function.update_apply, mulVec_diagonal, Pi.mulSingle_apply, Pi.single_apply,
          Equiv.swap_apply_def, eq_comm]
    have hdiag : GeneralLinearGroup.diagonal (Pi.mulSingle a (-1 : Rˣ)) ∈ X.simpleGL ι := by
      rw [mem_simpleGL_iff, AlgebraicK1.mkOfFintype_diagGL]
      refine prod_mem fun i _ => ?_
      rcases eq_or_ne i a with rfl | hi
      · rw [Pi.mulSingle_eq_same]
        exact X.ofUnits_neg_one_mem
      · rw [Pi.mulSingle_eq_of_ne hi, map_one]
        exact one_mem _
    have helem (i j : ι) (hij : i ≠ j) (c : R) : transvectionUnit hij c ∈ X.simpleGL ι :=
      X.elementarySubgroup_le_simpleGL (transvectionUnit_mem_elementarySubgroup hij c)
    rw [h]
    exact mul_mem (mul_mem (mul_mem (helem _ _ _ _) (helem _ _ _ _)) (helem _ _ _ _)) hdiag

end TauCeti.Decoration
