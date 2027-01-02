/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.Decoration
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Permutation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Simple changes of basis

For a decoration `X ⊆ K₁(R)` of a ring with involution, an invertible matrix is `X`-simple when its
class in `K₁(R)` lies in `X`. These are the changes of basis allowed between the based modules of
the `X`-decorated L-groups. Besides being a subgroup, the `X`-simple matrices are stable under
conjugate transposition and contain block diagonal sums, block unipotent matrices, permutation
matrices and the scalar matrices of units whose class lies in `X`.

## Main definitions

* `TauCeti.Decoration.simpleGL`: the subgroup of `X`-simple invertible matrices.

## Main results

* `TauCeti.Decoration.scalar_mem_simpleGL`: a scalar matrix `a I` is `X`-simple when the class of
  `a` lies in `X`.
* `TauCeti.Decoration.permutationGL_mem_simpleGL`: permutation matrices are `X`-simple.
* `TauCeti.Decoration.star_mem_simpleGL_iff`, `TauCeti.Decoration.neg_mem_simpleGL_iff`: a matrix
  is `X`-simple exactly when its conjugate transpose, or its negative, is.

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
  rw [mem_simpleGL_iff, AlgebraicK1.mkOfFintype_apply, ← Equiv.star_reindexGL,
    ← AlgebraicK1.star_mk, ← AlgebraicK1.mkOfFintype_apply]
  exact X.star_mem hu

/-- A matrix is simple exactly when its conjugate transpose is. -/
@[simp]
theorem star_mem_simpleGL_iff {u : GL ι R} : star u ∈ X.simpleGL ι ↔ u ∈ X.simpleGL ι :=
  ⟨fun h => star_star u ▸ X.star_mem_simpleGL h, X.star_mem_simpleGL⟩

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

/-- A scalar matrix `a I` is simple when the class of the unit `a` lies in the decoration. -/
theorem scalar_mem_simpleGL {a : Rˣ} (ha : AlgebraicK1.ofUnits R a ∈ X.carrier) :
    GeneralLinearGroup.scalar ι a ∈ X.simpleGL ι := by
  rw [mem_simpleGL_iff, AlgebraicK1.mkOfFintype_scalar]
  exact pow_mem ha _

/-- The matrix `-1` is simple, since the class of `-1` belongs to every decoration. -/
theorem neg_one_mem_simpleGL : (-1 : GL ι R) ∈ X.simpleGL ι := by
  have h : GeneralLinearGroup.scalar ι (-1 : Rˣ) = -1 := Units.ext (by
    simp only [GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_one, map_neg, map_one])
  exact h ▸ X.scalar_mem_simpleGL X.ofUnits_neg_one_mem

/-- The negative of a simple matrix is simple. -/
theorem neg_mem_simpleGL {u : GL ι R} (hu : u ∈ X.simpleGL ι) : -u ∈ X.simpleGL ι := by
  rw [← neg_one_mul]
  exact mul_mem X.neg_one_mem_simpleGL hu

/-- A matrix is simple exactly when its negative is. -/
@[simp]
theorem neg_mem_simpleGL_iff {u : GL ι R} : -u ∈ X.simpleGL ι ↔ u ∈ X.simpleGL ι :=
  ⟨fun h => neg_neg u ▸ X.neg_mem_simpleGL h, X.neg_mem_simpleGL⟩

/-- The scalar matrix `ε I` of a sign `ε` is simple. -/
theorem scalar_intUnit_mem_simpleGL (ε : ℤˣ) :
    GeneralLinearGroup.scalar ι (Units.map (Int.castRingHom R : ℤ →* R) ε) ∈ X.simpleGL ι := by
  refine X.scalar_mem_simpleGL ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [map_one, map_one]
    exact one_mem _
  · have h : Units.map (Int.castRingHom R : ℤ →* R) (-1) = -1 := Units.ext (by simp)
    rw [h]
    exact X.ofUnits_neg_one_mem

/-- Permutation matrices are `X`-simple for every decoration `X`. -/
theorem permutationGL_mem_simpleGL (σ : Equiv.Perm ι) :
    permutationGL (k := R) σ ∈ X.simpleGL ι := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [map_one]
    exact one_mem _
  | swap_mul σ a b hab ih =>
    -- The signed Weyl word of a transposition is elementary, and it is the permutation matrix of
    -- the transposition times a diagonal matrix with entries `±1`.
    rw [map_mul]
    refine mul_mem ?_ ih
    have hdiag : GeneralLinearGroup.diagonal (Pi.mulSingle b (-1 : Rˣ)) ∈ X.simpleGL ι := by
      rw [mem_simpleGL_iff, AlgebraicK1.mkOfFintype_diagGL]
      refine prod_mem fun i _ => ?_
      rcases eq_or_ne i b with rfl | hi
      · rw [Pi.mulSingle_eq_same]
        exact X.ofUnits_neg_one_mem
      · rw [Pi.mulSingle_eq_of_ne hi, map_one]
        exact one_mem _
    refine (Subgroup.mul_mem_cancel_left _ hdiag).1 ?_
    rw [← transvectionWeylElement_eq_diagGL_mul_permutationGL hab]
    exact X.elementarySubgroup_le_simpleGL (transvectionWeylElement_mem_elementarySubgroup hab)

end TauCeti.Decoration
