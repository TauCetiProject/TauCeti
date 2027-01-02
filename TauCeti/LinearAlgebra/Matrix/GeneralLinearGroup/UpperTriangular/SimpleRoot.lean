/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Data.Fin.PartialProd

/-!
# The simple roots on the upper-triangular group

Let `R` be a commutative ring. The simple roots of `GLₙ₊₁` send an upper-triangular matrix `g` to
the ratios `gᵢᵢ / gᵢ₊₁,ᵢ₊₁` of consecutive diagonal entries. Together they form a homomorphism from
the upper-triangular group to `(Rˣ)ⁿ`, which is surjective already on the diagonal matrices. For a
subgroup `K` of `GLₙ₊₁(R)`, this file also defines the subgroup of `(Rˣ)ⁿ` of the values of the
simple roots on the upper-triangular elements of `K`.

## Main declarations

* `TauCeti.UpperTriangularGroup.simpleRootHom`: the simple roots on the upper-triangular group.
* `TauCeti.UpperTriangularGroup.exists_simpleRootHom_diagonalHom_eq`: they take all tuples of values
  on the diagonal matrices.
* `Subgroup.simpleRootValues`: the values of the simple roots on the upper-triangular elements of a
  subgroup of `GLₙ₊₁(R)`.
-/

public section

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

namespace TauCeti.UpperTriangularGroup

variable (R n) in
/-- The simple roots `g ↦ gᵢᵢ / gᵢ₊₁,ᵢ₊₁` of `GLₙ₊₁` on the upper-triangular group. -/
def simpleRootHom : upperTriangularGroup (Fin (n + 1)) R →* (Fin n → Rˣ) where
  toFun g i := diag g i.castSucc / diag g i.succ
  map_one' := by ext; simp
  map_mul' g h := by
    funext i
    simp only [map_mul, Pi.mul_apply, mul_div_mul_comm]

@[simp]
theorem simpleRootHom_apply (g : upperTriangularGroup (Fin (n + 1)) R) (i : Fin n) :
    simpleRootHom R n g i = diag g i.castSucc / diag g i.succ :=
  (rfl)

/-- The simple roots of `GLₙ₊₁` take all tuples of values, already on the diagonal matrices. -/
theorem exists_simpleRootHom_diagonalHom_eq (b : Fin n → Rˣ) :
    ∃ t : Fin (n + 1) → Rˣ, simpleRootHom R n (diagonalHom t) = b := by
  refine ⟨(Fin.partialProd b)⁻¹, funext fun i ↦ ?_⟩
  simp only [simpleRootHom_apply, diag_diagonalHom, Pi.inv_apply, inv_div_inv,
    Fin.partialProd_succ_div_partialProd_castSucc]

theorem simpleRootHom_surjective : Function.Surjective (simpleRootHom R n) := fun b ↦
  let ⟨t, ht⟩ := exists_simpleRootHom_diagonalHom_eq b
  ⟨diagonalHom t, ht⟩

end TauCeti.UpperTriangularGroup

namespace Subgroup

open TauCeti

/-- The values `(gᵢᵢ / gᵢ₊₁,ᵢ₊₁)ᵢ` of the simple roots on the upper-triangular elements `g` of a
subgroup `K` of `GLₙ₊₁(R)`. -/
def simpleRootValues (K : Subgroup (GL (Fin (n + 1)) R)) : Subgroup (Fin n → Rˣ) :=
  (K.subgroupOf (upperTriangularGroup (Fin (n + 1)) R)).map (UpperTriangularGroup.simpleRootHom R n)

theorem mem_simpleRootValues_iff {K : Subgroup (GL (Fin (n + 1)) R)} {b : Fin n → Rˣ} :
    b ∈ K.simpleRootValues ↔ ∃ g : upperTriangularGroup (Fin (n + 1)) R,
      (g : GL (Fin (n + 1)) R) ∈ K ∧ UpperTriangularGroup.simpleRootHom R n g = b :=
  Iff.rfl

/-- On the whole of `GLₙ₊₁(R)` the simple roots take all tuples of values. -/
@[simp]
theorem simpleRootValues_top : (⊤ : Subgroup (GL (Fin (n + 1)) R)).simpleRootValues = ⊤ := by
  rw [simpleRootValues, top_subgroupOf,
    map_top_of_surjective _ UpperTriangularGroup.simpleRootHom_surjective]

end Subgroup
