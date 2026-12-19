/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Upper triangular matrices and the standard flag

For a basis `b` of `M` indexed by `Fin n`, the standard flag of `b` is the chain of subspaces
`b.flag k = span {b i | i < k}`. A matrix `U` that is upper triangular maps, read in the basis
`b`, every member of the flag into itself. If its determinant is a unit, it maps every member
onto itself.

## Main results

* `Module.Basis.flag_eq_span_range_castLE`: `b.flag j` is spanned by the first `j` basis vectors.
* `Matrix.IsUpperTriangular.flag_le_comap_toLin`: `U (b.flag k) ⊆ b.flag k`.
* `Matrix.IsUpperTriangular.map_toLin_flag`: `U (b.flag k) = b.flag k` when `det U` is a unit.
-/

public section

open Module

variable {R M : Type*} {n : ℕ}

/-- The member `b.flag j` of the flag of a basis `b` indexed by `Fin n` is the span of the first
`j` basis vectors. -/
theorem Module.Basis.flag_eq_span_range_castLE [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Basis (Fin n) R M) {j : ℕ} (hj : j ≤ n) :
    b.flag ⟨j, Nat.lt_succ_of_le hj⟩ =
      Submodule.span R (Set.range fun i : Fin j ↦ b (i.castLE hj)) := by
  rw [Basis.flag]
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, by rwa [Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc] at hi⟩, ?_⟩
    simp only [Fin.castLE_mk, Fin.eta]
  · rintro ⟨i, rfl⟩
    refine ⟨i.castLE hj, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc, Fin.val_castLE]
    exact i.isLt

namespace Matrix

/-- An upper triangular matrix, read in a basis `b` indexed by `Fin n`, maps every member of the
flag of `b` into itself. -/
theorem IsUpperTriangular.flag_le_comap_toLin [CommSemiring R] [AddCommMonoid M] [Module R M]
    (b : Basis (Fin n) R M) {U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular)
    (k : Fin (n + 1)) : b.flag k ≤ (b.flag k).comap (toLin b b U) := by
  intro x hx
  rw [Basis.mem_flag_iff_repr_eq_zero] at hx
  rw [Submodule.mem_comap, Basis.mem_flag_iff_repr_eq_zero]
  intro i hi
  rw [repr_toLin]
  exact hU.mulVec_apply_eq_zero fun l hil ↦ hx l (hi.trans (Fin.castSucc_le_castSucc_iff.2 hil))

/-- An upper triangular matrix whose determinant is a unit, read in a basis `b` indexed by
`Fin n`, maps every member of the flag of `b` onto itself. -/
theorem IsUpperTriangular.map_toLin_flag [CommRing R] [AddCommMonoid M] [Module R M]
    (b : Basis (Fin n) R M) {U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular)
    (hdet : IsUnit U.det) (k : Fin (n + 1)) : (b.flag k).map (toLin b b U) = b.flag k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (hU.flag_le_comap_toLin b k)) fun x hx ↦ ?_
  have := U.invertibleOfIsUnitDet hdet
  have hinv : U⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hU
  refine ⟨toLin b b U⁻¹ x, hinv.flag_le_comap_toLin b k hx, ?_⟩
  rw [← LinearMap.comp_apply, ← toLin_mul, mul_nonsing_inv U hdet, toLin_one, LinearMap.id_apply]

end Matrix
