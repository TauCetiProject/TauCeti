/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Invertible matrices with a prescribed row and column

Over a commutative ring `R`, let `u` and `v` be vectors of `n → R` with the same entry `c` at an
index `i`, and suppose that `c` is a unit. Then some invertible matrix has `u` as its column `i`
and `v` as its row `i`. Writing `e` for the `i`-th standard basis vector, `u₀ = u - c e` and
`v₀ = v - c e`, it is the product

  `(1 + c⁻¹ u₀ eᵀ) · diag(1, …, c, …, 1) · (1 + c⁻¹ e v₀ᵀ)`

of three invertible rank-one perturbations of the identity
(`TauCeti.oneSubVecMulVecGL`); with the index `i` placed last it is the block matrix
`[[1 + c⁻¹ u₀ v₀ᵀ, u₀], [v₀ᵀ, c]]`. The hypothesis that `c` is a unit cannot be dropped: an
invertible matrix whose row `i` is `c eᵀ` has `c` as a factor of its determinant.

Over any (possibly noncommutative) ring `R`, any vector `v : n → R` with at least one unit entry
`v j` is the `i`-th column `g • Pi.single i 1` of an invertible matrix `g : GL n R`
(`TauCeti.exists_smul_single_eq_of_exists_isUnit`), obtained as the product of the rank-one
perturbation `1 - (e_j - v) e_jᵀ` (`TauCeti.oneSubVecMulVecGL`) and the transposition matrix
swapping `j` and `i`.

## Main results

* `TauCeti.exists_col_eq_and_row_eq_of_isUnit`: a column `u` and a row `v` through a common unit
  entry are the column and the row of an invertible matrix.
* `TauCeti.exists_smul_single_eq_of_exists_isUnit`: over any ring, a vector with a unit entry is
  the `i`-th column `g • Pi.single i 1` of an invertible matrix `g`.

## Provenance

`TauCeti.exists_smul_single_eq_of_exists_isUnit` is adapted from `New.exists_GL_smul_single` in
`grh/src/Lib/General/LinearAlgebra/TensorChains.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/TensorChains.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from commutative rings to
arbitrary rings.
-/

public section

open Matrix

namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Completing a row and a column through a unit.** If `u` and `v` have the same entry at `i`
and that entry is a unit, some invertible matrix has `u` as its column `i` and `v` as its row
`i`. -/
theorem exists_col_eq_and_row_eq_of_isUnit {u v : n → R} {i : n} (huv : u i = v i)
    (hu : IsUnit (u i)) :
    ∃ g : GL n R, (g : Matrix n n R).col i = u ∧ (g : Matrix n n R).row i = v := by
  obtain ⟨c, hc⟩ := hu
  set e : n → R := Pi.single i 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  -- the three factors `1 + c⁻¹ u₀ eᵀ`, `1 - (1 - c) e eᵀ` and `1 + c⁻¹ e v₀ᵀ`
  set a : n → R := -((c⁻¹ : Rˣ) : R) • (u - (c : R) • e) with ha
  set b : n → R := -((c⁻¹ : Rˣ) : R) • (v - (c : R) • e) with hb
  have hea : e ⬝ᵥ a = 0 := by simp [ha, he, hc]
  have hbe : b ⬝ᵥ e = 0 := by simp [hb, he, hc, huv]
  let X := oneSubVecMulVecGL (-1) a e (by rw [hea]; simp)
  let Z := oneSubVecMulVecGL (-c) ((1 - (c : R)) • e) e (by
    rw [dotProduct_smul, hee]; simp [add_comm, sub_eq_add_neg])
  let Y := oneSubVecMulVecGL (-1) e b (by rw [hbe]; simp)
  have hcinv : (c : R) * ((c⁻¹ : Rˣ) : R) = 1 := c.mul_inv
  refine ⟨X * Z * Y, ?_, ?_⟩
  -- the column `i` is `X Z Y e = X (c e) = u`, and the row `i` is `eᵀ X Z Y = c eᵀ Y = vᵀ`
  · simp only [Units.val_mul, ← mulVec_single_one, ← he, ← mulVec_mulVec, X, Y, Z,
      coe_oneSubVecMulVecGL, one_sub_vecMulVec_mulVec, hbe, hee, ha, zero_smul, sub_zero,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_one, smul_sub, smul_smul]
    linear_combination (norm := module) hcinv • (u - (c : R) • e)
  · simp only [Units.val_mul, ← single_one_vecMul, ← he, ← vecMul_vecMul, X, Y, Z,
      coe_oneSubVecMulVecGL, vecMul_one_sub_vecMulVec, hea, hee, hb, zero_smul, sub_zero,
      sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_one, smul_sub, smul_smul]
    linear_combination (norm := module) hcinv • (v - (c : R) • e)

section Ring

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Over any ring `R`, a vector `v : n → R` with a unit entry is, for any index `i`, the `i`-th
column `g • Pi.single i 1` of an invertible matrix `g : GL n R`. -/
theorem exists_smul_single_eq_of_exists_isUnit {v : n → R} (hv : ∃ j : n, IsUnit (v j)) (i : n) :
    ∃ g : GL n R, g • Pi.single i 1 = v := by
  obtain ⟨j, u, hu⟩ := hv
  let e : n → R := Pi.single j 1
  have hdot : e ⬝ᵥ (e - v) = ((-u : Rˣ) : R) + 1 := by
    simp only [e, single_one_dotProduct, Pi.sub_apply, Pi.single_eq_same, hu, Units.val_neg,
      neg_add_eq_sub]
  let A : GL n R := oneSubVecMulVecGL (-u) (e - v) e hdot
  let P : GL n R := (Matrix.permMatrixHom (R := R)).toHomUnits (Equiv.swap j i)
  refine ⟨A * P, ?_⟩
  rw [mul_smul, Units.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, Matrix.smul_eq_mulVec,
    MonoidHom.coe_toHomUnits, Matrix.permMatrixHom_apply, Equiv.swap_inv]
  have hPe : (Equiv.swap j i).permMatrix R *ᵥ Pi.single i 1 = e := by
    ext k
    simp [e, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ← Equiv.eq_symm_apply, Pi.single_apply]
  have hej : e j = 1 := by simp [e]
  rw [hPe, coe_oneSubVecMulVecGL, sub_mulVec, one_mulVec, vecMulVec_mulVec,
    single_one_dotProduct, hej, MulOpposite.op_one, one_smul, sub_sub_cancel]

end Ring

end TauCeti
