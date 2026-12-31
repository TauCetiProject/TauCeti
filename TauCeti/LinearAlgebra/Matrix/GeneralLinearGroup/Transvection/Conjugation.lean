/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.Data.Matrix.Basis

/-!
# Conjugates of transvections by arbitrary invertible matrices

For `g` in `GL n A` and `i ≠ j`, the conjugate of the transvection `xᵢⱼ(c) = 1 + c Eᵢⱼ` is
`g⁻¹ xᵢⱼ(c) g = 1 + g⁻¹ (c Eᵢⱼ) g`, so its entries involve only column `i` of `g⁻¹` and row `j` of
`g`. The formulas for diagonal matrices and permutation matrices `g`, for which the conjugate is
again a transvection, are in `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection`.

## Main results

* `TauCeti.coe_inv_mul_transvectionUnit_mul`: the conjugate as a matrix.
* `TauCeti.coe_inv_mul_transvectionUnit_mul_apply`: its entries.
-/

public section

open Matrix

namespace TauCeti

variable {n A : Type*} [Fintype n] [DecidableEq n] [Ring A] {i j : n}

/-- The conjugate of the transvection `1 + c Eᵢⱼ` by `g` is `1 + g⁻¹ (c Eᵢⱼ) g`. -/
theorem coe_inv_mul_transvectionUnit_mul (hij : i ≠ j) (g : GL n A) (c : A) :
    ((g⁻¹ * transvectionUnit hij c * g : GL n A) : Matrix n n A) =
      1 + ((g⁻¹ : GL n A) : Matrix n n A) * single i j c * (g : Matrix n n A) := by
  simp only [Units.val_mul, coe_transvectionUnit_eq_one_add_single, mul_add, add_mul, mul_one,
    Units.inv_mul]

/-- The entries of the conjugate of the transvection `1 + c Eᵢⱼ` by `g`. -/
theorem coe_inv_mul_transvectionUnit_mul_apply (hij : i ≠ j) (g : GL n A) (c : A) (a b : n) :
    ((g⁻¹ * transvectionUnit hij c * g : GL n A) : Matrix n n A) a b =
      (1 : Matrix n n A) a b +
        ((g⁻¹ : GL n A) : Matrix n n A) a i * c * (g : Matrix n n A) j b := by
  rw [coe_inv_mul_transvectionUnit_mul, Matrix.add_apply, mul_single_mul_apply]

end TauCeti
