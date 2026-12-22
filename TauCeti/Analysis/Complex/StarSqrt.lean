/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Star normalization of inverse square-root units

`Complex.star_mk0_inv_sqrt` expresses the conjugation normalization of the complex unit
obtained from the inverse square root of a positive real number. In particular, it supplies
the scalar normalization for orthonormal fundamental representations of quantum groups.
-/

public section

namespace Complex

/-- The unit given by the inverse square root of a positive real number satisfies
`star β = q⁻¹ * β⁻¹` after coercion to `ℂ`. -/
theorem star_mk0_inv_sqrt {q : ℝ} (hq : 0 < q) :
    star ((Units.mk0 (Real.sqrt q : ℂ)⁻¹
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))) : ℂ) =
      (q : ℂ)⁻¹ * ((Units.mk0 (Real.sqrt q : ℂ)⁻¹
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))) : ℂ)⁻¹ := by
  simp only [Units.val_mk0, star_inv₀, Complex.star_def, Complex.conj_ofReal, inv_inv]
  have hs : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq.le
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hs0 : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  field_simp
  linear_combination -hs

end Complex
