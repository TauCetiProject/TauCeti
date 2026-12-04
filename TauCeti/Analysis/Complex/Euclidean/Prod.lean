/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Complex numbers as a Euclidean product

`Complex.equivRealProdL2` identifies a complex number with its real and imaginary coordinates
in the `L²` product `WithLp 2 (ℝ × ℝ)` of two real lines, preserving the Euclidean norm and
hence the inner product.
-/

public section

namespace Complex

/-- The complex plane as the Euclidean product: the real-linear isometry `z ↦ (re z, im z)` from
`ℂ` to the `L²` product `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def equivRealProdL2 : ℂ ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toLinearEquiv := equivRealProdLm.trans (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm
  norm_map' z := by
    simp [WithLp.prod_norm_eq_of_L2, Complex.norm_def, Complex.normSq_apply, ← sq]

/-- The coordinate isometry sends a complex number to its real and imaginary parts. -/
@[simp]
theorem equivRealProdL2_apply (z : ℂ) : equivRealProdL2 z = WithLp.toLp 2 (z.re, z.im) := (rfl)

/-- The inverse coordinate isometry sends `(x, y)` to `x + iy`. -/
@[simp]
theorem equivRealProdL2_symm_apply (p : WithLp 2 (ℝ × ℝ)) :
    equivRealProdL2.symm p = (p.fst : ℂ) + p.snd * I := by
  apply equivRealProdL2.injective
  rw [WithLp.ext_iff]
  simp [Prod.ext_iff]

end Complex
