/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Complex numbers and Euclidean products

`Complex.equivRealProdL2` identifies a complex number with its real and imaginary coordinates
in the `L²` product `WithLp 2 (ℝ × ℝ)` of two real lines, preserving the Euclidean norm and
hence the inner product.

`TauCeti.complexProdRealLinearIsometryEquiv` identifies the `L²` product `WithLp 2 (ℂ × ℝ)`
with `EuclideanSpace ℝ (Fin 3)` via `(u, t) ↦ (Re u, Im u, t)`.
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

namespace TauCeti

/-- The linear isometry `WithLp 2 (ℂ × ℝ) ≃ₗᵢ[ℝ] ℝ³` sending `(u, t)` to `(Re u, Im u, t)`. -/
noncomputable def complexProdRealLinearIsometryEquiv :
    WithLp 2 (ℂ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x.fst.re, x.fst.im, x.snd]
  invFun y := WithLp.toLp 2 (⟨y 0, y 1⟩, y 2)
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  left_inv x := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.eta, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd, Prod.mk.eta,
      WithLp.toLp_ofLp]
  right_inv y := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    ring

/-- `TauCeti.complexProdRealLinearIsometryEquiv` sends `(u, t)` to `(Re u, Im u, t)`. -/
@[simp]
theorem complexProdRealLinearIsometryEquiv_apply (x : WithLp 2 (ℂ × ℝ)) :
    complexProdRealLinearIsometryEquiv x = !₂[x.fst.re, x.fst.im, x.snd] :=
  (rfl)

/-- The inverse of `TauCeti.complexProdRealLinearIsometryEquiv` sends `(x₀, x₁, x₂)` to
`(x₀ + i x₁, x₂)`. -/
@[simp]
theorem complexProdRealLinearIsometryEquiv_symm_apply (y : EuclideanSpace ℝ (Fin 3)) :
    complexProdRealLinearIsometryEquiv.symm y = WithLp.toLp 2 (⟨y 0, y 1⟩, y 2) :=
  (rfl)

end TauCeti
