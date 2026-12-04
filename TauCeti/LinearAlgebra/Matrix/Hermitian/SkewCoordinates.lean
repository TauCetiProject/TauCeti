/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Real coordinates on skew-Hermitian matrices

For a real matrix `y`, `Matrix.skewOfReal y` is the skew-Hermitian complex matrix with entries
`I * y a a` on the diagonal and `((1 + I) * y a b - (1 - I) * y b a) / √2` off it. The factor
`√2` makes `(y a b, y b a)` an orthogonal change of `(Re x a b, Im x a b)`, so Lebesgue measure
in `y` is Lebesgue measure in `Im x a a` and `Re x a b`, `Im x a b` for one of each pair
`(a, b)`, `(b, a)`, `a ≠ b`. The inverse coordinate map is `Matrix.skewCoords`, which reads the
real coordinates back from a complex matrix: its entries are `Re x a b + Im x a b`, divided by
`√2` off the diagonal. It is a left inverse of `Matrix.skewOfReal`, and a two-sided one on
skew-Hermitian matrices.

## Main definitions and results

* `Matrix.skewOfReal`: the skew-Hermitian matrix with given real coordinates.
* `Matrix.skewCoords`: the real coordinates of a complex matrix.
* `Matrix.skewCoords_skewOfReal`: `skewCoords` reads the coordinates back.
* `Matrix.conjTranspose_skewOfReal`: `skewOfReal y` is skew-Hermitian.
* `Matrix.skewOfReal_skewCoords`: a skew-Hermitian matrix is recovered from its coordinates.

## Provenance

`Matrix.skewOfReal` and `Matrix.skewCoords` are adapted from `New.skewOfReal` and
`New.skewCoords` in `src/Lib/General/LinearAlgebra/HermitianMatrices.lean`, and
`Matrix.skewCoords_skewOfReal`, `Matrix.conjTranspose_skewOfReal` and
`Matrix.skewOfReal_skewCoords` from the lemmas of the same names in
`src/Lib/DiscreteSeries/Haar/CayleyChart.lean`, of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Complex
open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The skew-Hermitian matrix `x` with real coordinates `y`: its entries are `I * y a a` on the
diagonal and `((1 + I) * y a b - (1 - I) * y b a) / √2` off it. The factor `√2` makes
`(y a b, y b a)` an orthogonal change of `(Re x a b, Im x a b)`, so Lebesgue measure in `y` is
Lebesgue measure in `Im x a a` and `Re x a b`, `Im x a b` for one of each pair `(a, b)`, `(b, a)`,
`a ≠ b`. -/
def skewOfReal : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℂ where
  toFun y := of fun a b ↦ ((1 + I) * y a b - (1 - I) * y b a) / if a = b then 2 else √2
  map_add' := by
    simp [funext_iff]
    grind
  map_smul' := by
    simp [funext_iff]
    grind

/-- The real coordinates of a complex matrix `x`: the entries `Re x a b + Im x a b`, divided by
`√2` off the diagonal. It is a left inverse of `Matrix.skewOfReal`, and a two-sided one on
skew-Hermitian `x`. -/
def skewCoords : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℝ where
  toFun x := of fun a b ↦ ((x a b).re + (x a b).im) / if a = b then 1 else √2
  map_add' := by
    simp [funext_iff]
    grind
  map_smul' := by
    simp [funext_iff]
    grind

omit [Fintype n] in
/-- Entrywise formula for `Matrix.skewOfReal`. -/
@[simp]
theorem skewOfReal_apply (y : Matrix n n ℝ) (a b : n) :
    skewOfReal y a b = ((1 + I) * y a b - (1 - I) * y b a) / if a = b then 2 else √2 := by
  simp [skewOfReal]

omit [Fintype n] in
/-- Entrywise formula for `Matrix.skewCoords`. -/
@[simp]
theorem skewCoords_apply (x : Matrix n n ℂ) (a b : n) :
    skewCoords x a b = ((x a b).re + (x a b).im) / if a = b then 1 else √2 := by
  simp [skewCoords]

variable (y : Matrix n n ℝ) {x : Matrix n n ℂ}

omit [Fintype n] in
/-- `skewCoords` reads the real coordinates `y` back from the skew-Hermitian matrix
`skewOfReal y`. -/
@[simp]
theorem skewCoords_skewOfReal : skewCoords (skewOfReal y) = y := by
  ext a b
  obtain rfl | hab := eq_or_ne a b
  · simp [skewCoords, skewOfReal]
  · suffices ((y a b - y b a) / √2 + (y a b + y b a) / √2) / √2 = y a b by
      simpa [skewCoords, skewOfReal, hab]
    rw [← add_div, div_div, Real.mul_self_sqrt zero_le_two]
    ring

omit [Fintype n] in
/-- The matrix `skewOfReal y` with real coordinates `y` is skew-Hermitian. -/
@[simp]
theorem conjTranspose_skewOfReal : (skewOfReal y)ᴴ = -skewOfReal y := by
  ext a b
  obtain rfl | hab := eq_or_ne a b
  · simp [skewOfReal]
    ring
  · simp [skewOfReal, hab, hab.symm]
    ring

omit [Fintype n] in
/-- A skew-Hermitian matrix `x` is recovered by `skewOfReal` from its real coordinates
`skewCoords x`. -/
@[simp]
theorem skewOfReal_skewCoords (hx : xᴴ = -x) : skewOfReal (skewCoords x) = x := by
  ext a b
  obtain ⟨h_re, h_im⟩ : (x b a).re = -(x a b).re ∧ (x b a).im = (x a b).im := by
    simpa [Complex.ext_iff] using (congr_fun₂ hx a b : star (x b a) = -x a b)
  obtain rfl | hab := eq_or_ne a b
  · -- The diagonal entry of a skew-Hermitian matrix has real part `0`, from `h_re` at `b = a`.
    have hdiag : (x a a).re = 0 := by linarith
    simp [skewCoords, skewOfReal, Complex.ext_iff, hdiag]
  · suffices (((x a b).re + (x a b).im) / √2 - ((x b a).re + (x b a).im) / √2) / √2 = (x a b).re ∧
        (((x a b).re + (x a b).im) / √2 + ((x b a).re + (x b a).im) / √2) / √2 = (x a b).im by
      simpa [skewCoords, skewOfReal, Complex.ext_iff, hab, hab.symm]
    rw [h_re, h_im, ← sub_div, ← add_div, div_div, div_div, Real.mul_self_sqrt zero_le_two]
    constructor <;> ring

end Matrix
