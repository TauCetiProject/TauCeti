/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# The idele norm of the determinant of an adelic matrix

For a Dedekind domain `R` with fraction field `K`, adeles `𝔸 = 𝔸[R, K]` and a finite type `ι`,
the determinant of the image in `GL_ι(𝔸)` of a matrix `γ ∈ GL_ι(K)` is the principal idele of
`det γ` (`Matrix.GeneralLinearGroup.det_map_eq_unitEmbedding`).
For a number field `K`, the function `g ↦ |det g|` on `GL_ι(𝔸)` is
multiplicative, and by the product formula it is `1` on `GL_ι(K)`, which follows from this
description of the determinant. These norm facts are recorded in the form in which they are used for
functions on `GL_ι(K) \ GL_ι(𝔸)`.

## Main results

* `Matrix.GeneralLinearGroup.det_map_eq_unitEmbedding`: the determinant of the image in
  `GL_ι(𝔸[R, K])` of a matrix in `GL_ι(K)` is the principal idele of its determinant, for a
  Dedekind domain `R` with fraction field `K` and a finite index type `ι`.
* `Matrix.GeneralLinearGroup.ideleNorm_det_map`: `|det γ| = 1` for `γ ∈ GL_ι(K)`.
* `Matrix.GeneralLinearGroup.ideleNorm_det_mul_cpow`: `|det (g h)| ^ s = |det g| ^ s |det h| ^ s`
  for a complex exponent `s`.
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal MatrixGroups

namespace Matrix.GeneralLinearGroup

/-- For a Dedekind domain `R` with fraction field `K` and a finite index type `ι`, the determinant
of the image in `GL_ι(𝔸[R, K])` of a matrix in `GL_ι(K)` is the principal idele of its
determinant. -/
@[simp]
theorem det_map_eq_unitEmbedding {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Fintype ι] [DecidableEq ι] (Y : GL ι K) :
    det (map (algebraMap K 𝔸[R, K]) Y) = IdeleGroup.unitEmbedding R K (det Y) := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.map_det, Units.coe_map, IdeleGroup.val_unitEmbedding_apply,
    MonoidHom.coe_ofClass]

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- **The product formula for `GL_ι(K)`**: the determinant of a rational matrix has idele norm
`1`. -/
theorem ideleNorm_det_map (Y : GL ι K) :
    ideleNorm (det (map (algebraMap K 𝔸[K]) Y)) = 1 := by
  rw [det_map_eq_unitEmbedding, ideleNorm_unitEmbedding]

/-- The factor `|det (g h)| ^ s` is multiplicative. -/
theorem ideleNorm_det_mul_cpow (g h : GL ι 𝔸[K]) (s : ℂ) :
    (((ideleNorm (det (g * h)) : ℝ≥0) : ℝ) : ℂ) ^ s =
      (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s * (((ideleNorm (det h) : ℝ≥0) : ℝ) : ℂ) ^ s := by
  rw [map_mul, map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (NNReal.coe_nonneg _)]

end Matrix.GeneralLinearGroup
