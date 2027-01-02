/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Determinant
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar

/-!
# The idele norm of the determinant of an adelic matrix

For a number field `K` with adeles `𝔸` and a finite type `ι`, the function `g ↦ |det g|` on
`GL_ι(𝔸)` is multiplicative, and by the product formula it is `1` on `GL_ι(K)`. On the
scalar matrix of an idele `z` it is `|z| ^ #ι`, and it is inverted by `g ↦ ᵗg⁻¹`. This file records
these facts in the form in which they are used for functions on `GL_ι(K) \ GL_ι(𝔸)`, all but
the second for complex powers `|det g| ^ s`.

## Main results

* `Matrix.GeneralLinearGroup.ideleNorm_det_map`: `|det γ| = 1` for `γ ∈ GL_ι(K)`.
* `Matrix.GeneralLinearGroup.absDet_eq_ideleNorm_det`: the function `absDet` on `GL_ι(𝔸)`, defined
  by the scaling of Haar measures, is `g ↦ |det g|`.
* `Matrix.GeneralLinearGroup.ideleNorm_det_mul_cpow`: `|det (g h)| ^ s = |det g| ^ s |det h| ^ s`
  for a complex exponent `s`.
* `Matrix.GeneralLinearGroup.ideleNorm_det_scalar_cpow`: `|det z| ^ s = |z| ^ (n s)` for an idele
  `z`, read as a scalar matrix of size `n`.
* `Matrix.GeneralLinearGroup.ideleNorm_det_inverseTranspose_cpow`:
  `|det ᵗg⁻¹| ^ s = |det g| ^ (-s)`.
* `Matrix.GeneralLinearGroup.continuous_ideleNorm_det_cpow`: `|det g| ^ s` is continuous in `g`.
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal MatrixGroups

namespace Matrix.GeneralLinearGroup

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- **The product formula for `GL_ι(K)`**: the determinant of a rational matrix has idele norm
`1`. -/
theorem ideleNorm_det_map (Y : GL ι K) :
    ideleNorm (det (map (algebraMap K 𝔸[K]) Y)) = 1 := by
  rw [det_map_eq_unitEmbedding, ideleNorm_unitEmbedding]

/-- On `GL_ι(𝔸)` the factor by which `det g` scales Haar measures of `𝔸` is its idele norm. -/
theorem absDet_eq_ideleNorm_det (g : GL ι 𝔸[K]) : absDet g = ideleNorm (det g) := by
  rw [absDet_apply, distribHaarChar_adeleRing]

/-- **The product formula for `GL_ι(K)`**, for `absDet`: a rational matrix has `|det γ| = 1`. -/
@[simp]
theorem absDet_map_algebraMap (γ : GL ι K) : absDet (map (algebraMap K 𝔸[K]) γ) = 1 := by
  rw [absDet_eq_ideleNorm_det, ideleNorm_det_map, Units.val_one]

/-- The function `g ↦ |det g| ^ s` is continuous on `GL_ι(𝔸)`, for every complex `s`. -/
theorem continuous_ideleNorm_det_cpow (s : ℂ) :
    Continuous fun g : GL ι 𝔸[K] ↦ (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s :=
  (Complex.continuous_ofReal.comp
    (continuous_coe_ideleNorm.comp GeneralLinearGroup.continuous_det)).cpow continuous_const
      fun _ ↦ Complex.ofReal_mem_slitPlane.2 (coe_ideleNorm_pos _)

/-- The factor `|det (g h)| ^ s` is multiplicative. -/
theorem ideleNorm_det_mul_cpow (g h : GL ι 𝔸[K]) (s : ℂ) :
    (((ideleNorm (det (g * h)) : ℝ≥0) : ℝ) : ℂ) ^ s =
      (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s * (((ideleNorm (det h) : ℝ≥0) : ℝ) : ℂ) ^ s := by
  rw [map_mul, map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (NNReal.coe_nonneg _)]

/-- For the scalar matrix of an idele `z`, `|det z| ^ s = |z| ^ (n s)` with `n = #ι`. -/
theorem ideleNorm_det_scalar_cpow (z : IdeleGroup (𝓞 K) K) (s : ℂ) :
    (((ideleNorm (det (scalar ι z)) : ℝ≥0) : ℝ) : ℂ) ^ s =
      (((ideleNorm z : ℝ≥0) : ℝ) : ℂ) ^ (Fintype.card ι * s) := by
  rw [det_scalar, map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow, Complex.ofReal_pow,
    TauCeti.ofReal_pow_cpow (NNReal.coe_nonneg _)]

/-- For the inverse transpose, `|det ᵗg⁻¹| ^ s = |det g| ^ (-s)`. -/
theorem ideleNorm_det_inverseTranspose_cpow (g : GL ι 𝔸[K]) (s : ℂ) :
    (((ideleNorm (det (inverseTranspose g)) : ℝ≥0) : ℝ) : ℂ) ^ s =
      (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ (-s) := by
  rw [det_inverseTranspose, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (NNReal.coe_nonneg _), ← Complex.cpow_neg]

/-- The complex power `|det g| ^ s` is continuous in `g ∈ GL_ι(𝔸)`. -/
theorem continuous_ideleNorm_det_cpow (s : ℂ) :
    Continuous fun g : GL ι 𝔸[K] ↦ (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s :=
  (Complex.continuous_ofReal.comp (continuous_coe_ideleNorm.comp
    Matrix.GeneralLinearGroup.continuous_det)).cpow continuous_const fun _ ↦
      Complex.ofReal_mem_slitPlane.2 (coe_ideleNorm_pos _)

end Matrix.GeneralLinearGroup
