/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Determinants of linear isometries

The determinant of a product of linear isometries is the product of their determinants
(`LinearIsometryEquiv.det_toLinearEquiv_mul`).

On a free module of rank one, every endomorphism is multiplication by its determinant. So a linear
isometry of such a space is the identity when its determinant is `1`, and negation when its
determinant is `-1`. Over the reals, the determinant of a linear isometry of a one-dimensional
space has absolute value `1`, so these are the only two linear isometries.

## Main results

* `LinearIsometryEquiv.det_toLinearEquiv_mul`: the determinant is multiplicative on linear
  isometries.
* `LinearIsometryEquiv.eq_refl_of_det_eq_one`, `LinearIsometryEquiv.eq_neg_of_det_eq_neg_one`: on
  a free module of rank one, these are the linear isometries of determinant `1` and `-1`.
* `LinearIsometryEquiv.eq_refl_or_eq_neg`: the only linear isometries of a one-dimensional real
  normed space are the identity and negation.
* `OrthonormalBasis.det_equiv_refl`: the linear isometry carrying an orthonormal basis `b` to an
  orthonormal basis `c` has determinant `det_b c`.
-/

public section

namespace LinearIsometryEquiv

/-- The determinant of a product of linear isometries is the product of their determinants. -/
@[simp]
theorem det_toLinearEquiv_mul {R E : Type*} [CommRing R] [SeminormedAddCommGroup E] [Module R E]
    (e f : E ≃ₗᵢ[R] E) :
    LinearEquiv.det (e * f).toLinearEquiv =
      LinearEquiv.det e.toLinearEquiv * LinearEquiv.det f.toLinearEquiv := by
  rw [mul_def, toLinearEquiv_trans, LinearEquiv.det_trans]

section FinrankOne

variable {R E : Type*} [CommRing R] [SeminormedAddCommGroup E] [Module R E] [Module.Free R E]
  (hE : Module.finrank R E = 1) {e : E ≃ₗᵢ[R] E}
include hE

/-- A linear isometry of determinant `1` of a free module of rank one is the identity. -/
theorem eq_refl_of_det_eq_one (he : LinearMap.det e.toLinearMap = 1) : e = .refl R E :=
  ext fun x ↦ (LinearMap.apply_eq_det_smul_of_finrank_eq_one hE e.toLinearMap x).trans <| by
    rw [he, one_smul, coe_refl, id_eq]

/-- A linear isometry of determinant `-1` of a free module of rank one is negation. -/
theorem eq_neg_of_det_eq_neg_one (he : LinearMap.det e.toLinearMap = -1) : e = .neg R :=
  ext fun x ↦ (LinearMap.apply_eq_det_smul_of_finrank_eq_one hE e.toLinearMap x).trans <| by
    rw [he, neg_one_smul, coe_neg]

end FinrankOne

/-- The only linear isometries of a one-dimensional real normed space are the identity and
negation. -/
theorem eq_refl_or_eq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 1) (e : E ≃ₗᵢ[ℝ] E) : e = .refl ℝ E ∨ e = .neg ℝ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  -- `e` is multiplication by its determinant, which therefore has absolute value `1`.
  have h : ‖LinearMap.det e.toLinearMap • x‖ = ‖x‖ := by
    rw [← LinearMap.apply_eq_det_smul_of_finrank_eq_one hE]
    exact e.norm_map x
  rw [norm_smul, mul_eq_right₀ (norm_ne_zero_iff.mpr hx), Real.norm_eq_abs,
    abs_eq zero_le_one] at h
  exact h.imp (eq_refl_of_det_eq_one hE) (eq_neg_of_det_eq_neg_one hE)

/-- The determinant of a linear isometry of a finite-dimensional real inner product space has
absolute value `1`. -/
theorem abs_det_eq_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (H : V ≃ₗᵢ[ℝ] V) : |H.toLinearMap.det| = 1 := by
  have h := LinearMap.normDet_eq_norm_det H.toLinearMap
  have h1 : H.toLinearMap.normDet = 1 := H.toLinearIsometry.normDet_eq_one
  rw [h1] at h
  simpa [Real.norm_eq_abs] using h.symm

/-- An orientation-preserving linear isometry has determinant `1`. -/
theorem det_eq_one_of_pos_det {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (H : V ≃ₗᵢ[ℝ] V) (hpos : 0 < H.toLinearMap.det) :
    H.toLinearMap.det = 1 := by
  have h := abs_det_eq_one H
  rwa [abs_of_pos hpos] at h

/-- An orientation-reversing linear isometry has determinant `-1`. -/
theorem det_eq_neg_one_of_neg_det {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (H : V ≃ₗᵢ[ℝ] V) (hneg : H.toLinearMap.det < 0) :
    H.toLinearMap.det = -1 := by
  have h := abs_det_eq_one H
  rw [abs_of_neg hneg] at h
  linarith

end LinearIsometryEquiv

namespace OrthonormalBasis

/-- The linear isometry carrying an orthonormal basis `b` to an orthonormal basis `c` with the same
index type has determinant `det_b c`. -/
@[simp]
theorem det_equiv_refl {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b c : OrthonormalBasis ι 𝕜 E) :
    LinearMap.det (b.equiv c (Equiv.refl ι)).toLinearIsometry.toLinearMap = b.toBasis.det c := by
  rw [← c.coe_toBasis, ← Module.Basis.det_basis]
  exact congrArg LinearMap.det (b.toBasis.ext fun i ↦ by
    simpa using (b.toBasis.equiv_apply i c.toBasis (Equiv.refl ι)).symm)

end OrthonormalBasis
