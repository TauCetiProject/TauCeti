/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Positivity

/-!
# Complex planes in the real quaternions

For each real `t`, the quaternion `uₜ = i + t j` has square `−(1 + t²)`. Its normalization
defines an embedding of `ℂ` in the quaternions with range `ℝ + ℝuₜ`. The slope of the
imaginary part recovers `t` from the plane. These planes are the arrow images in the
real–quaternion subspace problem.

## Reference

V. Dlab and C. M. Ringel, *Real subspaces of a quaternion vector space*, §1 and Lemma 3.
-/

public section

open scoped Quaternion

namespace TauCeti.Quaternion

open _root_.Quaternion

/-- The pure quaternion `i + t j` generating the complex plane of slope `t`. -/
def complexPlaneGenerator (t : ℝ) : ℍ[ℝ] := ⟨0, 1, t, 0⟩

@[simp] theorem re_complexPlaneGenerator (t : ℝ) :
    (complexPlaneGenerator t).re = 0 := (rfl)

@[simp] theorem imI_complexPlaneGenerator (t : ℝ) :
    (complexPlaneGenerator t).imI = 1 := (rfl)

@[simp] theorem imJ_complexPlaneGenerator (t : ℝ) :
    (complexPlaneGenerator t).imJ = t := (rfl)

@[simp] theorem imK_complexPlaneGenerator (t : ℝ) :
    (complexPlaneGenerator t).imK = 0 := (rfl)

/-- The square of `i + t j` is the negative of its squared norm. -/
@[simp]
theorem complexPlaneGenerator_sq (t : ℝ) :
    complexPlaneGenerator t ^ 2 = -((1 + t ^ 2 : ℝ) : ℍ[ℝ]) := by
  simpa [normSq_def'] using sq_eq_neg_normSq.mpr (re_complexPlaneGenerator t)

/-- The embedding of `ℂ` that sends `I` to `(i + t j) / √(1 + t²)`. -/
noncomputable def complexPlaneEmbedding (t : ℝ) : ℂ →ₐ[ℝ] ℍ[ℝ] :=
  Complex.lift ⟨(Real.sqrt (1 + t ^ 2))⁻¹ • complexPlaneGenerator t, by
    have h : 0 < 1 + t ^ 2 := by positivity
    rw [← sq, smul_pow, inv_pow, Real.sq_sqrt h.le, complexPlaneGenerator_sq]
    rw [smul_neg, smul_coe, inv_mul_cancel₀ h.ne', coe_one]⟩

theorem complexPlaneEmbedding_apply (t : ℝ) (z : ℂ) :
    complexPlaneEmbedding t z =
      (z.re : ℍ[ℝ]) + (z.im / Real.sqrt (1 + t ^ 2)) • complexPlaneGenerator t := by
  simp only [complexPlaneEmbedding, Complex.lift_apply, Complex.liftAux_apply,
    algebraMap_def, smul_smul, div_eq_mul_inv]

@[simp] theorem complexPlaneEmbedding_I (t : ℝ) :
    complexPlaneEmbedding t Complex.I = (Real.sqrt (1 + t ^ 2))⁻¹ • complexPlaneGenerator t := by
  rw [complexPlaneEmbedding_apply, Complex.I_re, Complex.I_im, one_div, coe_zero, zero_add]

/-- The complex plane of slope `t` has real dimension two. -/
@[simp]
theorem finrank_range_complexPlaneEmbedding (t : ℝ) :
    Module.finrank ℝ (complexPlaneEmbedding t).range = 2 := by
  let e := AlgEquiv.ofInjective (complexPlaneEmbedding t) (complexPlaneEmbedding t).injective
  rw [← e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]

/-- The image of the embedding consists of the real linear combinations of `1` and `i + t j`. -/
theorem mem_complexPlaneEmbedding_range_iff {t : ℝ} {q : ℍ[ℝ]} :
    q ∈ (complexPlaneEmbedding t).range ↔
      ∃ a b : ℝ, (a : ℍ[ℝ]) + b • complexPlaneGenerator t = q := by
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.re, z.im / Real.sqrt (1 + t ^ 2), (complexPlaneEmbedding_apply t z).symm⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨⟨a, b * Real.sqrt (1 + t ^ 2)⟩, ?_⟩
    rw [complexPlaneEmbedding_apply]
    dsimp only
    rw [mul_div_cancel_right₀ _ (by positivity)]

/-- The coordinates of a real linear combination of `1` and `i + t j`. -/
theorem coe_add_smul_complexPlaneGenerator (a b t : ℝ) :
    (a : ℍ[ℝ]) + b • complexPlaneGenerator t = ⟨a, b, b * t, 0⟩ := by
  ext <;> simp

@[simp] theorem re_complexPlaneEmbedding (t : ℝ) (z : ℂ) :
    (complexPlaneEmbedding t z).re = z.re := by
  simp only [complexPlaneEmbedding_apply, coe_add_smul_complexPlaneGenerator]

@[simp] theorem imI_complexPlaneEmbedding (t : ℝ) (z : ℂ) :
    (complexPlaneEmbedding t z).imI = z.im / Real.sqrt (1 + t ^ 2) := by
  simp only [complexPlaneEmbedding_apply, coe_add_smul_complexPlaneGenerator]

@[simp] theorem imJ_complexPlaneEmbedding (t : ℝ) (z : ℂ) :
    (complexPlaneEmbedding t z).imJ = z.im / Real.sqrt (1 + t ^ 2) * t := by
  simp only [complexPlaneEmbedding_apply, coe_add_smul_complexPlaneGenerator]

@[simp] theorem imK_complexPlaneEmbedding (t : ℝ) (z : ℂ) :
    (complexPlaneEmbedding t z).imK = 0 := by
  simp only [complexPlaneEmbedding_apply, coe_add_smul_complexPlaneGenerator]

/-- A quaternion belongs to the plane of slope `t` exactly when its imaginary coordinates are
proportional to `(1, t, 0)`. -/
@[simp high]
theorem mem_complexPlaneEmbedding_range_iff_coordinates {t : ℝ} {q : ℍ[ℝ]} :
    q ∈ (complexPlaneEmbedding t).range ↔ q.imK = 0 ∧ q.imJ = q.imI * t := by
  rw [mem_complexPlaneEmbedding_range_iff]
  simp only [coe_add_smul_complexPlaneGenerator]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hk, hj⟩
    exact ⟨q.re, q.imI, _root_.Quaternion.ext _ _ rfl rfl hj.symm hk.symm⟩

/-- Containment of two of these complex planes forces their slopes to coincide. -/
@[simp]
theorem complexPlaneEmbedding_range_le_iff {t s : ℝ} :
    (complexPlaneEmbedding t).range ≤ (complexPlaneEmbedding s).range ↔ t = s := by
  constructor
  · intro h
    have ht : complexPlaneGenerator t ∈ (complexPlaneEmbedding t).range := by simp
    simpa using (mem_complexPlaneEmbedding_range_iff_coordinates.1 (h ht)).2
  · rintro rfl
    exact le_rfl

end TauCeti.Quaternion
