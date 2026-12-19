/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage

/-! # Diagonal normalization of native projective root images

The landed diagonal conjugation law rescales a root parameter by the unit ratio at its two
indices. Its inverse rescales back, so the entire projective root image is normalized.
-/

public section
open Matrix
open scoped Pointwise
namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {i j : n}

/-- Diagonal conjugation fixes the native projective root image over every commutative ring. -/
theorem transvection_projectiveImage_conj_diagonal (hij : i ≠ j) (t : n → Rˣ) :
    MulAut.conj (ProjGenLinGroup.mk (GeneralLinearGroup.diagonal t)) •
        (transvectionHom (A := R) hij).projectiveImage =
      (transvectionHom (A := R) hij).projectiveImage := by
  rw [← MonoidHom.projectiveImage_conj]
  ext x
  simp only [MonoidHom.mem_projectiveImage, MonoidHom.comp_apply, transvectionHom_apply]
  change (∃ a : Multiplicative R, ProjGenLinGroup.mk
    (GeneralLinearGroup.diagonal t * transvectionUnit hij a.toAdd *
      (GeneralLinearGroup.diagonal t)⁻¹) = x) ↔
    ∃ a : Multiplicative R, ProjGenLinGroup.mk (transvectionUnit hij a.toAdd) = x
  simp only [diagGL_mul_transvectionUnit_mul_inv]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨Multiplicative.ofAdd ((t i : R) * a.toAdd * ((t j)⁻¹ : Rˣ)), ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨Multiplicative.ofAdd (((t i)⁻¹ : Rˣ) * a.toAdd * (t j : R)), ?_⟩
    change ProjGenLinGroup.mk (transvectionUnit hij
      ((t i : R) * (((t i)⁻¹ : Rˣ) * a.toAdd * (t j : R)) * ((t j)⁻¹ : Rˣ))) = x
    have harg : (t i : R) * (((t i)⁻¹ : Rˣ) * a.toAdd * (t j : R)) *
        ((t j)⁻¹ : Rˣ) = a.toAdd := by
      simp [mul_assoc]
    rw [harg]
    exact ha

/-- The native diagonal class belongs to the normalizer of each projective root image. -/
theorem diagonal_mem_normalizer_transvection_projectiveImage (hij : i ≠ j) (t : n → Rˣ) :
    ProjGenLinGroup.mk (GeneralLinearGroup.diagonal t) ∈
      Subgroup.normalizer ((transvectionHom (A := R) hij).projectiveImage :
        Set (ProjGenLinGroup n R)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  let e := MulAut.conj (ProjGenLinGroup.mk (GeneralLinearGroup.diagonal t))
  change x ∈ (transvectionHom (A := R) hij).projectiveImage ↔
    e x ∈ (transvectionHom (A := R) hij).projectiveImage
  have h : e x ∈ e • (transvectionHom (A := R) hij).projectiveImage ↔
      x ∈ (transvectionHom (A := R) hij).projectiveImage := by
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact e.injective hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [transvection_projectiveImage_conj_diagonal] at h
  exact h.symm

end TauCeti
