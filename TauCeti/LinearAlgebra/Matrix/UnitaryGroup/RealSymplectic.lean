/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# Real matrices of determinant one in the unitary group of `c • J`, in rank two

Let `J = Matrix.J l ℂ` be the standard symplectic form on `l ⊕ l`, with `l` a singleton, and let
`c : ℂ`. A real `2 × 2` matrix `M` satisfies `Mᵀ J M = det M • J`, and for a real matrix
`Mᴴ = Mᵀ`. So a real matrix of determinant one, read over `ℂ`, preserves the sesquilinear form of
Gram matrix `c • J`. Conversely, for `c ≠ 0`, an element of `Matrix.unitaryGroupOf (c • J)` of
determinant one is a real matrix.

## Main statements

* `Matrix.SpecialLinearGroup.toGL_map_mem_unitaryGroupOf_smul_J`: a real matrix of determinant
  one on `l ⊕ l`, with `l` a singleton, lies in `Matrix.unitaryGroupOf (c • J l ℂ)`.
* `Matrix.exists_toGL_map_eq_of_mem_unitaryGroupOf_smul_J`: for `c ≠ 0`, an element of
  `Matrix.unitaryGroupOf (c • J l ℂ)` of determinant one is a real matrix of determinant one.
-/

public section

open Complex Matrix

namespace Matrix

variable {l : Type*} [Fintype l] [Unique l] [DecidableEq l]

/-- A real matrix of determinant one on `l ⊕ l`, for a singleton `l`, read over `ℂ`, lies in
the unitary group of the sesquilinear form of Gram matrix `c • J`, for every `c : ℂ`. -/
theorem SpecialLinearGroup.toGL_map_mem_unitaryGroupOf_smul_J (c : ℂ)
    (N : SpecialLinearGroup (l ⊕ l) ℝ) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℝ ℂ) N) ∈
      unitaryGroupOf (c • J l ℂ) := by
  -- For a real matrix `Nᴴ = Nᵀ`, and `Nᵀ J N = det N • J` in rank two.
  have hdet : ((N : Matrix (l ⊕ l) (l ⊕ l) ℝ).map (algebraMap ℝ ℂ)).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, N.det_coe, map_one]
  have hstar : star ((N : Matrix (l ⊕ l) (l ⊕ l) ℝ).map (algebraMap ℝ ℂ)) =
      ((N : Matrix (l ⊕ l) (l ⊕ l) ℝ).map (algebraMap ℝ ℂ))ᵀ := by
    ext i j
    simp
  simp only [mem_unitaryGroupOf_iff, SpecialLinearGroup.coe_GL_coe_matrix,
    SpecialLinearGroup.map_apply_coe, hstar, Matrix.mul_smul, Matrix.smul_mul]
  rw [transpose_mul_J_mul_eq_det_smul, hdet, one_smul]

/-- **An element of `unitaryGroupOf (c • J)` of determinant one is real**: for `c ≠ 0` and a
singleton `l`, such an element is the image of a real matrix of determinant one. -/
theorem exists_toGL_map_eq_of_mem_unitaryGroupOf_smul_J {c : ℂ} (hc : c ≠ 0)
    {h : GL (l ⊕ l) ℂ} (hh : h ∈ unitaryGroupOf (c • J l ℂ))
    (hdet : (h : Matrix (l ⊕ l) (l ⊕ l) ℂ).det = 1) :
    ∃ N : SpecialLinearGroup (l ⊕ l) ℝ,
      SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℝ ℂ) N) = h := by
  -- `h` preserves the sesquilinear form `hᴴ (c J) h = c J` and, since `det h = 1`, the bilinear
  -- form `hᵀ J h = J`, so `hᴴ = hᵀ` and every entry of `h` is real.
  set H : Matrix (l ⊕ l) (l ⊕ l) ℂ := (h : Matrix (l ⊕ l) (l ⊕ l) ℂ)
  have hJ : IsUnit (J l ℂ * H) :=
    ((isUnit_iff_isUnit_det _).mpr (isUnit_det_J l ℂ)).mul h.isUnit
  have hu : star H * (c • J l ℂ) * H = c • J l ℂ := mem_unitaryGroupOf_iff.mp hh
  have hs : Hᵀ * J l ℂ * H = J l ℂ := by rw [transpose_mul_J_mul_eq_det_smul, hdet, one_smul]
  have hst : star H = Hᵀ := by
    refine hJ.mul_left_inj.mp (smul_right_injective _ hc ?_)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at hu ⊢
    rw [hu, ← Matrix.mul_assoc, hs]
  have hreal : ∀ i j, ((H i j).re : ℂ) = H i j := fun i j => conj_eq_iff_re.mp <| by
    simpa [star_eq_conjTranspose] using congrFun (congrFun hst j) i
  have hH : (H.map re).map (algebraMap ℝ ℂ) = H := Matrix.ext fun i j => by simp [hreal]
  have hdet' := RingHom.map_det (algebraMap ℝ ℂ) (H.map re)
  rw [RingHom.mapMatrix_apply, hH, hdet, ← map_one (algebraMap ℝ ℂ)] at hdet'
  have hdetR : (H.map re).det = 1 := (algebraMap ℝ ℂ).injective hdet'
  refine ⟨SpecialLinearGroup.mk (H.map re) hdetR, Units.ext ?_⟩
  rw [SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.map_apply_coe,
    SpecialLinearGroup.coe_mk, hH]

end Matrix
