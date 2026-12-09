/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Matrix.LDL

/-!
# Similitudes of positive definite forms

Let `𝕜` be `ℝ` or `ℂ` and `A` a positive definite matrix over `𝕜`. A *similitude* of `A` with
multiplier `c` is a matrix `Y` with `Yᴴ A Y = c A`.

* An isometry (`c = 1`) is conjugate to a unitary matrix: if `Pᴴ A P = 1`, then `P⁻¹ Y P` is
  unitary.
* Every eigenvalue `r` of a similitude has `r * star r = c`: evaluate the form on an eigenvector.

## Main results

* `Matrix.conjTranspose_mul_mul_mul_eq_of_commute`: if `Y` commutes with `J`, then
  `Yᴴ B Y J = Yᴴ (B J) Y`, so a similitude of `B` commuting with `J` is one of `B J`.
* `Matrix.PosDef.exists_conj_mem_unitaryGroup`: an isometry of a positive definite form is
  conjugate to a unitary matrix.
* `Matrix.PosDef.mul_star_eq_of_mem_roots`: the eigenvalues `r` of a similitude of a positive
  definite form with multiplier `c` have `r * star r = c`.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (the proofs of
  `New.Variety.IsSignedFrameFor.similitude_and_root_norm` and
  `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`); Apache 2.0, descended from
  https://github.com/lsernau/grh-lean.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n]

/-- If `Y` commutes with `J`, then `Yᴴ B Y J = Yᴴ (B J) Y`. In particular a similitude `Y` of `B`
that commutes with `J` is a similitude of `B J` with the same multiplier. -/
theorem conjTranspose_mul_mul_mul_eq_of_commute {α : Type*} [Semiring α] [StarRing α]
    {Y J : Matrix n n α} (h : Commute Y J) (B : Matrix n n α) :
    Yᴴ * B * Y * J = Yᴴ * (B * J) * Y := by
  simp only [Matrix.mul_assoc, h.eq]

namespace PosDef

variable [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] {A Y : Matrix n n 𝕜}

/-- **An isometry of a positive definite form is conjugate to a unitary matrix**: if `A` is
positive definite and `Yᴴ A Y = A`, then `u⁻¹ Y u` is unitary for some `u ∈ GL_n(𝕜)`. -/
theorem exists_conj_mem_unitaryGroup (hA : A.PosDef) (hY : Yᴴ * A * Y = A) :
    ∃ u : GL n 𝕜, (↑u⁻¹ : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜 := by
  let : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  obtain ⟨P, -, hP⟩ := hA.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one
  -- the order brings its own decidable equality, which gives the same identity matrix
  replace hP : Pᴴ * A * P = 1 := by convert hP
  -- `P` is invertible with inverse `Pᴴ A`, and `P⁻¹ Y P` is unitary
  have hP' : P * (Pᴴ * A) = 1 := mul_eq_one_comm.1 hP
  let u : GL n 𝕜 := ⟨P, Pᴴ * A, hP', hP⟩
  have hu : (u : Matrix n n 𝕜) = P := rfl
  have hu' : (↑u⁻¹ : Matrix n n 𝕜) = Pᴴ * A := rfl
  refine ⟨u, ?_⟩
  rw [mem_unitaryGroup_iff', hu, hu', star_eq_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.1.eq]
  calc Pᴴ * (Yᴴ * (A * P)) * (Pᴴ * A * Y * P)
      = Pᴴ * Yᴴ * A * (P * (Pᴴ * A)) * Y * P := by simp only [Matrix.mul_assoc]
    _ = Pᴴ * (Yᴴ * A * Y) * P := by rw [hP', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hY, hP]

/-- **Eigenvalues of a similitude of a positive definite form**: if `A` is positive definite and
`Yᴴ A Y = c A` for a scalar `c`, then every root `r` of the characteristic polynomial of `Y` has
`r * star r = c`. -/
theorem mul_star_eq_of_mem_roots (hA : A.PosDef) {c : 𝕜} (hY : Yᴴ * A * Y = c • A) {r : 𝕜}
    (hr : r ∈ Y.charpoly.roots) : r * star r = c := by
  -- evaluate the form on an eigenvector `u` for `r`
  obtain ⟨u, hu0, hu⟩ : ∃ u : n → 𝕜, u ≠ 0 ∧ Y *ᵥ u = r • u := by
    have hroot : Y.charpoly.IsRoot r := Polynomial.isRoot_of_mem_roots hr
    rw [← charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
    exact hroot.exists_hasEigenvector.imp fun u hu ↦ ⟨hu.2, by simpa using hu.apply_eq_smul⟩
  have hq := (hA.dotProduct_mulVec_pos hu0).ne'
  refine mul_right_cancel₀ hq ?_
  calc r * star r * (star u ⬝ᵥ A *ᵥ u)
      = star (Y *ᵥ u) ⬝ᵥ A *ᵥ (Y *ᵥ u) := by
        rw [hu]
        simp [mulVec_smul, smul_dotProduct, dotProduct_smul]
        ring
    _ = star u ⬝ᵥ (Yᴴ * A * Y) *ᵥ u := by
        rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = c * (star u ⬝ᵥ A *ᵥ u) := by rw [hY, smul_mulVec, dotProduct_smul, smul_eq_mul]

end PosDef

end Matrix
