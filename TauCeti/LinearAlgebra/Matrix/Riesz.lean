/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Riesz representation for a coordinate sesquilinear form

For a square matrix `J : Matrix n n R` over a commutative `StarRing R`, the sesquilinear form
`⟨x, y⟩_J = star x ⬝ᵥ J *ᵥ y` is conjugate-linear in its first argument. The **Riesz vector** of an
`R`-linear functional `L : (n → R) →ₗ[R] R` is
`Matrix.rieszVector J L = J⁻¹ *ᵥ fun i ↦ star (L (Pi.single i 1))`.

When `J` is invertible (`IsUnit J.det`), `rieszVector J L` is the unique vector `v` with
`star x ⬝ᵥ J *ᵥ v = star (L x)` for all `x` (`Matrix.star_dotProduct_mulVec_rieszVector`,
`Matrix.rieszVector_eq_iff_forall_star_dotProduct_mulVec`); when `J` is also Hermitian, it is the
unique `v` with `star v ⬝ᵥ J *ᵥ x = L x` (`Matrix.IsHermitian.star_rieszVector_dotProduct_mulVec`,
`Matrix.IsHermitian.rieszVector_eq_iff_forall_star_dotProduct_mulVec`). Any map preserving
`⟨·, ·⟩_J` transports Riesz vectors (`Matrix.rieszVector_eq_of_isometry`,
`Matrix.rieszVector_eq_smul_of_isometry`).
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The **Riesz vector** `J⁻¹ *ᵥ fun i ↦ star (L (Pi.single i 1))` of `L : (n → R) →ₗ[R] R` for
the form `⟨x, y⟩_J = star x ⬝ᵥ J *ᵥ y`. For invertible `J` it is the unique `v` with
`star x ⬝ᵥ J *ᵥ v = star (L x)` for all `x`, and for invertible Hermitian `J` it satisfies
`star v ⬝ᵥ J *ᵥ x = L x`. -/
noncomputable def rieszVector (J : Matrix n n R) (L : (n → R) →ₗ[R] R) : n → R :=
  J⁻¹ *ᵥ fun i ↦ star (L (Pi.single i 1))

/-- Definitional formula for `Matrix.rieszVector`. -/
theorem rieszVector_def (J : Matrix n n R) (L : (n → R) →ₗ[R] R) :
    rieszVector J L = J⁻¹ *ᵥ fun i ↦ star (L (Pi.single i 1)) :=
  (rfl)

/-- The Riesz vector of the zero functional is zero. -/
@[simp]
theorem rieszVector_zero (J : Matrix n n R) : rieszVector J 0 = 0 := by
  rw [rieszVector_def]; simp only [LinearMap.zero_apply, star_zero]; exact mulVec_zero _

/-- The Riesz vector is additive in the linear functional. -/
@[simp]
theorem rieszVector_add (J : Matrix n n R) (L₁ L₂ : (n → R) →ₗ[R] R) :
    rieszVector J (L₁ + L₂) = rieszVector J L₁ + rieszVector J L₂ := by
  rw [rieszVector_def, rieszVector_def, rieszVector_def, ← mulVec_add]; congr 1; ext i; simp

/-- The Riesz vector is conjugate-linear in the linear functional. -/
@[simp]
theorem rieszVector_smul (J : Matrix n n R) (c : R) (L : (n → R) →ₗ[R] R) :
    rieszVector J (c • L) = star c • rieszVector J L := by
  rw [rieszVector_def, rieszVector_def, ← mulVec_smul]; congr 1; ext i; simp

/-- For `J = 1`, the `i`-th coordinate of the Riesz vector is `star (L (Pi.single i 1))`. -/
@[simp]
theorem rieszVector_one (L : (n → R) →ₗ[R] R) :
    rieszVector 1 L = fun i ↦ star (L (Pi.single i 1)) := by simp [rieszVector_def]

variable {J : Matrix n n R} {L : (n → R) →ₗ[R] R}

/-- **Right-slot Riesz representation**: for invertible `J`,
`star x ⬝ᵥ J *ᵥ rieszVector J L = star (L x)` for every `x : n → R`. -/
theorem star_dotProduct_mulVec_rieszVector (hJ : IsUnit J.det) (L : (n → R) →ₗ[R] R) (x : n → R) :
    star x ⬝ᵥ J *ᵥ rieszVector J L = star (L x) := by
  calc star x ⬝ᵥ J *ᵥ rieszVector J L
      = star x ⬝ᵥ fun i ↦ star (L (Pi.single i 1)) := by
        rw [rieszVector_def, mulVec_mulVec, mul_nonsing_inv _ hJ, one_mulVec]
    _ = star (∑ i, x i * L (Pi.single i 1)) := by simp [dotProduct, star_sum]
    _ = star (L x) := by
        conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
        simp only [map_smul, smul_eq_mul]

/-- For invertible `J`, `rieszVector J L` is the unique vector `v` satisfying
`star x ⬝ᵥ J *ᵥ v = star (L x)` for all `x : n → R`. -/
theorem rieszVector_eq_iff_forall_star_dotProduct_mulVec (hJ : IsUnit J.det) {v : n → R} :
    rieszVector J L = v ↔ ∀ x, star x ⬝ᵥ J *ᵥ v = star (L x) := by
  refine ⟨fun h x ↦ h ▸ star_dotProduct_mulVec_rieszVector hJ L x, fun h ↦ ?_⟩
  have hJv : J *ᵥ v = fun i ↦ star (L (Pi.single i 1)) := by
    ext i; simpa [dotProduct, Pi.single_apply, apply_ite star] using h (Pi.single i 1)
  rw [rieszVector_def, ← hJv, mulVec_mulVec, nonsing_inv_mul _ hJ, one_mulVec]

/-- **Left-slot Riesz representation**: for invertible Hermitian `J`,
`star (rieszVector J L) ⬝ᵥ J *ᵥ x = L x` for every `x : n → R`. -/
theorem IsHermitian.star_rieszVector_dotProduct_mulVec (hJ : J.IsHermitian) (hdet : IsUnit J.det)
    (L : (n → R) →ₗ[R] R) (x : n → R) :
    star (rieszVector J L) ⬝ᵥ J *ᵥ x = L x := by
  rw [← hJ.star_dotProduct_mulVec_comm, star_dotProduct_mulVec_rieszVector hdet, star_star]

/-- For invertible Hermitian `J`, `rieszVector J L` is the unique vector `v` satisfying
`star v ⬝ᵥ J *ᵥ x = L x` for all `x : n → R`. -/
theorem IsHermitian.rieszVector_eq_iff_forall_star_dotProduct_mulVec (hJ : J.IsHermitian)
    (hdet : IsUnit J.det) {v : n → R} :
    rieszVector J L = v ↔ ∀ x, star v ⬝ᵥ J *ᵥ x = L x := by
  rw [Matrix.rieszVector_eq_iff_forall_star_dotProduct_mulVec hdet]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← hJ.star_dotProduct_mulVec_comm, h x, star_star]
  · rw [← star_star (star x ⬝ᵥ J *ᵥ v), hJ.star_dotProduct_mulVec_comm, h x]

private theorem surjective_of_isometry (hJ : IsUnit J.det) {T : (n → R) → (n → R)}
    (hiso : ∀ u v, star (T u) ⬝ᵥ J *ᵥ T v = star u ⬝ᵥ J *ᵥ v) : Function.Surjective T := by
  let M : Matrix n n R := of fun i j ↦ T (Pi.single j 1) i
  have hM : ∀ v, (Mᴴ * J) *ᵥ T v = J *ᵥ v := fun v ↦ by
    ext i; rw [← mulVec_mulVec]
    simpa [M, dotProduct, mulVec, Pi.single_apply, apply_ite star] using hiso (Pi.single i 1) v
  have hMJM : Mᴴ * J * M = J := by
    ext i j; rw [Matrix.mul_apply]
    simpa [M, mulVec, dotProduct, Pi.single_apply] using congrFun (hM (Pi.single j 1)) i
  have hdetM : IsUnit M.det ∧ IsUnit Mᴴ.det := by
    have h1 : Mᴴ.det * M.det = 1 := hJ.mul_left_cancel <| by
      simpa [det_mul, mul_assoc, mul_left_comm, mul_comm] using congrArg det hMJM
    exact ⟨isUnit_iff_exists_inv'.mpr ⟨Mᴴ.det, h1⟩, isUnit_iff_exists_inv.mpr ⟨M.det, h1⟩⟩
  have hMJ : IsUnit (Mᴴ * J).det := by rw [det_mul]; exact hdetM.2.mul hJ
  have hT : ∀ v, T v = M *ᵥ v := fun v ↦ by
    have h : (Mᴴ * J) *ᵥ T v = (Mᴴ * J) *ᵥ (M *ᵥ v) := by rw [hM, mulVec_mulVec, hMJM]
    simpa [mulVec_mulVec, nonsing_inv_mul _ hMJ, nonsing_inv_mul_cancel_left _ _ hMJ] using
      congrArg ((Mᴴ * J)⁻¹ *ᵥ ·) h
  intro ζ; exact ⟨M⁻¹ *ᵥ ζ, by rw [hT, mulVec_mulVec, mul_nonsing_inv _ hdetM.1, one_mulVec]⟩

/-- **Equivariance of the Riesz vector under a form-preserving map**: if `J` is invertible,
`T : (n → R) → (n → R)` preserves `⟨u, v⟩_J = star u ⬝ᵥ J *ᵥ v`, and `L' (T x) = L x` for all
`x`, then `rieszVector J L' = T (rieszVector J L)`. -/
theorem rieszVector_eq_of_isometry (hJ : IsUnit J.det) {L L' : (n → R) →ₗ[R] R}
    {T : (n → R) → (n → R)} (hiso : ∀ u v, star (T u) ⬝ᵥ J *ᵥ T v = star u ⬝ᵥ J *ᵥ v)
    (hL : ∀ x, L' (T x) = L x) :
    rieszVector J L' = T (rieszVector J L) := by
  refine (rieszVector_eq_iff_forall_star_dotProduct_mulVec hJ).mpr fun ζ ↦ ?_
  obtain ⟨u, rfl⟩ := surjective_of_isometry hJ hiso ζ
  rw [hiso, star_dotProduct_mulVec_rieszVector hJ, hL]

/-- **Equivariance of the Riesz vector under a unitary scalar twist**: if `J` is invertible,
`star c * c = 1`, `T : (n → R) → (n → R)` preserves `⟨u, v⟩_J`, and `L' (c • T x) = L x` for all
`x`, then `rieszVector J L' = c • T (rieszVector J L)`. -/
theorem rieszVector_eq_smul_of_isometry (hJ : IsUnit J.det) {L L' : (n → R) →ₗ[R] R}
    {c : R} (hc : star c * c = 1) {T : (n → R) → (n → R)}
    (hiso : ∀ u v, star (T u) ⬝ᵥ J *ᵥ T v = star u ⬝ᵥ J *ᵥ v)
    (hL : ∀ x, L' (c • T x) = L x) :
    rieszVector J L' = c • T (rieszVector J L) := by
  refine rieszVector_eq_of_isometry hJ (T := fun x ↦ c • T x) (fun u v ↦ ?_) hL
  have hsc : star (c • T u) = star c • star (T u) := by ext i; simp
  rw [hsc, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    smul_eq_mul, hc, one_mul, hiso]

end Matrix
