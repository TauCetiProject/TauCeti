/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal sums of Euclidean linear isometries

Two linear isometries `ψ₁ : 𝕜ᵐ → W` and `ψ₂ : 𝕜ⁿ → W` with orthogonal ranges combine to the linear
isometry `𝕜ᵐ⁺ⁿ → W`, `(v, w) ↦ ψ₁ v + ψ₂ w` (`LinearIsometry.append`), where the coordinates of
`v` come first. On orthonormal families this is concatenation: the first `m` coordinate vectors go
to the family of `ψ₁` and the last `n` to the family of `ψ₂`.

## Main definitions

* `LinearIsometry.append`: the linear isometry `(v, w) ↦ ψ₁ v + ψ₂ w`.
-/

public section

noncomputable section

namespace LinearIsometry

open scoped InnerProductSpace

variable {𝕜 W : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] {m n : ℕ}
  (ψ₁ : EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] W) (ψ₂ : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] W)
  (h : ∀ v w, ⟪ψ₁ v, ψ₂ w⟫_𝕜 = 0)

/-- **The orthogonal sum of two Euclidean linear isometries** `ψ₁ : 𝕜ᵐ → W` and `ψ₂ : 𝕜ⁿ → W` with
orthogonal ranges: the linear isometry `𝕜ᵐ⁺ⁿ → W` sending `(v, w)` to `ψ₁ v + ψ₂ w`
(`LinearIsometry.append_toLp_append`). -/
def append : EuclideanSpace 𝕜 (Fin (m + n)) →ₗᵢ[𝕜] W where
  toFun v := ψ₁ (WithLp.toLp 2 fun i ↦ v (Fin.castAdd n i)) +
    ψ₂ (WithLp.toLp 2 fun i ↦ v (Fin.natAdd m i))
  map_add' v w := by
    rw [add_add_add_comm, ← map_add, ← map_add]
    -- The coordinates of a sum are the sums of the coordinates.
    rfl
  map_smul' c v := by
    rw [RingHom.id_apply, smul_add, ← map_smul, ← map_smul]
    -- The coordinates of a multiple are the multiples of the coordinates.
    rfl
  norm_map' v := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (h _ _), ← sq, ← sq, ψ₁.norm_map,
      ψ₂.norm_map, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add]

/-- The orthogonal sum sends `(v, w)` to `ψ₁ v + ψ₂ w`. -/
@[simp]
theorem append_toLp_append (v : Fin m → 𝕜) (w : Fin n → 𝕜) :
    ψ₁.append ψ₂ h (WithLp.toLp 2 (Fin.append v w)) =
      ψ₁ (WithLp.toLp 2 v) + ψ₂ (WithLp.toLp 2 w) := by
  simp [append]

/-- The orthogonal sum sends `v` to the sum of the images of its two blocks of coordinates. -/
theorem append_apply (v : EuclideanSpace 𝕜 (Fin (m + n))) :
    ψ₁.append ψ₂ h v = ψ₁ (WithLp.toLp 2 fun i ↦ v (Fin.castAdd n i)) +
      ψ₂ (WithLp.toLp 2 fun i ↦ v (Fin.natAdd m i)) :=
  (rfl)

/-- The orthogonal sum sends the first coordinate vectors to the images under `ψ₁`. -/
@[simp]
theorem append_single_castAdd (i : Fin m) :
    ψ₁.append ψ₂ h (EuclideanSpace.single (Fin.castAdd n i) 1) =
      ψ₁ (EuclideanSpace.single i 1) := by
  have h₁ : (WithLp.toLp 2 fun j ↦ (EuclideanSpace.single (Fin.castAdd n i) (1 : 𝕜))
      (Fin.castAdd n j) : EuclideanSpace 𝕜 (Fin m)) = EuclideanSpace.single i 1 := by
    ext j
    simp
  have h₂ : (WithLp.toLp 2 fun j ↦ (EuclideanSpace.single (Fin.castAdd n i) (1 : 𝕜))
      (Fin.natAdd m j) : EuclideanSpace 𝕜 (Fin n)) = 0 := by
    ext j
    simp [Fin.ext_iff, (i.isLt.trans_le (Nat.le_add_right m j)).ne']
  rw [append_apply, h₁, h₂, map_zero, add_zero]

/-- The orthogonal sum sends the last coordinate vectors to the images under `ψ₂`. -/
@[simp]
theorem append_single_natAdd (i : Fin n) :
    ψ₁.append ψ₂ h (EuclideanSpace.single (Fin.natAdd m i) 1) =
      ψ₂ (EuclideanSpace.single i 1) := by
  have h₁ : (WithLp.toLp 2 fun j ↦ (EuclideanSpace.single (Fin.natAdd m i) (1 : 𝕜))
      (Fin.castAdd n j) : EuclideanSpace 𝕜 (Fin m)) = 0 := by
    ext j
    simp [Fin.ext_iff, (j.isLt.trans_le (Nat.le_add_right m i)).ne]
  have h₂ : (WithLp.toLp 2 fun j ↦ (EuclideanSpace.single (Fin.natAdd m i) (1 : 𝕜))
      (Fin.natAdd m j) : EuclideanSpace 𝕜 (Fin n)) = EuclideanSpace.single i 1 := by
    ext j
    simp
  rw [append_apply, h₁, h₂, map_zero, zero_add]

end LinearIsometry
