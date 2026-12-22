/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Prod

/-!
# Orthogonal sums of linear isometries

Two linear isometries `ψ₁ : E → W` and `ψ₂ : F → W` with orthogonal ranges combine to the linear
isometry `E × F → W`, `(v, w) ↦ ψ₁ v + ψ₂ w`, on the `L²` product `WithLp 2 (E × F)`
(`LinearIsometry.coprod`).

For `E = 𝕜ᵐ` and `F = 𝕜ⁿ` this is a linear isometry `𝕜ᵐ⁺ⁿ → W` (`LinearIsometry.append`), where the
coordinates of `v` come first. On orthonormal families it is concatenation: the first `m`
coordinate vectors go to the family of `ψ₁` and the last `n` to the family of `ψ₂`.

## Main definitions

* `LinearIsometry.coprod`: the linear isometry `(v, w) ↦ ψ₁ v + ψ₂ w` on `WithLp 2 (E × F)`.
* `LinearIsometry.append`: the same linear isometry on `𝕜ᵐ⁺ⁿ`, for `E = 𝕜ᵐ` and `F = 𝕜ⁿ`.
-/

public section

noncomputable section

open EuclideanSpace
open scoped InnerProductSpace

namespace LinearIsometry

variable {𝕜 W : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

section Coprod

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  (ψ₁ : E →ₗᵢ[𝕜] W) (ψ₂ : F →ₗᵢ[𝕜] W) (h : ∀ v w, ⟪ψ₁ v, ψ₂ w⟫_𝕜 = 0)

/-- **The orthogonal sum of two linear isometries** `ψ₁ : E → W` and `ψ₂ : F → W` with orthogonal
ranges: the linear isometry `(v, w) ↦ ψ₁ v + ψ₂ w` on the `L²` product `WithLp 2 (E × F)`
(`LinearIsometry.coprod_apply`). -/
def coprod : WithLp 2 (E × F) →ₗᵢ[𝕜] W where
  toLinearMap := ψ₁.toLinearMap.coprod ψ₂.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 𝕜 (E × F)).toLinearMap
  norm_map' x := by
    have hx := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (h x.fst x.snd)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simpa [sq] using hx

/-- The orthogonal sum sends `(v, w)` to `ψ₁ v + ψ₂ w`. -/
@[simp]
theorem coprod_apply (x : WithLp 2 (E × F)) : ψ₁.coprod ψ₂ h x = ψ₁ x.fst + ψ₂ x.snd :=
  (rfl)

end Coprod

section Append

variable {m n : ℕ} (ψ₁ : EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] W) (ψ₂ : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] W)
  (h : ∀ v w, ⟪ψ₁ v, ψ₂ w⟫_𝕜 = 0)

/-- **The orthogonal sum of two Euclidean linear isometries** `ψ₁ : 𝕜ᵐ → W` and `ψ₂ : 𝕜ⁿ → W` with
orthogonal ranges: the linear isometry `𝕜ᵐ⁺ⁿ → W` sending `(v, w)` to `ψ₁ v + ψ₂ w`
(`LinearIsometry.append_toLp_append`). It is `LinearIsometry.coprod` in the coordinates of
`𝕜ᵐ⁺ⁿ`. -/
def append : EuclideanSpace 𝕜 (Fin (m + n)) →ₗᵢ[𝕜] W :=
  (ψ₁.coprod ψ₂ h).comp finAddLinearIsometryEquivProd.toLinearIsometry

/-- The orthogonal sum sends `v` to the sum of the images of its two blocks of coordinates. -/
theorem append_apply (v : EuclideanSpace 𝕜 (Fin (m + n))) :
    ψ₁.append ψ₂ h v = ψ₁ (finAddEquivProd v).1 + ψ₂ (finAddEquivProd v).2 := by
  simp [append]

/-- The orthogonal sum sends `(v, w)` to `ψ₁ v + ψ₂ w`. -/
@[simp]
theorem append_toLp_append (v : Fin m → 𝕜) (w : Fin n → 𝕜) :
    ψ₁.append ψ₂ h (WithLp.toLp 2 (Fin.append v w)) =
      ψ₁ (WithLp.toLp 2 v) + ψ₂ (WithLp.toLp 2 w) := by
  rw [append_apply]
  congr 2 <;> ext i <;> simp

/-- The orthogonal sum sends the first coordinate vectors to the images under `ψ₁`. -/
@[simp]
theorem append_single_castAdd (i : Fin m) :
    ψ₁.append ψ₂ h (EuclideanSpace.single (Fin.castAdd n i) 1) =
      ψ₁ (EuclideanSpace.single i 1) := by
  have hi : finAddEquivProd (EuclideanSpace.single (Fin.castAdd n i) (1 : 𝕜)) =
      (EuclideanSpace.single i 1, 0) := by
    ext j <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  rw [append_apply, hi, map_zero, add_zero]

/-- The orthogonal sum sends the last coordinate vectors to the images under `ψ₂`. -/
@[simp]
theorem append_single_natAdd (i : Fin n) :
    ψ₁.append ψ₂ h (EuclideanSpace.single (Fin.natAdd m i) 1) =
      ψ₂ (EuclideanSpace.single i 1) := by
  have hi : finAddEquivProd (EuclideanSpace.single (Fin.natAdd m i) (1 : 𝕜)) =
      (0, EuclideanSpace.single i 1) := by
    ext j <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  rw [append_apply, hi, map_zero, zero_add]

end Append

end LinearIsometry
