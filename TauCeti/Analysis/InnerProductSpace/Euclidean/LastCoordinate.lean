/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Splitting off the last coordinate of Euclidean space

Appending a scalar `a` as the last coordinate to a vector `x` of `𝕜ⁿ` identifies the `L²`
product `𝕜 × 𝕜ⁿ` isometrically with `𝕜ⁿ⁺¹`, the last coordinate first. This is `Fin.snocEquiv`
read in Euclidean coordinates. Through its inverse, a hypersurface of `𝕜ⁿ⁺¹` given as the graph
of a function of the first `n` coordinates becomes a graph over the second factor, which is the
form in which boundary charts of domains are modelled on `WithLp 2 (ℝ × E)`.

## Main declarations

* `EuclideanSpace.snocLinearIsometryEquiv`: the linear isometry `𝕜 × 𝕜ⁿ ≃ 𝕜ⁿ⁺¹`,
  `(a, x) ↦ (x₀, …, xₙ₋₁, a)`.
* `EuclideanSpace.snocLinearIsometryEquiv_apply_last`,
  `EuclideanSpace.snocLinearIsometryEquiv_apply_castSucc`: its coordinates.
* `EuclideanSpace.inner_single_last_snocLinearIsometryEquiv`: its inner product with the last
  basis vector.
* `EuclideanSpace.snocLinearIsometryEquiv_symm_apply_fst`,
  `EuclideanSpace.snocLinearIsometryEquiv_symm_apply_snd`: the two components of its inverse.
* `LinearIsometryEquiv.normalCoordinates`: split off the last coordinate and express the
  remaining coordinates in a given normed space.
-/

public section

noncomputable section

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The linear isometry of the `L²` product `𝕜 × 𝕜ⁿ` onto `𝕜ⁿ⁺¹` that appends the first
component as the last coordinate: `(a, x) ↦ (x₀, …, xₙ₋₁, a)`. This is `Fin.snocEquiv` read in
Euclidean coordinates. -/
def snocLinearIsometryEquiv (n : ℕ) :
    WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n)) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)) where
  toFun w := WithLp.toLp 2 (Fin.snoc (α := fun _ => 𝕜) (fun i => w.snd i) w.fst)
  invFun z := WithLp.toLp 2 (z (Fin.last n), WithLp.toLp 2 fun i => z i.castSucc)
  map_add' _ _ := by
    ext i
    induction i using Fin.lastCases <;> simp
  map_smul' _ _ := by
    ext i
    induction i using Fin.lastCases <;> simp
  left_inv w := by
    obtain ⟨a, b⟩ := w
    simp
  right_inv z := by
    ext i
    induction i using Fin.lastCases <;> simp
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
      add_comm]

variable {n : ℕ}

/-- The last coordinate of `EuclideanSpace.snocLinearIsometryEquiv n w` is the first component
of `w`. -/
@[simp]
theorem snocLinearIsometryEquiv_apply_last (w : WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n))) :
    snocLinearIsometryEquiv n w (Fin.last n) = w.fst := by
  simp [snocLinearIsometryEquiv]

/-- The first `n` coordinates of `EuclideanSpace.snocLinearIsometryEquiv n w` are those of the
second component of `w`. -/
@[simp]
theorem snocLinearIsometryEquiv_apply_castSucc (w : WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n)))
    (i : Fin n) : snocLinearIsometryEquiv n w i.castSucc = w.snd i := by
  simp [snocLinearIsometryEquiv]

/-- The inner product of the last standard basis vector with
`EuclideanSpace.snocLinearIsometryEquiv n w` is the first component of `w`. -/
theorem inner_single_last_snocLinearIsometryEquiv (w : WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n))) :
    inner 𝕜 (single (Fin.last n) (1 : 𝕜)) (snocLinearIsometryEquiv n w) = w.fst := by
  rw [inner_single_left, snocLinearIsometryEquiv_apply_last]
  simp

/-- The first component of the inverse of `EuclideanSpace.snocLinearIsometryEquiv` is the last
coordinate. -/
@[simp]
theorem snocLinearIsometryEquiv_symm_apply_fst (z : EuclideanSpace 𝕜 (Fin (n + 1))) :
    ((snocLinearIsometryEquiv n).symm z).fst = z (Fin.last n) :=
  (rfl)

/-- The second component of the inverse of `EuclideanSpace.snocLinearIsometryEquiv` lists the
first `n` coordinates. -/
@[simp]
theorem snocLinearIsometryEquiv_symm_apply_snd (z : EuclideanSpace 𝕜 (Fin (n + 1))) :
    ((snocLinearIsometryEquiv n).symm z).snd = WithLp.toLp 2 fun i : Fin n => z i.castSucc :=
  (rfl)

end EuclideanSpace

namespace LinearIsometryEquiv

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ}
  (b : E ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n))

/-- Split off the last coordinate as the normal direction and use `b.symm` to read the
first `n` coordinates as a tangential vector in `E`. -/
def normalCoordinates : EuclideanSpace 𝕜 (Fin (n + 1)) ≃ₗᵢ[𝕜] WithLp 2 (𝕜 × E) :=
  (EuclideanSpace.snocLinearIsometryEquiv n).symm.trans (withLpProdCongr 2 (.refl 𝕜 𝕜) b.symm)

@[simp]
theorem normalCoordinates_apply_fst (z : EuclideanSpace 𝕜 (Fin (n + 1))) :
    (b.normalCoordinates z).fst = z (Fin.last n) :=
  (rfl)

@[simp]
theorem normalCoordinates_apply_snd (z : EuclideanSpace 𝕜 (Fin (n + 1))) :
    (b.normalCoordinates z).snd = b.symm (WithLp.toLp 2 fun i => z i.castSucc) :=
  (rfl)

@[simp]
theorem normalCoordinates_symm_apply_last (w : WithLp 2 (𝕜 × E)) :
    b.normalCoordinates.symm w (Fin.last n) = w.fst := by
  rw [← b.normalCoordinates_apply_fst, apply_symm_apply]

@[simp]
theorem normalCoordinates_symm_apply_castSucc (w : WithLp 2 (𝕜 × E)) (i : Fin n) :
    b.normalCoordinates.symm w i.castSucc = b w.snd i := by
  simp [normalCoordinates, withLpProdCongr_symm_apply]

end LinearIsometryEquiv
