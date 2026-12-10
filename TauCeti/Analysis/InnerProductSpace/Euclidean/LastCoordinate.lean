/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Splitting off the last coordinate of Euclidean space

Splitting a vector `z` of `𝕜ⁿ⁺¹` into its last coordinate `z (Fin.last n)` and its first `n`
coordinates `(z i.castSucc)ᵢ` identifies `𝕜ⁿ⁺¹` isometrically with the `L²` product `𝕜 × 𝕜ⁿ`,
the last coordinate first. In these coordinates, a hypersurface given as the graph of a function
of the first `n` coordinates becomes a graph over the second factor, which is the form in which
boundary charts of domains are modelled on `WithLp 2 (ℝ × E)`.

## Main declarations

* `EuclideanSpace.lastInitEquiv`: the linear isometry `𝕜ⁿ⁺¹ ≃ 𝕜 × 𝕜ⁿ`,
  `z ↦ (z (Fin.last n), (z i.castSucc)ᵢ)`.
* `EuclideanSpace.lastInitEquiv_apply_fst`, `EuclideanSpace.lastInitEquiv_apply_snd`: its two
  components.
* `EuclideanSpace.lastInitEquiv_symm_apply`, `EuclideanSpace.lastInitEquiv_symm_apply_last`,
  `EuclideanSpace.lastInitEquiv_symm_apply_castSucc`: the coordinates of its inverse.
-/

public section

noncomputable section

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The linear isometry of `𝕜ⁿ⁺¹` onto the `L²` product `𝕜 × 𝕜ⁿ` that splits off the last
coordinate and puts it first: `z ↦ (z (Fin.last n), (z i.castSucc)ᵢ)`. -/
def lastInitEquiv (n : ℕ) :
    EuclideanSpace 𝕜 (Fin (n + 1)) ≃ₗᵢ[𝕜] WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n)) where
  toFun z := WithLp.toLp 2 (z (Fin.last n), WithLp.toLp 2 fun i => z i.castSucc)
  invFun w := WithLp.toLp 2 (Fin.snoc (α := fun _ => 𝕜) (fun i => w.snd i) w.fst)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext i
    induction i using Fin.lastCases <;> simp
  right_inv w := by
    obtain ⟨a, b⟩ := w
    simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, add_comm]
    rfl

variable {n : ℕ}

/-- The first component of `EuclideanSpace.lastInitEquiv` is the last coordinate. -/
@[simp]
theorem lastInitEquiv_apply_fst (z : EuclideanSpace 𝕜 (Fin (n + 1))) :
    (lastInitEquiv n z).fst = z (Fin.last n) :=
  (rfl)

/-- The second component of `EuclideanSpace.lastInitEquiv` lists the first `n` coordinates. -/
@[simp]
theorem lastInitEquiv_apply_snd (z : EuclideanSpace 𝕜 (Fin (n + 1))) :
    (lastInitEquiv n z).snd = WithLp.toLp 2 fun i : Fin n => z i.castSucc :=
  (rfl)

/-- The inverse of `EuclideanSpace.lastInitEquiv` appends the first component of `w` to the
coordinates of its second component. -/
theorem lastInitEquiv_symm_apply (w : WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n))) :
    (lastInitEquiv n).symm w =
      WithLp.toLp 2 (Fin.snoc (α := fun _ => 𝕜) (fun i => w.snd i) w.fst) :=
  (rfl)

/-- The last coordinate of `(EuclideanSpace.lastInitEquiv n).symm w` is the first component of
`w`. -/
@[simp]
theorem lastInitEquiv_symm_apply_last (w : WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n))) :
    (lastInitEquiv n).symm w (Fin.last n) = w.fst := by
  simp [lastInitEquiv_symm_apply]

/-- The first `n` coordinates of `(EuclideanSpace.lastInitEquiv n).symm w` are those of the
second component of `w`. -/
@[simp]
theorem lastInitEquiv_symm_apply_castSucc (w : WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n)))
    (i : Fin n) : (lastInitEquiv n).symm w i.castSucc = w.snd i := by
  simp [lastInitEquiv_symm_apply]

end EuclideanSpace
