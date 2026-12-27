/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Linear isometries of `WithLp 2 (E × 𝕜)` fixing the vertical unit vector

Let `E` be an inner product space over `𝕜 = ℝ` or `ℂ`. A linear isometry `L` of the `L²` product
`WithLp 2 (E × 𝕜)` preserves inner products, so if it fixes the vertical unit vector `(0, 1)` it
preserves the last coordinate `⟪(0, 1), w⟫` of every vector `w`. Its restriction to `E × {0}` is
then a linear isometry `U` of `E`, and `L (u, v) = (U u, v)`.

## Main results

* `LinearIsometry.exists_apply_eq_toLp_of_apply_toLp_zero_one`: a linear isometry fixing `(0, 1)`
  is `(u, v) ↦ (U u, v)` for a linear isometry `U` of `E`.
-/

public section

open WithLp

namespace LinearIsometry

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A linear isometry of `WithLp 2 (E × 𝕜)` fixing `(0, 1)` acts by `(u, v) ↦ (U u, v)` for a linear
isometry `U` of `E`. -/
theorem exists_apply_eq_toLp_of_apply_toLp_zero_one
    (L : WithLp 2 (E × 𝕜) →ₗᵢ[𝕜] WithLp 2 (E × 𝕜)) (hL : L (toLp 2 (0, 1)) = toLp 2 (0, 1)) :
    ∃ U : E →ₗᵢ[𝕜] E, ∀ w, L w = toLp 2 (U w.fst, w.snd) := by
  have hsnd (w : WithLp 2 (E × 𝕜)) : (L w).snd = w.snd := by
    have h := L.inner_map_map (toLp 2 (0, 1)) w
    rw [hL] at h
    simpa [prod_inner_apply] using h
  let U₀ : E →ₗ[𝕜] E :=
    { toFun u := (L (toLp 2 (u, 0))).fst
      map_add' u v := by
        rw [← add_fst, ← map_add, ← toLp_add, Prod.mk_add_mk, add_zero]
      map_smul' c u := by
        rw [RingHom.id_apply, ← smul_fst, ← map_smul, ← toLp_smul, Prod.smul_mk, smul_zero] }
  have hU₀ (u : E) : U₀ u = (L (toLp 2 (u, 0))).fst := rfl
  refine ⟨⟨U₀, fun u ↦ ?_⟩, fun w ↦ ?_⟩
  · have h := prod_norm_sq_eq_of_L2 (L (toLp 2 (u, 0)))
    rw [hsnd, L.norm_map, prod_norm_sq_eq_of_L2] at h
    rw [hU₀]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using (add_right_cancel h).symm)
  · have hw : w = toLp 2 (w.fst, 0) + w.snd • toLp 2 (0, 1) := by
      refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp
    conv_lhs => rw [hw, map_add, map_smul, hL]
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [hU₀, hsnd]

end LinearIsometry
