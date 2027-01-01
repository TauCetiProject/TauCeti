/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Continuous bilinear maps at small arguments

Let `B` be a continuous map of two variables, semilinear in each with respect to isometric scalar
homomorphisms. For every `ε > 0`, it satisfies `‖B u v‖ ≤ ε * ‖v‖` for all `v`, uniformly for `u` in
a suitable ball about `0` (`ContinuousLinearMap.exists_forall_norm_apply_apply_le`). For instance,
if the increments of a path `f` are small, then the increments of `f` and `g` paired by `B` are
small compared to those of `g`.
-/

public section

namespace ContinuousLinearMap

/-- For a continuous map `B` of two variables, semilinear in each argument with respect to isometric
scalar homomorphisms, and `ε > 0`, one has `‖B u v‖ ≤ ε * ‖v‖` for all `v`, uniformly for `u` in a
ball about `0`. -/
theorem exists_forall_norm_apply_apply_le {𝕜 𝕜₂ 𝕜₃ E F G : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] [SeminormedAddCommGroup G]
    [NormedSpace 𝕜₃ G] {σ₁₃ : 𝕜 →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃} [RingHomIsometric σ₁₃]
    [RingHomIsometric σ₂₃] (B : E →SL[σ₁₃] F →SL[σ₂₃] G) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u, ‖u‖ < δ → ∀ v, ‖B u v‖ ≤ ε * ‖v‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε ‖B‖
  exact ⟨δ, hδ, fun u hu v ↦ (B.le_of_opNorm₂_le_of_le le_rfl hu.le le_rfl).trans
    (mul_le_mul_of_nonneg_right h.le (norm_nonneg v))⟩

end ContinuousLinearMap
