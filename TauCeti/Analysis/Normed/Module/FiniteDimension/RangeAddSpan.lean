/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Vectors uniformly transverse to the range of a linear map

Let `L : E → F` be an injective linear map from a finite-dimensional space, with values in the
kernel of a continuous linear functional `ℓ`. A vector `n` with `ℓ n ≠ 0` is transverse to the range
of `L`, so `y` and `v` are determined by `y • n + L v`. The bounds for them are uniform over the
bounded `n` with `|ℓ n|` bounded away from zero
(`LinearMap.exists_norm_le_mul_norm_smul_add_apply`).
-/

public section

open Function

/-- If the continuous functional `ℓ` vanishes on the range of the injective map `L`, both terms of a
sum `y • n + L v` are controlled by the sum, uniformly for bounded `n` with `|ℓ n|` bounded away
from zero. -/
theorem LinearMap.exists_norm_le_mul_norm_smul_add_apply {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {L : E →ₗ[𝕜] F}
    (hL : Injective L) {ℓ : F →L[𝕜] 𝕜} (hℓ : ∀ v, ℓ (L v) = 0) (B : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ D > 0, ∀ n, ‖n‖ ≤ B → d ≤ ‖ℓ n‖ → ∀ (y : 𝕜) (v : E),
      ‖y‖ ≤ D * ‖y • n + L v‖ ∧ ‖v‖ ≤ D * ‖y • n + L v‖ := by
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  set M := ‖ℓ‖ / d
  have hM : 0 ≤ M := by positivity
  have hN : 0 ≤ K * (1 + M * |B|) := by positivity
  refine ⟨M + K * (1 + M * |B|) + 1, by positivity, fun n hn hdn y v ↦ ?_⟩
  set S := y • n + L v
  have h₁ : ‖y‖ ≤ M * ‖S‖ := by
    have h := ℓ.le_opNorm S
    rw [map_add, map_smul, hℓ, add_zero, norm_smul] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left hdn (norm_nonneg _)).trans h
  have h₂ : ‖v‖ ≤ K * ‖L v‖ := by simpa [dist_zero_right] using hK.le_mul_dist v 0
  have h₃ : ‖L v‖ ≤ ‖S‖ + M * ‖S‖ * |B| := by
    rw [eq_sub_of_add_eq' (rfl : y • n + L v = S)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    gcongr
    exact hn.trans (le_abs_self B)
  have h₄ : ‖v‖ ≤ K * (1 + M * |B|) * ‖S‖ :=
    (h₂.trans (mul_le_mul_of_nonneg_left h₃ K.coe_nonneg)).trans_eq (by ring)
  exact ⟨h₁.trans (by gcongr; linarith), h₄.trans (by gcongr; linarith)⟩
