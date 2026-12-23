/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Pointwise cone lower bound in inner product spaces

In a real or complex inner product space `E`, if a vector `v` has `Re ⟪w, v⟫ ≥ 3/4` against a
reference direction `w` and norm at most `(4 η)⁻¹`, then every vector `γ ∈ E` in the `η`-cone
around `w` satisfies `‖γ‖ ≤ 2 ‖⟪γ, v⟫‖` (`TauCeti.norm_le_two_mul_norm_inner_of_cone`).

## References

* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh and Ph. Tchamitchian, *The solution of the Kato
  square root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. (2) 156 (2002),
  633–654.
-/

public section

namespace TauCeti

/-- **Pointwise cone inequality.** In a real or complex inner product space `E`, if
`Re ⟪w, v⟫ ≥ 3/4` and `‖v‖ ≤ (4 η)⁻¹`, then every `γ ∈ E` in the `η`-cone around `w`
(i.e. `γ = 0` or `‖(‖γ‖⁻¹ : 𝕜) • γ - w‖ ≤ η`) satisfies `‖γ‖ ≤ 2 ‖⟪γ, v⟫‖`. -/
theorem norm_le_two_mul_norm_inner_of_cone {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {w v γ : E} {η : ℝ}
    (hre : (3 : ℝ) / 4 ≤ RCLike.re (inner 𝕜 w v)) (hv : ‖v‖ ≤ (4 * η)⁻¹)
    (hγ : γ = 0 ∨ ‖(‖γ‖⁻¹ : 𝕜) • γ - w‖ ≤ η) :
    ‖γ‖ ≤ 2 * ‖inner 𝕜 γ v‖ := by
  have hη : 0 < η := by
    by_contra hle
    push Not at hle
    have hv0 : v = 0 := norm_le_zero_iff.1 (hv.trans (inv_nonpos.2 (by linarith)))
    rw [hv0, inner_zero_right, map_zero] at hre
    linarith
  rcases hγ with rfl | hcone
  · simp
  by_cases hγ0 : γ = 0
  · simp [hγ0]
  set u : E := (‖γ‖⁻¹ : 𝕜) • γ
  have hγ_eq : γ = (‖γ‖ : 𝕜) • u := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hγ0), one_smul]
  have hinner_eq : inner 𝕜 γ v = (‖γ‖ : 𝕜) * inner 𝕜 u v := by
    conv_lhs => rw [hγ_eq]
    rw [inner_smul_left, RCLike.conj_ofReal]
  have herr : -RCLike.re (inner 𝕜 (u - w) v) ≤ 1 / 4 := by
    have h1 : -RCLike.re (inner 𝕜 (u - w) v) ≤ ‖inner 𝕜 (u - w) v‖ :=
      (neg_le_abs _).trans (RCLike.abs_re_le_norm _)
    have h2 : ‖inner 𝕜 (u - w) v‖ ≤ η * (4 * η)⁻¹ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul hcone hv (norm_nonneg _) hη.le)
    have h3 : η * (4 * η)⁻¹ = 1 / 4 := by field_simp
    linarith
  have hu_re : (1 : ℝ) / 2 ≤ RCLike.re (inner 𝕜 u v) := by
    have hdecomp : inner 𝕜 u v = inner 𝕜 w v + inner 𝕜 (u - w) v := by
      rw [← inner_add_left, add_sub_cancel]
    rw [hdecomp, map_add]
    linarith
  have hγ_re : ‖γ‖ / 2 ≤ RCLike.re (inner 𝕜 γ v) := by
    rw [hinner_eq, RCLike.re_ofReal_mul]
    nlinarith [norm_nonneg γ]
  linarith [RCLike.re_le_norm (inner 𝕜 γ v)]

end TauCeti
