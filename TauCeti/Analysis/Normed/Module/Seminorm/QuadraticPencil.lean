/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Seminorms of the iterates of a quadratic pencil

Let `P₀`, `P₁`, `P₂` be endomorphisms of a module `W` over a seminormed commutative ring, with no
continuity assumption. For every seminorm `q` on `W` and every vector `w`, the seminorm of the
`i`-th iterate of `P₀ + t P₁ + t² P₂` on `w` grows at most like `(1 + ‖t‖²)ⁱ`: expanding the
iterate gives a polynomial in `t` of degree `2 i` whose coefficients are fixed vectors.

## Main results

* `Seminorm.exists_forall_apply_pow_add_smul_add_smul_le`: the polynomial bound.
-/

public section

/-- The iterates of a quadratic pencil of endomorphisms, applied to a fixed vector, grow at most
polynomially in the parameter, for every seminorm. -/
theorem Seminorm.exists_forall_apply_pow_add_smul_add_smul_le {𝕜 W : Type*} [SeminormedCommRing 𝕜]
    [AddCommGroup W] [Module 𝕜 W] (q : Seminorm 𝕜 W) (P₀ P₁ P₂ : Module.End 𝕜 W) (i : ℕ) (w : W) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : 𝕜, q (((P₀ + t • P₁ + t ^ 2 • P₂) ^ i) w) ≤ C * (1 + ‖t‖ ^ 2) ^ i := by
  induction i generalizing w with
  | zero => exact ⟨q w, apply_nonneg q w, fun t ↦ by simp⟩
  | succ i ih =>
    obtain ⟨C₀, h₀, hC₀⟩ := ih (P₀ w)
    obtain ⟨C₁, h₁, hC₁⟩ := ih (P₁ w)
    obtain ⟨C₂, h₂, hC₂⟩ := ih (P₂ w)
    refine ⟨C₀ + C₁ + C₂, by positivity, fun t ↦ ?_⟩
    have ht : ‖t‖ ≤ 1 + ‖t‖ ^ 2 := by nlinarith [sq_nonneg (‖t‖ - 1), norm_nonneg t]
    have ht₂ : ‖t ^ 2‖ ≤ 1 + ‖t‖ ^ 2 := (norm_pow_le' t two_pos).trans (by simp)
    have h1 : (1 : ℝ) ≤ 1 + ‖t‖ ^ 2 := by simp
    have e₀ := hC₀ t
    have e₁ := hC₁ t
    have e₂ := hC₂ t
    rw [pow_succ, mul_apply_eq_comp]
    generalize (P₀ + t • P₁ + t ^ 2 • P₂) ^ i = P at e₀ e₁ e₂ ⊢
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    refine (map_add_le_add q _ _).trans ((add_le_add_left (map_add_le_add q _ _) _).trans ?_)
    rw [map_smul_eq_mul, map_smul_eq_mul]
    calc q (P (P₀ w)) + ‖t‖ * q (P (P₁ w)) + ‖t ^ 2‖ * q (P (P₂ w))
        ≤ (1 + ‖t‖ ^ 2) * (C₀ * (1 + ‖t‖ ^ 2) ^ i) + (1 + ‖t‖ ^ 2) * (C₁ * (1 + ‖t‖ ^ 2) ^ i) +
            (1 + ‖t‖ ^ 2) * (C₂ * (1 + ‖t‖ ^ 2) ^ i) := by
          gcongr
          exact e₀.trans (le_mul_of_one_le_left (by positivity) h1)
      _ = _ := by ring
