/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.ApproximateInverse

/-!
# Coefficient enclosures for approximate linear systems

`coefficient_enclosure_of_approximate_system` transfers approximate-inverse defect and residual
bounds to the exact system and, under a contraction hypothesis, bounds the coefficient error.
-/

public section

namespace TauCetiRoadmap.CertifiedFourierApproximation

open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

/-- Perturbation bounds hold before contraction; only the coefficient enclosure
requires the strict defect bound. Applies directly over ℝ or ℂ in induced norms. -/
theorem coefficient_enclosure_of_approximate_system
    {𝕜 n : Type*} [SeminormedRing 𝕜] [Fintype n] [DecidableEq n]
    (A A₀ R : Matrix n n 𝕜) (b b₀ c c₀ : n → 𝕜)
    (a β η₀ δ₀ σ : ℝ)
    (hc : A *ᵥ c = b)
    (hA : ‖A - A₀‖ ≤ a) (hb : ‖b - b₀‖ ≤ β)
    (hdefect : ‖(1 : Matrix n n 𝕜) - R * A₀‖ ≤ η₀)
    (hresidual : ‖R *ᵥ (b₀ - A₀ *ᵥ c₀)‖ ≤ δ₀)
    (hR : ‖R‖ ≤ σ) :
    ‖(1 : Matrix n n 𝕜) - R * A‖ ≤ η₀ + σ * a ∧
    ‖R *ᵥ (b - A *ᵥ c₀)‖ ≤ δ₀ + σ * (β + a * ‖c₀‖) ∧
    (η₀ + σ * a < 1 →
      ‖c - c₀‖ ≤ (δ₀ + σ * (β + a * ‖c₀‖)) / (1 - (η₀ + σ * a))) := by
  have ha0 : 0 ≤ a := (norm_nonneg (A - A₀)).trans hA
  have hβ0 : 0 ≤ β := (norm_nonneg (b - b₀)).trans hb
  have hδ0 : 0 ≤ δ₀ := (norm_nonneg (R *ᵥ (b₀ - A₀ *ᵥ c₀))).trans hresidual
  have hσ0 : 0 ≤ σ := (norm_nonneg R).trans hR
  have hA' : ‖A₀ - A‖ ≤ a := by rwa [norm_sub_rev]
  have hdefectA : ‖(1 : Matrix n n 𝕜) - R * A‖ ≤ η₀ + σ * a := by
    calc
      ‖(1 : Matrix n n 𝕜) - R * A‖ =
          ‖((1 : Matrix n n 𝕜) - R * A₀) + R * (A₀ - A)‖ := by
            congr 1
            noncomm_ring
      _ ≤ ‖(1 : Matrix n n 𝕜) - R * A₀‖ + ‖R * (A₀ - A)‖ := norm_add_le _ _
      _ ≤ η₀ + ‖R‖ * ‖A₀ - A‖ := add_le_add hdefect (norm_mul_le _ _)
      _ ≤ η₀ + σ * a := by
        gcongr
  have herr : ‖(b - b₀) + (A₀ - A) *ᵥ c₀‖ ≤ β + a * ‖c₀‖ := by
    calc
      ‖(b - b₀) + (A₀ - A) *ᵥ c₀‖ ≤
          ‖b - b₀‖ + ‖(A₀ - A) *ᵥ c₀‖ := norm_add_le _ _
      _ ≤ β + ‖A₀ - A‖ * ‖c₀‖ :=
        add_le_add hb (Matrix.linfty_opNorm_mulVec (A₀ - A) c₀)
      _ ≤ β + a * ‖c₀‖ := by
        gcongr
  have hsplit :
      R *ᵥ (b - A *ᵥ c₀) =
        R *ᵥ (b₀ - A₀ *ᵥ c₀) + R *ᵥ ((b - b₀) + (A₀ - A) *ᵥ c₀) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec]
    abel
  have hresidualA : ‖R *ᵥ (b - A *ᵥ c₀)‖ ≤ δ₀ + σ * (β + a * ‖c₀‖) := by
    rw [hsplit]
    calc
      ‖R *ᵥ (b₀ - A₀ *ᵥ c₀) + R *ᵥ ((b - b₀) + (A₀ - A) *ᵥ c₀)‖ ≤
          ‖R *ᵥ (b₀ - A₀ *ᵥ c₀)‖ + ‖R *ᵥ ((b - b₀) + (A₀ - A) *ᵥ c₀)‖ := norm_add_le _ _
      _ ≤ δ₀ + ‖R‖ * ‖(b - b₀) + (A₀ - A) *ᵥ c₀‖ :=
        add_le_add hresidual (Matrix.linfty_opNorm_mulVec R _)
      _ ≤ δ₀ + σ * (β + a * ‖c₀‖) := by
        gcongr
  refine ⟨hdefectA, hresidualA, ?_⟩
  intro hcontract
  have hstrict : ‖(1 : Matrix n n 𝕜) - R * A‖ < 1 :=
    lt_of_le_of_lt hdefectA hcontract
  calc
    ‖c - c₀‖ ≤ ‖R *ᵥ (b - A *ᵥ c₀)‖ / (1 - ‖(1 : Matrix n n 𝕜) - R * A‖) :=
      Matrix.norm_sub_le_of_norm_one_sub_mul_lt_one A R hc hstrict
    _ ≤ (δ₀ + σ * (β + a * ‖c₀‖)) / (1 - ‖(1 : Matrix n n 𝕜) - R * A‖) := by
      exact div_le_div_of_nonneg_right hresidualA (sub_nonneg.mpr (le_of_lt hstrict))
    _ ≤ (δ₀ + σ * (β + a * ‖c₀‖)) / (1 - (η₀ + σ * a)) := by
      exact div_le_div_of_nonneg_left (by positivity)
        (sub_pos.mpr hcontract)
        (sub_le_sub_left hdefectA 1)

end

end TauCetiRoadmap.CertifiedFourierApproximation
