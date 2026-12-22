/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Weak.Basic
import TauCeti.Analysis.Normed.Operator.Extend

/-!
# Isometric invariance of weak finite-family norms

The weak `Lᵖ` norm of a finite family is unchanged by a linear isometric embedding.
Consequently weak norms computed in a subspace agree with those in the ambient space,
without a closedness or completeness assumption. This allows finite-family tests for
absolutely summing operators to be computed in any isometric representation of their domain.

The reverse inequality uses the norm-preserving Hahn–Banach extension, in the form
`LinearMap.exists_comp_eq_of_norm_le`.
-/

public noncomputable section

open scoped ENNReal

namespace LinearIsometry

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]

/-- Linear isometric embeddings preserve the weak `Lᵖ` norm of every finite family,
including the exponent `∞`. The image need not be closed. -/
@[simp]
theorem weakLpNorm_comp (f : E →ₗᵢ[𝕜] F) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → E) :
    TauCeti.weakLpNorm (𝕜 := 𝕜) p (f ∘ x) = TauCeti.weakLpNorm (𝕜 := 𝕜) p x := by
  apply le_antisymm
  · exact (TauCeti.weakLpNorm_comp_le p f.toContinuousLinearMap x).trans
      (by
        simpa using mul_le_mul_of_nonneg_right f.norm_toContinuousLinearMap_le
          (apply_nonneg (TauCeti.weakLpNorm (𝕜 := 𝕜) p) x))
  · refine (TauCeti.weakLpNorm_le_iff p x (apply_nonneg _ _)).2 fun φ ↦ ?_
    obtain ⟨ψ, hψ, hnorm⟩ := φ.toLinearMap.exists_comp_eq_of_norm_le f.toLinearMap
      (norm_nonneg φ) (fun v ↦ by simpa using φ.le_opNorm v)
    have heval (i : ι) : ψ (f (x i)) = φ (x i) := LinearMap.congr_fun hψ (x i)
    calc
      ‖WithLp.toLp p (fun i ↦ φ (x i))‖ =
          ‖WithLp.toLp p (fun i ↦ ψ ((f ∘ x) i))‖ := by simp only [Function.comp_apply, heval]
      _ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p (f ∘ x) * ‖ψ‖ :=
        TauCeti.norm_eval_le_weakLpNorm p (f ∘ x) ψ
      _ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p (f ∘ x) * ‖φ‖ :=
        mul_le_mul_of_nonneg_left hnorm (apply_nonneg _ _)

end LinearIsometry
