/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Operator norm of postcomposition on Bochner spaces

Applying a bounded semilinear map pointwise preserves its operator norm as soon as the
scalar space contains a nonzero function. This gives the sharp norm of operators acting
in just one variable of an iterated Bochner space.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

variable {Ω 𝕜 𝕜' E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Postcomposition by a bounded semilinear map on Bochner functions has the same operator
norm as the original map whenever the scalar space is nonzero, including at infinity. -/
@[simp]
theorem norm_compLpL [Nontrivial (Lp 𝕜 p μ)] (T : E →SL[σ] F) :
    ‖T.compLpL p μ‖ = ‖T‖ := by
  obtain ⟨φ, hφ⟩ := exists_ne (0 : Lp 𝕜 p μ)
  refine (norm_compLpL_le T).antisymm (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  let f := (toSpanSingleton 𝕜 x).compLp φ
  have heq : ‖T.compLp f‖ = ‖‖T x‖ • Lp.normLp φ‖ := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [T.coeFn_compLp f, (toSpanSingleton 𝕜 x).coeFn_compLp φ,
      Lp.coeFn_smul ‖T x‖ (Lp.normLp φ), Lp.coeFn_normLp φ] with ω h₁ h₂ h₃ h₄
    simp [h₁, f, h₂, h₃, h₄, norm_smul, mul_comm]
  have h := (T.compLpL p μ).le_opNorm f
  rw [compLpL_apply, heq, norm_smul, norm_norm, Lp.norm_normLp] at h
  rw [Lp.norm_toSpanSingleton_compLp, mul_comm ‖φ‖, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hφ)

end ContinuousLinearMap
