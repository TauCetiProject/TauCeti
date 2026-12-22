/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Module

/-!
# Midpoint convexity of `Lᵖ` norms of random sums in each coefficient

For scalar functions `φᵢ : Ω → 𝕜`, vectors `xᵢ` and scalar coefficients `cᵢ`, the `Lᵖ` norm of
the random sum `ω ↦ ∑ i, (cᵢ φᵢ ω) • xᵢ` is, for `1 ≤ p`, midpoint convex in each coefficient
`cⱼ` (`TauCeti.eLpNorm_sum_update_add_div_two_le`). This is the convexity step of contraction
principles for random sums, such as the contraction principle for sums of independent phases.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- For `1 ≤ p`, the `Lᵖ` norm of a random sum `ω ↦ ∑ i, (cᵢ φᵢ ω) • xᵢ` is midpoint convex in
each coefficient `cⱼ`. -/
theorem eLpNorm_sum_update_add_div_two_le [DecidableEq ι] {μ : Measure Ω} (φ : ι → Ω → 𝕜)
    (x : ι → X) (c : ι → 𝕜) (j : ι) (u v : 𝕜) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑ i, (Function.update c j ((u + v) / 2) i * φ i ω) • x i) p μ ≤
      2⁻¹ * (eLpNorm (fun ω => ∑ i, (Function.update c j u i * φ i ω) • x i) p μ +
        eLpNorm (fun ω => ∑ i, (Function.update c j v i * φ i ω) • x i) p μ) := by
  have hsplit : (fun ω => ∑ i, (Function.update c j ((u + v) / 2) i * φ i ω) • x i) =
      (2⁻¹ : 𝕜) • ((fun ω => ∑ i, (Function.update c j u i * φ i ω) • x i) +
        fun ω => ∑ i, (Function.update c j v i * φ i ω) • x i) := by
    funext ω
    simp only [Pi.smul_apply, Pi.add_apply, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp only [Function.update_self]
      module
    · simp only [Function.update_of_ne hij]
      module
  rw [hsplit, eLpNorm_const_smul]
  gcongr
  · simp [← ofReal_norm]
  · exact eLpNorm_add_le hp

end TauCeti
