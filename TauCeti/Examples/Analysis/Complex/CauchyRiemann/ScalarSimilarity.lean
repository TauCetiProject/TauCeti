/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Complex.CauchyRiemann.Similarity.Scalar
import TauCeti.Analysis.Complex.Wirtinger.Similarity.Examples

/-!
# The scalar comparison for the simple zero of `z e^{-conj z}`

The equation has scalar coefficient `-1`, hence vector coefficient `2`. Its scalar exponential
normalization returns the identity germ at zero. The weak vector similarity theorem at exponent
`3` therefore gives a holomorphic factor with analytic order one.
-/

public section

noncomputable section

open Complex ComplexConjugate ContinuousLinearMap Metric Set TopologicalSpace

namespace TauCeti.Examples.ScalarSimilarity

example : ∃ r > 0, ∃ (Ψ : ℂ → ℂ →L[ℝ] ℂ) (τ : ℂ → ℂ),
    MemWkpLoc 3 (ball 0 r) 1 Ψ ∧ EqOn (fun z ↦ z * exp (-conj z))
      (fun z ↦ Ψ z (τ z)) (ball 0 r) ∧ analyticOrderAt τ 0 = 1 := by
  let f : ℂ → ℂ := fun z ↦ z * exp (-conj z)
  let g : ℂ → ℂ := fun z ↦ -conj z
  have hf : ContDiff ℝ 1 f := by
    simpa only [f, conjCLE_apply, id_eq] using contDiff_id.mul conjCLE.contDiff.neg.cexp
  have hgeq : (fun z ↦ exp (-g z) * f z) = id := by
    funext z
    change exp (- -conj z) * (z * exp (-conj z)) = z
    rw [neg_neg, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hg : ContinuousAt g 0 := continuous_conj.neg.continuousAt
  have hA : AnalyticAt ℂ (fun z ↦ exp (-g z) * f z) 0 := hgeq ▸ analyticAt_id
  obtain ⟨r, hr, -, Ψ, τ, -, hΨ, -, -, -, hEq, hOrd⟩ :=
    exists_weak_similarity_of_scalar_with_analyticOrderAt (Ω := ⊤) (p := 3)
      (by norm_num) (by simp) (a := fun _ ↦ -1) continuousOn_const hf.contDiffOn
      (fun z _ ↦ by simpa only [f, neg_one_mul] using conjWirtingerDeriv_mul_cexp_neg_conj z)
      (by simp) hg hA
  exact ⟨r, hr, Ψ, τ, hΨ, hEq, hOrd.trans (by rw [hgeq, analyticOrderAt_id])⟩

end TauCeti.Examples.ScalarSimilarity
