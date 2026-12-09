/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Coordinatewise Lipschitz maps of finite `ℓ^p` products

For `1 ≤ p ≤ ∞`, if each coordinate map `f i` is `K`-Lipschitz, then the coordinatewise map
`WithLp.map p (Pi.map f)` of the finite `ℓ^p` products `PiLp p α → PiLp p β` is `K`-Lipschitz
(`LipschitzWith.withLpPiMap`). This is the finite-product counterpart of
`LipschitzWith.withLpProdMap`, and the `ℓ^p` counterpart of `LipschitzWith.piMap` for the sup
metric. For `p = 2` and real coordinates it says that an activation function `σ : ℝ → ℝ` applied
in every coordinate of a Euclidean space has the Lipschitz constant of `σ`.
-/

public section

open scoped ENNReal NNReal

/-- For `1 ≤ p ≤ ∞`, if each coordinate map `f i` is `K`-Lipschitz, then the coordinatewise map
`WithLp.map p (Pi.map f)` of the finite `ℓ^p` products is `K`-Lipschitz. -/
theorem LipschitzWith.withLpPiMap {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α β : ι → Type*} [∀ i, PseudoEMetricSpace (α i)] [∀ i, PseudoEMetricSpace (β i)] {K : ℝ≥0}
    {f : ∀ i, α i → β i} (hf : ∀ i, LipschitzWith K (f i)) :
    LipschitzWith K (WithLp.map p (Pi.map f) : PiLp p α → PiLp p β) := by
  intro x y
  rcases p.trichotomy with rfl | rfl | hp
  · exact absurd (Fact.out : (1 : ℝ≥0∞) ≤ 0) (by simp)
  · simp only [PiLp.edist_eq_iSup, ENNReal.mul_iSup]
    exact iSup_mono fun i ↦ by simpa using hf i (x i) (y i)
  · calc edist (WithLp.map p (Pi.map f) x) (WithLp.map p (Pi.map f) y)
        _ = (∑ i, edist (f i (x i)) (f i (y i)) ^ p.toReal) ^ (1 / p.toReal) := by
          simp [PiLp.edist_eq_sum hp]
        _ ≤ (∑ i, ((K : ℝ≥0∞) * edist (x i) (y i)) ^ p.toReal) ^ (1 / p.toReal) := by
          gcongr with i
          exact hf i _ _
        _ = K * edist x y := by
          simp [PiLp.edist_eq_sum hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← Finset.mul_sum,
            ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le), ENNReal.rpow_rpow_inv hp.ne']
