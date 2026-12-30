/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Propagation

/-!
# Propagation of multiplication operators

A bounded family of operators acting separately on the fibres of an `lp` sum has
propagation zero. In particular this holds for multiplication by a bounded sequence
on `ℓ²(ℤ)`. Testing single coordinates works even at infinite exponent.
-/

public section

open scoped ENNReal lp

namespace ContinuousLinearMap

variable {X 𝕜 : Type*} [PseudoEMetricSpace X] [NontriviallyNormedField 𝕜]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A uniformly bounded family of fibrewise endomorphisms has propagation zero. -/
@[simp]
theorem propagation_mapCLM {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace 𝕜 (E x)] (T : ∀ x, E x →L[𝕜] E x) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ x, ‖T x‖ ≤ K) : (lp.mapCLM p T hK hT).propagation = 0 := by
  classical
  refine le_bot_iff.mp (propagation_le_iff.mpr fun x y v h => ?_)
  rw [lp.mapCLM_single]
  exact lp.single_apply_ne _ _ _ fun he => by simp [he] at h

/-- Multiplication by a bounded scalar function has propagation zero. -/
@[simp]
theorem propagation_diagonalCLM (d : ℓ^∞(X, 𝕜)) :
    (lp.diagonalCLM (p := p) d).propagation = 0 := by
  classical
  refine le_bot_iff.mp (propagation_le_iff_single_one_eq_zero.mpr fun x y h => ?_)
  simp [lp.single_apply_ne _ _ _ (show y ≠ x from
    fun he => by simp [he] at h)]

end ContinuousLinearMap
