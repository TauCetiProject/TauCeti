/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.PartialDerivatives
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Continuous partial derivatives give `C¹`: checks

* `f(x) = x₁ x₂` on `ℝ²` has partial derivatives `g₁ = x₂` and `g₂ = x₁`, so it is `C¹` with
  `fderiv ℝ f x v = x₂ v₁ + x₁ v₂`.
* Continuity of the partial derivatives is needed: `f(x) = x₁ x₂ / (x₁² + x₂²)`, `f(0) = 0`, has
  partial derivatives at every point (both `0` at the origin) but is not continuous at the origin.

Coordinates are indexed by `Fin 2`, so `x₁ = x 0` and `x₂ = x 1`.
-/

public noncomputable section

open Filter Topology

namespace TauCeti.Examples.PartialDerivatives

/-- `f(x) = x₁ x₂` is `C¹` with `fderiv ℝ f x v = x₂ v₁ + x₁ v₂`. -/
example :
    ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) Set.univ ∧
      ∀ x v : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) x v = x 1 * v 0 + x 0 * v 1 := by
  have hpart : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ i : Fin 2,
      HasDerivAt (fun r : ℝ ↦ (x + r • EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2)) 0 *
        (x + r • EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2)) 1)
        (![fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1, fun x ↦ x 0] i x) 0 := by
    intro x _ i
    fin_cases i
    · simpa using HasDerivAt.mul_const ((hasDerivAt_id (0 : ℝ)).const_add (x 0)) (x 1)
    · simpa using HasDerivAt.const_mul (x 0) ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
  obtain ⟨h1, h2⟩ := contDiffOn_one_of_hasDerivAt_single
    (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) isOpen_univ hpart fun i ↦ by
    fin_cases i <;> exact (PiLp.continuous_apply _ _ _).continuousOn
  refine ⟨h1, fun x v ↦ ?_⟩
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, h2 x (Set.mem_univ _) 0, h2 x (Set.mem_univ _) 1]
  simp [mul_comm]

/-- The function `x₁ x₂ / (x₁² + x₂²)`, which vanishes at the origin. -/
def ratio (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2)

/-- The partial derivatives of `x₁ x₂ / (x₁² + x₂²)` exist at every point: they are
`x₂ (x₂² - x₁²) / (x₁² + x₂²)²` and `x₁ (x₁² - x₂²) / (x₁² + x₂²)²`, both `0` at the origin. But the
function is not continuous at the origin, so it is not `C¹`. -/
example :
    (∀ x : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
      HasDerivAt (fun r : ℝ ↦ ratio (x + r • EuclideanSpace.single i 1))
        (![fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 * (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2,
          fun x ↦ x 0 * (x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2] i x) 0) ∧
      ¬ContinuousAt ratio 0 := by
  refine ⟨fun x i ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x 0 ^ 2 + x 1 ^ 2 = 0
    · have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have : (fun r : ℝ ↦ ratio (x + r • EuclideanSpace.single i 1)) = fun _ ↦ 0 := by
        funext r
        fin_cases i <;> simp [ratio, h0, h1]
      rw [this]
      fin_cases i <;> simpa [h0, h1] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · -- The quotient rule; the target derivative is the formula reduced over `x₁² + x₂²`.
      fin_cases i
      · change HasDerivAt _ (x 1 * (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2) 0
        have hn : HasDerivAt (fun r : ℝ ↦ (x 0 + r) * x 1) (x 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).mul_const (x 1)
        have hd : HasDerivAt (fun r : ℝ ↦ (x 0 + r) ^ 2 + x 1 ^ 2) (2 * x 0) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).pow 2).add_const (x 1 ^ 2)
        convert hn.div hd (by simpa using hx) using 1
        · funext r
          simp [ratio]
        · ring
      · change HasDerivAt _ (x 0 * (x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2) 0
        have hn : HasDerivAt (fun r : ℝ ↦ x 0 * (x 1 + r)) (x 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_mul (x 0)
        have hd : HasDerivAt (fun r : ℝ ↦ x 0 ^ 2 + (x 1 + r) ^ 2) (2 * x 1) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 1)).pow 2).const_add (x 0 ^ 2)
        convert hn.div hd (by simpa using hx) using 1
        · funext r
          simp [ratio]
        · ring
  · have hdiag : Tendsto (fun t : ℝ ↦ ratio (t • (EuclideanSpace.single 0 1 +
        EuclideanSpace.single 1 1))) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      have ht' : t ≠ 0 := ht
      simp [ratio, ← two_mul, ← sq, div_mul_cancel_right₀, ht']
    have hcont : Tendsto (fun t : ℝ ↦ ratio (t • (EuclideanSpace.single 0 1 +
        EuclideanSpace.single 1 1))) (𝓝[≠] 0) (𝓝 (ratio 0)) := by
      refine h.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      exact (continuous_id.smul continuous_const).tendsto' 0 0 (by simp)
    have := tendsto_nhds_unique hdiag hcont
    simp [ratio] at this

end TauCeti.Examples.PartialDerivatives

end
