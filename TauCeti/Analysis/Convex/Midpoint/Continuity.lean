/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Midpoint.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Locally bounded midpoint-convex functions

A real-valued midpoint-convex function on a real topological vector space is continuous
everywhere if it is bounded above on a neighborhood of one point. Dually, a midpoint-concave
function is continuous if it is locally bounded below at one point. Thus a local one-sided
bound upgrades midpoint inequalities to full convexity or concavity.

These results supply the regularity of concave slices of martingale majorants, where a
lower obstacle gives a local lower bound before continuity has been established. No
finite-dimensionality, completeness, or norm on the domain is needed.

## References

* Hytönen, van Neerven, Veraar and Weis, *Analysis in Banach Spaces I*, §4.5,
  pp. 329–332.
* F. Bernstein and G. Doetsch, *Zur Theorie der konvexen Funktionen*, Math. Ann.
  76 (1915), 514–526.
-/

public section

namespace TauCeti

open Set Filter
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

section Continuity

variable [ContinuousConstSMul ℝ E]

/-- A midpoint-convex function is continuous at a point where it is bounded above on a
neighborhood. -/
theorem continuousAt_of_midpoint_convex {f : E → ℝ} {x : E}
    (hbound : ∃ M : ℝ, ∀ᶠ z in 𝓝 x, f z ≤ M)
    (hmid : ∀ y z, f (midpoint ℝ y z) ≤ (f y + f z) / 2) : ContinuousAt f x := by
  obtain ⟨M, hM⟩ := hbound
  -- Each bisection divides the possible upward oscillation by two.
  have amplify (n : ℕ) (v : E) :
      (2 : ℝ) ^ n * (f (x + v) - f x) ≤ f (x + (2 : ℝ) ^ n • v) - f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := hmid x (x + (2 : ℝ) ^ (n + 1) • v)
      have heq : midpoint ℝ x (x + (2 : ℝ) ^ (n + 1) • v) =
          x + (2 : ℝ) ^ n • v := by
        simpa only [add_sub_cancel_right, pow_succ', mul_smul, two_smul, ← add_assoc] using
          (midpoint_sub_add ℝ (x + (2 : ℝ) ^ n • v) ((2 : ℝ) ^ n • v))
      rw [heq] at hm
      simp only [pow_succ] at hm ⊢
      nlinarith
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((M - f x) / ε) (by norm_num : (1 : ℝ) < 2)
  have hsmall : M - f x < ε * (2 : ℝ) ^ n := by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hn
  have hplus : Tendsto (fun z : E => x + (2 : ℝ) ^ n • (z - x)) (𝓝 x) (𝓝 x) := by
    have hc : Continuous (fun z : E => x + (2 : ℝ) ^ n • (z - x)) := by fun_prop
    simpa only [ContinuousAt, sub_self, smul_zero, add_zero] using hc.continuousAt (x := x)
  have hminus : Tendsto (fun z : E => x + (2 : ℝ) ^ n • (x - z)) (𝓝 x) (𝓝 x) := by
    have hc : Continuous (fun z : E => x + (2 : ℝ) ^ n • (x - z)) := by fun_prop
    simpa only [ContinuousAt, sub_self, smul_zero, add_zero] using hc.continuousAt (x := x)
  filter_upwards [hplus.eventually hM, hminus.eventually hM] with z hz hz'
  -- Reflect across the centre to obtain the downward estimate from the same upper bound.
  have hu := amplify n (z - x)
  have hl := amplify n (x - z)
  have hm := hmid z (x + (x - z))
  have heq : midpoint ℝ z (x + (x - z)) = x := by
    simpa only [sub_sub_cancel] using (midpoint_sub_add ℝ x (x - z))
  rw [heq] at hm
  simp only [add_sub_cancel] at hu
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

/-- A midpoint-convex function bounded above near one point is continuous everywhere. -/
theorem continuous_of_midpoint_convex {f : E → ℝ}
    (hbound : ∃ x : E, ∃ M : ℝ, ∀ᶠ z in 𝓝 x, f z ≤ M)
    (hmid : ∀ y z, f (midpoint ℝ y z) ≤ (f y + f z) / 2) : Continuous f := by
  obtain ⟨x, M, hM⟩ := hbound
  -- Fix one endpoint so that the other endpoint transports the bound near `x` to `y`.
  have local_bound (y : E) : ∃ N : ℝ, ∀ᶠ z in 𝓝 y, f z ≤ N := by
    let a := y + (y - x)
    have hc : Continuous (fun z : E => z + (z - a)) := by fun_prop
    have hy : y + (y - a) = x := by dsimp [a]; abel
    have ht : Tendsto (fun z : E => z + (z - a)) (𝓝 y) (𝓝 x) := by
      simpa only [ContinuousAt, hy] using hc.continuousAt (x := y)
    refine ⟨(f a + M) / 2, ?_⟩
    filter_upwards [ht.eventually hM] with z hz
    have hm := hmid a (z + (z - a))
    have heq : midpoint ℝ a (z + (z - a)) = z := by
      simpa only [sub_sub_cancel] using (midpoint_sub_add ℝ z (z - a))
    rw [heq] at hm
    linarith
  exact continuous_iff_continuousAt.mpr fun y =>
    continuousAt_of_midpoint_convex (local_bound y) hmid

/-- A midpoint-concave function is continuous at a point where it is bounded below on a
neighborhood. -/
theorem continuousAt_of_midpoint_concave {f : E → ℝ} {x : E}
    (hbound : ∃ m : ℝ, ∀ᶠ z in 𝓝 x, m ≤ f z)
    (hmid : ∀ y z, (f y + f z) / 2 ≤ f (midpoint ℝ y z)) : ContinuousAt f x := by
  have hneg : ContinuousAt (fun z => -f z) x := continuousAt_of_midpoint_convex
    (by
      obtain ⟨m, hm⟩ := hbound
      exact ⟨-m, hm.mono fun z hz => neg_le_neg hz⟩)
    (fun y z => by linarith [hmid y z])
  simpa using hneg.neg

/-- A midpoint-concave function bounded below near one point is continuous everywhere. -/
theorem continuous_of_midpoint_concave {f : E → ℝ}
    (hbound : ∃ x : E, ∃ m : ℝ, ∀ᶠ z in 𝓝 x, m ≤ f z)
    (hmid : ∀ y z, (f y + f z) / 2 ≤ f (midpoint ℝ y z)) : Continuous f := by
  have hneg : Continuous (fun z => -f z) := continuous_of_midpoint_convex
    (by
      obtain ⟨x, m, hm⟩ := hbound
      exact ⟨x, -m, hm.mono fun z hz => neg_le_neg hz⟩)
    (fun y z => by linarith [hmid y z])
  simpa using hneg.neg

end Continuity

variable [ContinuousSMul ℝ E]

/-- An upper bound near one point upgrades midpoint convexity to convexity on the whole space. -/
theorem convexOn_of_midpoint_of_locally_boundedAbove {f : E → ℝ}
    (hmid : ∀ y z, f (midpoint ℝ y z) ≤ (f y + f z) / 2)
    (hbound : ∃ x : E, ∃ M : ℝ, ∀ᶠ z in 𝓝 x, f z ≤ M) : ConvexOn ℝ univ f :=
  convexOn_of_midpoint convex_univ
    ((continuous_of_midpoint_convex hbound hmid).upperSemicontinuous.upperSemicontinuousOn univ)
    (fun y _ z _ => hmid y z)

/-- A lower bound near one point upgrades midpoint concavity to concavity on the whole space. -/
theorem concaveOn_of_midpoint_of_locally_boundedBelow {f : E → ℝ}
    (hmid : ∀ y z, (f y + f z) / 2 ≤ f (midpoint ℝ y z))
    (hbound : ∃ x : E, ∃ m : ℝ, ∀ᶠ z in 𝓝 x, m ≤ f z) : ConcaveOn ℝ univ f := by
  have hneg : ConvexOn ℝ univ (fun z => -f z) := convexOn_of_midpoint convex_univ
    ((continuous_of_midpoint_concave hbound hmid).neg.upperSemicontinuous.upperSemicontinuousOn
      univ)
    (fun y _ z _ => by linarith [hmid y z])
  exact neg_convexOn_iff.mp hneg

end TauCeti
