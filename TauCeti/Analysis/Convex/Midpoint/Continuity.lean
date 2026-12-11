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
at every point where it is bounded above on a neighborhood. Dually, a midpoint-concave
function is continuous wherever it is locally bounded below. Thus local one-sided bounds
upgrade midpoint inequalities to full convexity or concavity.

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
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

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
        simp only [midpoint_eq_smul_add, invOf_eq_inv, pow_succ]
        module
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
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [heq] at hm
  simp only [add_sub_cancel] at hu
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

/-- A locally bounded above midpoint-convex function is continuous. -/
theorem continuous_of_midpoint_convex {f : E → ℝ}
    (hbound : ∀ x : E, ∃ M : ℝ, ∀ᶠ z in 𝓝 x, f z ≤ M)
    (hmid : ∀ y z, f (midpoint ℝ y z) ≤ (f y + f z) / 2) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => continuousAt_of_midpoint_convex (hbound x) hmid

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

/-- A locally bounded below midpoint-concave function is continuous. -/
theorem continuous_of_midpoint_concave {f : E → ℝ}
    (hbound : ∀ x : E, ∃ m : ℝ, ∀ᶠ z in 𝓝 x, m ≤ f z)
    (hmid : ∀ y z, (f y + f z) / 2 ≤ f (midpoint ℝ y z)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => continuousAt_of_midpoint_concave (hbound x) hmid

/-- Local upper bounds upgrade midpoint convexity to convexity on the whole space. -/
theorem convexOn_of_midpoint_of_locally_boundedAbove {f : E → ℝ}
    (hbound : ∀ x : E, ∃ M : ℝ, ∀ᶠ z in 𝓝 x, f z ≤ M)
    (hmid : ∀ y z, f (midpoint ℝ y z) ≤ (f y + f z) / 2) : ConvexOn ℝ univ f :=
  convexOn_of_midpoint convex_univ
    ((continuous_of_midpoint_convex hbound hmid).upperSemicontinuous.upperSemicontinuousOn univ)
    (fun y _ z _ => hmid y z)

/-- Local lower bounds upgrade midpoint concavity to concavity on the whole space. -/
theorem concaveOn_of_midpoint_of_locally_boundedBelow {f : E → ℝ}
    (hbound : ∀ x : E, ∃ m : ℝ, ∀ᶠ z in 𝓝 x, m ≤ f z)
    (hmid : ∀ y z, (f y + f z) / 2 ≤ f (midpoint ℝ y z)) : ConcaveOn ℝ univ f := by
  have hneg : ConvexOn ℝ univ (fun z => -f z) :=
    convexOn_of_midpoint_of_locally_boundedAbove
      (fun x => by
        obtain ⟨m, hm⟩ := hbound x
        exact ⟨-m, hm.mono fun z hz => neg_le_neg hz⟩)
      (fun y z => by linarith [hmid y z])
  exact neg_convexOn_iff.mp hneg

end TauCeti
