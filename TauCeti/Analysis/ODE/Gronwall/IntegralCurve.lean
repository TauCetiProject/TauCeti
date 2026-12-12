/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Two-sided Grönwall comparison of integral curves

For two integral curves of the same spatially Lipschitz field, their distance at one time
controls their distance at any other time in a closed interval. The estimate follows from
`TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le` applied to their difference and does
not require completeness of the state space. The same lemma bounds a single integral curve of a
field of linear growth.

## Main results

* `IsIntegralCurveOn.dist_le_mul_exp_of_mem`, `IsIntegralCurveOn.dist_le_mul_exp`: the distance
  between two integral curves grows at most exponentially.
* `IsIntegralCurveOn.norm_le_of_norm_le`: the a priori bound
  `‖y t‖ ≤ exp (K |t - s|) ‖y s‖ + B₀ · gronwallBound 0 K 1 |t - s|` on an integral curve of a
  field with `‖w t z‖ ≤ K ‖z‖ + B₀`, from any reference time `s` in the interval.
-/

public section

open Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance between two integral curves grows at most exponentially in either time direction
if the field is uniformly Lipschitz on time-dependent sets containing both curves. -/
theorem IsIntegralCurveOn.dist_le_mul_exp_of_mem {v : ℝ → E → E} {γ₁ γ₂ : ℝ → E}
    {a b : ℝ} {K : ℝ≥0} {S : ℝ → Set E}
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a b)) (h₂ : IsIntegralCurveOn γ₂ v (Icc a b))
    (hLip : ∀ r ∈ Icc a b, LipschitzOnWith K (v r) (S r))
    (hγ₁ : ∀ r ∈ Icc a b, γ₁ r ∈ S r) (hγ₂ : ∀ r ∈ Icc a b, γ₂ r ∈ S r)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ s) (γ₂ s) * Real.exp (K * |t - s|) := by
  have h := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (f := fun r ↦ γ₁ r - γ₂ r)
    (K := (K : ℝ)) (ε := 0) hs (fun r hr ↦ (h₁ r hr).sub (h₂ r hr)) le_rfl
    (fun r hr ↦ by
      simpa only [add_zero, dist_eq_norm] using
        (hLip r hr).dist_le_mul _ (hγ₁ r hr) _ (hγ₂ r hr)) t ht
  simpa only [gronwallBound_ε0, dist_eq_norm] using h

/-- The distance between two integral curves of a spatially Lipschitz field grows at most
exponentially, in either time direction from any reference time in the interval. -/
theorem IsIntegralCurveOn.dist_le_mul_exp {v : ℝ → E → E} {γ₁ γ₂ : ℝ → E}
    {a b : ℝ} {K : ℝ≥0}
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a b)) (h₂ : IsIntegralCurveOn γ₂ v (Icc a b))
    (hLip : ∀ r ∈ Icc a b, LipschitzWith K (v r))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ s) (γ₂ s) * Real.exp (K * |t - s|) :=
  h₁.dist_le_mul_exp_of_mem h₂ (S := fun _ ↦ univ) (fun r hr ↦ (hLip r hr).lipschitzOnWith)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hs ht

/-- **A priori bound on an integral curve.** If `‖w t z‖ ≤ K ‖z‖ + B₀` for `t ∈ [a, b]` and every
`z`, an integral curve `y` of `w` on `[a, b]` satisfies
`‖y t‖ ≤ exp (K |t - s|) ‖y s‖ + B₀ · gronwallBound 0 K 1 |t - s|` for all `s, t ∈ [a, b]`. -/
theorem IsIntegralCurveOn.norm_le_of_norm_le {w : ℝ → E → E} {y : ℝ → E} {K B₀ a b : ℝ}
    (hy : IsIntegralCurveOn y w (Icc a b)) (hw : ∀ t ∈ Icc a b, ∀ z, ‖w t z‖ ≤ K * ‖z‖ + B₀)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖y t‖ ≤ Real.exp (K * |t - s|) * ‖y s‖ + B₀ * gronwallBound 0 K 1 |t - s| := by
  have h := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le hs hy le_rfl
    (fun r hr => hw r hr _) t ht
  rwa [TauCeti.gronwallBound_eq_mul_exp_add_mul, mul_comm (‖y s‖)] at h

end
