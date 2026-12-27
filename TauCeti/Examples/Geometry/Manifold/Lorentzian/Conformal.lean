/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Conformal.Length
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski

/-!
# Conformal changes of the Minkowski metric of `ℝ^{1+1}`

Examples for `TauCeti.Manifold.LorentzianMetric.IsConformalChange`: the factors `Ω(t, x) = e^x` and
`Ω = 2` keep the characters of vectors and change lengths, and the factor `Ω(t, x) = t²`, which has
zeros, does not give a Lorentzian metric.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

open LorentzianMetric

variable {k k' : ℕ∞ω} {g' : LorentzianMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) k'} {Ω : ℝ × ℝ → ℝ}

/-- The values of a metric conformal to that of Minkowski `ℝ^{1+1}`. -/
theorem apply_eq_of_minkowski (h : (minkowskiMetric ℝ k).IsConformalChange g' Ω)
    (p v w : ℝ × ℝ) : g' p v w = Ω p ^ 2 * (-(v.1 * w.1) + inner ℝ v.2 w.2) :=
  (h.apply_eq p v w).trans (congrArg _ (minkowskiMetric_apply_eq_inner p v w))

/-- For every conformal factor `Ω` the length of the segment from `(0, x)` to `(1, x)` is
`∫₀¹ Ω(t, x) dt`. -/
theorem lorentzianLength_time_segment
    (h : (minkowskiMetric ℝ k).IsConformalChange g' Ω) (x : ℝ) :
    lorentzianLength g' (fun t ↦ (t, x)) 0 1 = ∫ t in (0 : ℝ)..1, Ω (t, x) := by
  rw [h.lorentzianLength_eq]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hd : curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ ↦ (t, x)) t = ((1, 0) : ℝ × ℝ) := by
    rw [curveVelocity_eq_deriv]
    have h : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact h.deriv
  rw [hd, minkowskiMetric_apply_eq_inner]
  simp

/-- For `Ω(t, x) = e^x` the null vector `(1, 1)` stays null. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun p ↦ Real.exp p.2) (p : ℝ × ℝ) :
    g' p ((1, 1) : ℝ × ℝ) ((1, 1) : ℝ × ℝ) = 0 :=
  (apply_eq_of_minkowski h p _ _).trans (by simp)

/-- For `Ω(t, x) = e^x` the timelike vector `(1, 0)` has square `-e^{2x}`. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun p ↦ Real.exp p.2) (p : ℝ × ℝ) :
    g' p ((1, 0) : ℝ × ℝ) ((1, 0) : ℝ × ℝ) = -Real.exp (2 * p.2) :=
  (apply_eq_of_minkowski h p _ _).trans (by simp [two_mul, Real.exp_add, sq])

/-- For `Ω(t, x) = e^x` the segment from `(0, 0)` to `(1, 0)` keeps its length `1`. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun p ↦ Real.exp p.2) :
    lorentzianLength g' (fun t ↦ (t, 0)) 0 1 = 1 := by
  simp [lorentzianLength_time_segment h]

/-- For `Ω(t, x) = e^x` the segment from `(0, 1)` to `(1, 1)`, of length `1` for `g`, has
length `e`. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun p ↦ Real.exp p.2) :
    lorentzianLength g' (fun t ↦ (t, 1)) 0 1 = Real.exp 1 := by
  simp [lorentzianLength_time_segment h]

/-- For `ĝ = 4 g`, that is `Ω = 2`, the segment from `(0, 0)` to `(1, 0)` has length `2`. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun _ ↦ 2) :
    lorentzianLength g' (fun t ↦ (t, 0)) 0 1 = 2 := by
  simp [lorentzianLength_time_segment h]

/-- For `ĝ = 4 g` the vector `(1, 1)` stays null. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun _ ↦ 2) (p : ℝ × ℝ) :
    g' p ((1, 1) : ℝ × ℝ) ((1, 1) : ℝ × ℝ) = 0 :=
  (apply_eq_of_minkowski h p _ _).trans (by simp)

/-- The factor `Ω(t, x) = t²` is not allowed: it vanishes at `t = 0`, where `Ω² g` is
degenerate. No Lorentzian metric is `Ω² g` there. -/
example : ¬∃ g' : LorentzianMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) k', ∀ (p : ℝ × ℝ) (v w : ℝ × ℝ),
    g' p v w = (p.1 ^ 2) ^ 2 * minkowskiMetric ℝ k p v w := by
  rintro ⟨g', hg'⟩
  obtain ⟨v, hv⟩ := (g'.isLorentzian (0, 0)).exists_apply_self_neg
  rw [ContinuousLinearMap.toBilinForm_apply] at hv
  exact hv.ne ((hg' (0, 0) v v).trans (by simp))

end TauCeti.Manifold
