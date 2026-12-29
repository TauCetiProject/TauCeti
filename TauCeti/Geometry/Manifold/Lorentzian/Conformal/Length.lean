/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Conformal.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Length.Basic

/-!
# Lorentzian length under conformal changes

For a conformal change `ĝ = Ω² g` of a Lorentzian metric, `Ω > 0`, the length of a curve is

`L_ĝ(γ) = ∫ Ω(γ t) √(-g(γ' t, γ' t)) dt`,

and `L_ĝ(γ) = c L_g(γ)` for a constant factor `Ω = c`. So the length, unlike the causal relations,
is not determined by the light cones: on Minkowski `ℝ^{1+1}` with `Ω(t, x) = e^x` the segments from
`(0, 0)` to `(1, 0)` and from `(0, 1)` to `(1, 1)` keep their timelike character, but their lengths
`1` and `1` become `1` and `e`; see `TauCeti.Geometry.Manifold.Lorentzian.Conformal.Minkowski`.

## Main results

* `TauCeti.Manifold.LorentzianMetric.IsConformalChange.lorentzianLength_eq`: the length formula.
* `TauCeti.Manifold.LorentzianMetric.IsConformalChange.lorentzianLength_eq_mul`: constant factors.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

namespace LorentzianMetric.IsConformalChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k k' : ℕ∞ω}
  {g : LorentzianMetric I M k} {g' : LorentzianMetric I M k'} {Ω : M → ℝ}

/-- **The Lorentzian length for `g' = Ω² g`** is `∫ Ω(γ t) √(-g(γ' t, γ' t)) dt`. -/
theorem lorentzianLength_eq (h : g.IsConformalChange g' Ω) (γ : ℝ → M) (a b : ℝ) :
    lorentzianLength g' γ a b =
      ∫ t in a..b, Ω (γ t) * √(-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) := by
  rw [lorentzianLength_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [h.apply_eq, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (h.pos _).le]

/-- **For a constant conformal factor `c`** the Lorentzian length is multiplied by `c`. -/
theorem lorentzianLength_eq_mul {c : ℝ} (h : g.IsConformalChange g' fun _ ↦ c) (γ : ℝ → M)
    (a b : ℝ) : lorentzianLength g' γ a b = c * lorentzianLength g γ a b := by
  rw [h.lorentzianLength_eq, lorentzianLength_def, intervalIntegral.integral_const_mul]

end LorentzianMetric.IsConformalChange

end TauCeti.Manifold
