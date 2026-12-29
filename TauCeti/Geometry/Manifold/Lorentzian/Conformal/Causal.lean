/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Causal.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Conformal.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Inextendible.Basic

/-!
# Conformal invariance of causal curves and of the causal relations

Let `ĝ = Ω² g` be a conformal change of a Lorentzian metric `g`, `Ω > 0`, and transport the time
orientation `τ` of `g` to `ĝ` by `TauCeti.Manifold.LorentzianMetric.TimeOrientation.conformal`. The
future-directed causal and timelike vectors are the same for both metrics, so every class of
future-directed curves is too: the piecewise `C¹` and the Lipschitz timelike and causal curves, on
compact intervals and on arbitrary parameter sets, and the inextendible ones. Hence the
chronological and causal futures and pasts of every point agree. For past-directed curves replace
`τ` by `-τ`, which the transport respects.

The metrics may be of any classes `C^k`, continuous metrics included, and no derivative of `Ω`
enters.

## Main results

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`:

* `isFutureTimelikeCurve_conformal_iff`, `isFutureCausalPiecewiseC1Curve_conformal_iff`,
  `isFutureCausalCurve_conformal_iff` and `isFutureTimelikeLipschitzCurve_conformal_iff`: curves on
  compact intervals.
* `isFutureTimelikeCurveOn_conformal_iff`, `isFutureCausalCurveOn_conformal_iff`,
  `isInextendibleTimelikeCurve_conformal_iff` and `isInextendibleCausalCurve_conformal_iff`: curves
  on arbitrary parameter sets and inextendible curves.
* `chronologicalFuture_conformal`, `causalFuture_conformal`, `chronologicalPast_conformal` and
  `causalPast_conformal`: equality of `I^±` and `J^±`.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019).
-/

public section

open Set
open scoped ContDiff

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k k' : ℕ∞ω}
  {g : LorentzianMetric I M k} {g' : LorentzianMetric I M k'} {Ω : M → ℝ}
  {τ : g.TimeOrientation} (h : g.IsConformalChange g' Ω) {γ : ℝ → M} {a b : ℝ} {s : Set ℝ} {p : M}

/-! ### Curves on compact intervals -/

/-- **A conformal change keeps the future-directed timelike piecewise `C¹` curves.** -/
@[simp]
theorem isFutureTimelikeCurve_conformal_iff :
    (τ.conformal h).IsFutureTimelikeCurve γ a b ↔ τ.IsFutureTimelikeCurve γ a b := by
  simp only [isFutureTimelikeCurve_iff, isFutureTimelike_conformal_iff]

/-- **A conformal change keeps the future-directed causal piecewise `C¹` curves.** -/
@[simp]
theorem isFutureCausalPiecewiseC1Curve_conformal_iff :
    (τ.conformal h).IsFutureCausalPiecewiseC1Curve γ a b ↔
      τ.IsFutureCausalPiecewiseC1Curve γ a b := by
  simp only [isFutureCausalPiecewiseC1Curve_iff, isFutureCausal_conformal_iff]

/-- **A conformal change keeps the future-directed causal curves.** -/
@[simp]
theorem isFutureCausalCurve_conformal_iff :
    (τ.conformal h).IsFutureCausalCurve γ a b ↔ τ.IsFutureCausalCurve γ a b := by
  simp only [isFutureCausalCurve_iff, isFutureCausal_conformal_iff]

/-- **A conformal change keeps the future-directed timelike Lipschitz curves.** -/
@[simp]
theorem isFutureTimelikeLipschitzCurve_conformal_iff :
    (τ.conformal h).IsFutureTimelikeLipschitzCurve γ a b ↔
      τ.IsFutureTimelikeLipschitzCurve γ a b := by
  simp only [isFutureTimelikeLipschitzCurve_iff, isFutureTimelike_conformal_iff]

/-! ### Curves on arbitrary parameter sets and inextendible curves -/

/-- A conformal change keeps the future-directed timelike curves on a parameter set. -/
@[simp]
theorem isFutureTimelikeCurveOn_conformal_iff :
    (τ.conformal h).IsFutureTimelikeCurveOn γ s ↔ τ.IsFutureTimelikeCurveOn γ s := by
  simp only [isFutureTimelikeCurveOn_iff, isFutureTimelikeCurve_conformal_iff]

/-- A conformal change keeps the future-directed causal curves on a parameter set. -/
@[simp]
theorem isFutureCausalCurveOn_conformal_iff :
    (τ.conformal h).IsFutureCausalCurveOn γ s ↔ τ.IsFutureCausalCurveOn γ s := by
  simp only [isFutureCausalCurveOn_iff, isFutureCausalCurve_conformal_iff]

/-- **A conformal change keeps the inextendible timelike curves.** -/
@[simp]
theorem isInextendibleTimelikeCurve_conformal_iff :
    (τ.conformal h).IsInextendibleTimelikeCurve γ s ↔ τ.IsInextendibleTimelikeCurve γ s :=
  ⟨fun ⟨ho, hγ, hf, hp⟩ ↦ ⟨ho, (isFutureTimelikeCurveOn_conformal_iff h).mp hγ, hf, hp⟩,
    fun ⟨ho, hγ, hf, hp⟩ ↦ ⟨ho, (isFutureTimelikeCurveOn_conformal_iff h).mpr hγ, hf, hp⟩⟩

/-- **A conformal change keeps the inextendible causal curves.** -/
@[simp]
theorem isInextendibleCausalCurve_conformal_iff :
    (τ.conformal h).IsInextendibleCausalCurve γ s ↔ τ.IsInextendibleCausalCurve γ s :=
  ⟨fun ⟨ho, hγ, hf, hp⟩ ↦ ⟨ho, (isFutureCausalCurveOn_conformal_iff h).mp hγ, hf, hp⟩,
    fun ⟨ho, hγ, hf, hp⟩ ↦ ⟨ho, (isFutureCausalCurveOn_conformal_iff h).mpr hγ, hf, hp⟩⟩

/-! ### Chronological and causal futures and pasts -/

/-- **A conformal change keeps the chronological future**: `I⁺(p)` is the same for both metrics. -/
@[simp]
theorem chronologicalFuture_conformal :
    (τ.conformal h).chronologicalFuture p = τ.chronologicalFuture p := by
  ext q
  simp only [mem_chronologicalFuture_iff, isFutureTimelikeCurve_conformal_iff]

/-- **A conformal change keeps the causal future**: `J⁺(p)` is the same for both metrics. -/
@[simp]
theorem causalFuture_conformal : (τ.conformal h).causalFuture p = τ.causalFuture p := by
  ext q
  simp only [mem_causalFuture_iff, isFutureCausalCurve_conformal_iff]

/-- **A conformal change keeps the chronological past**: `I⁻(p)` is the same for both metrics. -/
@[simp]
theorem chronologicalPast_conformal :
    (τ.conformal h).chronologicalPast p = τ.chronologicalPast p := by
  ext q
  simp only [mem_chronologicalPast_iff, chronologicalFuture_conformal]

/-- **A conformal change keeps the causal past**: `J⁻(p)` is the same for both metrics. -/
@[simp]
theorem causalPast_conformal : (τ.conformal h).causalPast p = τ.causalPast p := by
  ext q
  simp only [mem_causalPast_iff, causalFuture_conformal]

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
