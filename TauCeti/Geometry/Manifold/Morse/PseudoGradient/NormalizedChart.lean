/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic

/-!
# Disjoint linear Morse charts of an adapted pseudo-gradient

An adapted pseudo-gradient `X` of `f` is linear in a Morse chart at each critical point. At finitely
many critical points these charts can be taken with pairwise disjoint sources, by restricting them
to open sets separating the points. The targets of their normalized charts
(`TauCeti.MorseChart.normalizedChart`) are neighbourhoods of `0`, so for all small `ε > 0` they
contain the closed ball of radius `√(2ε)`. These are the charts in which the cells attached on
crossing a critical level are read off, simultaneously at all critical points of the level.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_pairwise_disjoint_linear_morseCharts`: Morse charts with
  pairwise disjoint sources at finitely many critical points, in which `X` is linear, and whose
  normalized targets contain the closed ball of radius `√(2ε)` for all small `ε > 0`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.1.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **Disjoint linear Morse charts at finitely many critical points.** Let `C` be a finite set of
critical points. There are Morse charts at the points of `C` in which `X` is linear, with pairwise
disjoint sources, such that for all small `ε > 0` the targets of all normalized charts contain the
closed ball of radius `√(2ε)`. -/
theorem exists_pairwise_disjoint_linear_morseCharts (hX : IsAdaptedPseudoGradient f X)
    {C : Set M} (hC : C.Finite) (hCc : C ⊆ criticalPoints 𝓘(ℝ, E) f) :
    ∃ φ : ∀ p : C, MorseChart E f p,
      (∀ p, ∀ y ∈ (φ p).toChart.source,
        (φ p).coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ p).toChart y (X y)) =
          fun i ↦ -((φ p).weight i * (φ p).coord ((φ p).toChart y) i)) ∧
      Pairwise (Disjoint on fun p ↦ (φ p).toChart.source) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p, closedBall 0 √(2 * ε) ⊆ (φ p).normalizedChart.target := by
  obtain ⟨W, hW, hdisj⟩ := hC.t2_separation
  choose φ hφ using fun p : C ↦
    hX.exists_morseChart p (mem_criticalPoints_iff_mfderiv_eq_zero.1 (hCc p.property))
  have := hC.to_subtype
  refine ⟨fun p ↦ (φ p).restr (hW p).2 (hW p).1, fun p ↦
    (φ p).coord_mfderiv_restr (hφ p) (hW p).2 (hW p).1 fun _ _ ↦ rfl, fun p q hpq ↦ ?_,
    eventually_all.2 fun p ↦ ?_⟩
  · simp only [Function.onFun, MorseChart.restr_source]
    exact (hdisj p.property q.property (Subtype.coe_injective.ne hpq)).mono inter_subset_right
      inter_subset_right
  · -- The radius `√(2ε)` tends to `0`, and the target is a neighbourhood of `0`.
    set ψ := ((φ p).restr (hW p).2 (hW p).1).normalizedChart
    have h0 : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈ ψ.target := by
      rw [← ((φ p).restr (hW p).2 (hW p).1).normalizedChart_apply_self]
      have hψs : ψ.source = _ := MorseChart.normalizedChart_source _
      refine ψ.map_source' ?_
      rw [hψs]
      exact MorseBottChart.mem_source _
    obtain ⟨r, hr, hrψ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ψ.open_target.mem_nhds h0)
    have hlim : Tendsto (fun ε : ℝ ↦ √(2 * ε)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ ↦ √(2 * ε) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually_le_const hr] with ε hε
    exact (closedBall_subset_closedBall hε).trans hrψ

end IsAdaptedPseudoGradient

end TauCeti
