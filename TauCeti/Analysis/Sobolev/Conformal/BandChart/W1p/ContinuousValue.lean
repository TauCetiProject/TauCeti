/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Analysis.Sobolev.Cylinder.W1p

/-!
# The continuous representative of a transferred section

Let `Φ` be a conformal band chart of an open set `U ⊆ ℝ × ℝ`, with chart `φ`, let `ρ` be a weight of
bounded geometry on `U`, and let `2 < p < ∞`. The transfer along the chart with a cutoff `β`
(`TauCeti.ConformalBandChart.transferW1p`) carries `W^{1,p}(ℝ × S¹, V)` to `W^{1,p}_0(U, V)`, and
elements of both spaces have continuous representatives
(`TauCeti.CylinderSobolev.continuousValue`, `TauCeti.ConformalSobolev.continuousValue`). On test
sections the transfer of `ξ` is `β · (ξ ∘ ψ)`, with `ψ` the band coordinates. This file checks that
the same formula holds for the continuous representative of every element of `W^{1,p}(ℝ × S¹, V)`:
at the point `φ(ζ)` the transfer of `x` has the value `β(φ(ζ)) x(ζ)`
(`TauCeti.ConformalBandChart.continuousValue_transferW1p_chart`).

Conditions on the values of a section at a point of an end, such as those which normalize the
solutions of a gluing problem, are read on the cylinder in this way.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ β : ℝ × ℝ → ℝ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On the jet of a test section `ξ` of the cylinder, the transfer along the chart is the jet of the
transferred test section `β · (ξ ∘ ψ)`. -/
@[simp]
theorem transferW1p_toW1p (hρ : ConformalSobolev.IsWeight U ρ) (hp : p ≠ ∞)
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    (ξ : CylinderSobolev.testSection V) :
    Φ.transferW1p hρ hp hψ hβ hβU hN (CylinderSobolev.toW1p p ξ) =
      ConformalSobolev.toW1p p hρ ⟨Φ.transferSection β ξ,
        Φ.transferSection_mem_testSection hβ hβU ξ.property
          (hψ ξ (CylinderSobolev.mem_testSection_iff.1 ξ.property).1
            (CylinderSobolev.mem_testSection_iff.1 ξ.property).2.1)⟩ := by
  obtain ⟨hξ2, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  refine Subtype.ext (Lp.ext ?_)
  rw [coe_transferW1p, StripSobolev.coe_toJetClosure, ConformalSobolev.coe_toW1p]
  exact (Φ.areaTransfer_jetLp_ae_eq hρ hp (hβ.of_le one_le_two) hN ξ
    fun z hz ↦ (hψ ξ hξ2 hξp z hz).differentiableAt two_ne_zero).trans
      (ConformalSobolev.coeFn_jetLp p hρ ⟨_, _⟩).symm

/-- **The value of a transferred section.** For `2 < p < ∞` and a weight of bounded geometry on
`U`, the continuous representative of the transfer of `x ∈ W^{1,p}(ℝ × S¹, V)` along the chart `φ`
has the value `β(φ(ζ)) x(ζ)` at `φ(ζ)`, with `x(ζ)` the value of the continuous representative of
`x`. -/
theorem continuousValue_transferW1p_chart [CompleteSpace V]
    (hρ : ConformalSobolev.HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    (x : CylinderSobolev.W1p V p) (ζ : ℝ × ℝ) :
    ConformalSobolev.continuousValue p hρ (Φ.transferW1p hρ.isWeight hpt hψ hβ hβU hN x)
        (Φ.chart ζ) =
      β (Φ.chart ζ) • CylinderSobolev.continuousValue p x ζ := by
  refine StripSobolev.jetClosure_induction (isClosed_eq ?_ ?_) (fun ξ ↦ ?_) x
  · exact (BoundedContinuousFunction.evalCLM ℝ (Φ.chart ζ)).continuous.comp
      ((ConformalSobolev.continuousValue p hρ).continuous.comp
        (Φ.transferW1p hρ.isWeight hpt hψ hβ hβU hN).continuous)
  · exact (CylinderSobolev.continuous_eval_const_continuousValue ζ).const_smul _
  · rw [Φ.transferW1p_toW1p, ConformalSobolev.coe_continuousValue_toW1p hρ hp hpt,
      CylinderSobolev.coe_continuousValue_toW1p hp hpt,
      Submodule.coe_mk, Φ.transferSection_of_ne _ _ (Φ.chart_ne_center ζ),
      Φ.apply_bandCoord_chart (CylinderSobolev.mem_testSection_iff.1 ξ.property).2.1]

end TauCeti.ConformalBandChart
