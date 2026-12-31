/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import Mathlib.Analysis.Convex.NNReal
import TauCeti.Analysis.Convex.ENNReal

/-!
# Lower semicontinuity of Carathéodory integral functionals on Lp

Let `Ψ : α → F → ℝ≥0∞` be an integrand on a measure space `(α, μ)` and let `ν ≪ μ` be a measure such
that `x ↦ Ψ x (u x)` is `ν`-almost everywhere measurable for every `u : Lp F p μ`. If `Ψ x` is lower
semicontinuous for `ν`-almost every `x`, then the extended nonnegative integral
`u ↦ ∫⁻ x, Ψ x (u x) ∂ν` is lower semicontinuous in the norm topology of `Lp F p μ` (`1 ≤ p`), via
almost-everywhere convergent subsequences and Fatou's lemma. If `Ψ x` is convex on `Set.univ` for
`ν`-almost every `x`, with weights in `ℝ≥0`, then so is the functional; if both hold, it is lower
semicontinuous in the weak topology of `Lp F p μ`. The integrand may take the value `∞`, as does
`t ↦ t⁻¹` extended by `∞` to `t ≤ 0`.

The main example is the positive part of a real Carathéodory integrand. Let `Φ : α → F → ℝ` be a
Carathéodory integrand on a measure space `(α, μ)`: for every `z : F`, `x ↦ Φ x z` is almost
everywhere strongly measurable for a measure `ν ≪ μ`, and for `ν`-almost every `x`, `z ↦ Φ x z` is
continuous. Then the extended nonnegative integral

`u ↦ ∫⁻ x, ENNReal.ofReal (Φ x (u x)) ∂ν`

is lower semicontinuous in the norm topology of `Lp F p μ` (`1 ≤ p`). When `Φ x` is convex on
`Set.univ` for `ν`-almost every `x`, the sublevel sets of this functional are convex, and the
functional is lower semicontinuous in the weak topology of `Lp F p μ`.

This generalizes the autonomous case in `TauCeti.MeasureTheory.Function.Lp.Integral.Functional`
(which specializes these theorems to autonomous integrands) to space-dependent integrands, without
assuming integrability of the integrand or separability of `F`.

## Main declarations

* `MeasureTheory.Measure.AbsolutelyContinuous.lowerSemicontinuous_lintegral_apply_Lp`: norm lower
  semicontinuity on `Lp F p μ` for a lower semicontinuous `ℝ≥0∞`-valued integrand.
* `MeasureTheory.Measure.AbsolutelyContinuous.convexOn_lintegral_apply_Lp`: convexity of the
  functional for a convex `ℝ≥0∞`-valued integrand.
* `MeasureTheory.Measure.AbsolutelyContinuous.lowerSemicontinuous_lintegral_apply_toWeakSpace_symm`:
  weak lower semicontinuity on `WeakSpace ℝ (Lp F p μ)` for an `ℝ≥0∞`-valued integrand that is
  convex and lower semicontinuous.
* `MeasureTheory.Measure.AbsolutelyContinuous.aemeasurable_ofReal_apply_Lp`: almost-everywhere
  measurability of `x ↦ ENNReal.ofReal (Φ x (u x))` for `u : Lp F p μ`.
* `MeasureTheory.Measure.AbsolutelyContinuous.lowerSemicontinuous_lintegral_ofReal_apply_Lp`: norm
  lower semicontinuity on `Lp F p μ`.
* `MeasureTheory.Measure.AbsolutelyContinuous.convex_setOf_lintegral_ofReal_apply_Lp_le`: convexity
  of sublevel sets for convex Carathéodory integrands.
* `MeasureTheory.Measure.AbsolutelyContinuous.lowerSemicontinuous_lintegral_ofReal_apply_toWeakSpace_symm`:
  weak lower semicontinuity on `WeakSpace ℝ (Lp F p μ)`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2011, Corollary 3.9.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure.AbsolutelyContinuous

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {μ ν : Measure α} {p : ℝ≥0∞} {Φ : α → F → ℝ} {Ψ : α → F → ℝ≥0∞}

/-- Let `ν ≪ μ`, and let `Ψ` be an `ℝ≥0∞`-valued integrand that is lower semicontinuous in its
second variable and for which `x ↦ Ψ x (u x)` is `ν`-almost everywhere measurable for every `u` in
`Lp`. Then its integral is norm lower semicontinuous on `Lp`. The integrand may take the value `∞`.
-/
theorem lowerSemicontinuous_lintegral_apply_Lp [Fact (1 ≤ p)] (hν : ν ≪ μ)
    (hΨ_meas : ∀ u : Lp F p μ, AEMeasurable (fun x ↦ Ψ x (u x)) ν)
    (hΨ_lsc : ∀ᵐ x ∂ν, LowerSemicontinuous (Ψ x)) :
    LowerSemicontinuous (fun u : Lp F p μ ↦ ∫⁻ x, Ψ x (u x) ∂ν) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  apply isSeqClosed_iff_isClosed.mp
  intro u v hu huv
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  calc
    ∫⁻ x, Ψ x (v x) ∂ν ≤ ∫⁻ x, liminf (fun n ↦ Ψ x (u (s n) x)) atTop ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hν.ae_le hs, hΨ_lsc] with x hx hlx
      exact (LowerSemicontinuousAt.le_liminf (hlx (v x))).trans (liminf_le_liminf_of_le hx)
    _ ≤ liminf (fun n ↦ ∫⁻ x, Ψ x (u (s n) x) ∂ν) atTop :=
      lintegral_liminf_le' fun n ↦ hΨ_meas (u (s n))
    _ ≤ c := liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ hu (s n))

/-- Let `ν ≪ μ`, and let `Ψ` be an `ℝ≥0∞`-valued integrand that is convex in its second variable and
for which `x ↦ Ψ x (u x)` is `ν`-almost everywhere measurable for every `u` in `Lp`. Then its
integral is convex on `Lp`, with weights in `ℝ≥0`. The integral may be infinite. -/
theorem convexOn_lintegral_apply_Lp [NormedSpace ℝ F] (hν : ν ≪ μ)
    (hΨ_meas : ∀ u : Lp F p μ, AEMeasurable (fun x ↦ Ψ x (u x)) ν)
    (hΨ_conv : ∀ᵐ x ∂ν, ConvexOn ℝ≥0 univ (Ψ x)) :
    ConvexOn ℝ≥0 univ (fun u : Lp F p μ ↦ ∫⁻ x, Ψ x (u x) ∂ν) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  calc
    ∫⁻ x, Ψ x ((a • u + b • v) x) ∂ν ≤ ∫⁻ x, a • Ψ x (u x) + b • Ψ x (v x) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hν.ae_le (Lp.coeFn_add ((a : ℝ) • u) ((b : ℝ) • v)),
        hν.ae_le (Lp.coeFn_smul (a : ℝ) u), hν.ae_le (Lp.coeFn_smul (b : ℝ) v), hΨ_conv]
        with x hx hxu hxv hcx
      simpa only [NNReal.smul_def, hx, hxu, hxv, Pi.add_apply, Pi.smul_apply] using
        hcx.2 (mem_univ (u x)) (mem_univ (v x)) ha hb hab
    _ = a • ∫⁻ x, Ψ x (u x) ∂ν + b • ∫⁻ x, Ψ x (v x) ∂ν := by
      simp only [ENNReal.smul_def, smul_eq_mul]
      rw [lintegral_add_left' ((hΨ_meas u).const_mul _),
        lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top]

/-- Let `ν ≪ μ`, and let `Ψ` be an `ℝ≥0∞`-valued integrand that is convex and lower semicontinuous
in its second variable and for which `x ↦ Ψ x (u x)` is `ν`-almost everywhere measurable for every
`u` in `Lp`. Then its integral is weakly lower semicontinuous on `Lp`. The integrand may take the
value `∞`. -/
theorem lowerSemicontinuous_lintegral_apply_toWeakSpace_symm [Fact (1 ≤ p)] [NormedSpace ℝ F]
    (hν : ν ≪ μ) (hΨ_meas : ∀ u : Lp F p μ, AEMeasurable (fun x ↦ Ψ x (u x)) ν)
    (hΨ_lsc : ∀ᵐ x ∂ν, LowerSemicontinuous (Ψ x))
    (hΨ_conv : ∀ᵐ x ∂ν, ConvexOn ℝ≥0 univ (Ψ x)) :
    LowerSemicontinuous (fun u : WeakSpace ℝ (Lp F p μ) ↦
      ∫⁻ x, Ψ x ((toWeakSpace ℝ (Lp F p μ)).symm u x) ∂ν) := by
  exact QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
    (fun c ↦ NNReal.convex_iff.mp ((hν.convexOn_lintegral_apply_Lp hΨ_meas hΨ_conv).convex_le c))
    (hν.lowerSemicontinuous_lintegral_apply_Lp hΨ_meas hΨ_lsc)

/-- The positive part of a Carathéodory integrand composed with an `Lp` representative is
almost everywhere measurable for any absolutely continuous measure. -/
theorem aemeasurable_ofReal_apply_Lp (hν : ν ≪ μ) (u : Lp F p μ)
    (hΦ_meas : ∀ z, AEStronglyMeasurable (fun x ↦ Φ x z) ν)
    (hΦ_cont : ∀ᵐ x ∂ν, ContinuousAt (Φ x) (u x)) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (Φ x (u x))) ν :=
  ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    (((Lp.aestronglyMeasurable u).mono_ac hν).apply_of_forall_of_continuousAt
      hΦ_meas hΦ_cont).aemeasurable

/-- The extended integral of the positive part of a Carathéodory integrand is norm lower
semicontinuous on `Lp`. Absolute continuity makes the integral independent of representatives. -/
theorem lowerSemicontinuous_lintegral_ofReal_apply_Lp [Fact (1 ≤ p)]
    (hν : ν ≪ μ) (hΦ_meas : ∀ z, AEStronglyMeasurable (fun x ↦ Φ x z) ν)
    (hΦ_cont : ∀ᵐ x ∂ν, Continuous (Φ x)) :
    LowerSemicontinuous (fun u : Lp F p μ ↦ ∫⁻ x, ENNReal.ofReal (Φ x (u x)) ∂ν) :=
  hν.lowerSemicontinuous_lintegral_apply_Lp (Ψ := fun x z ↦ ENNReal.ofReal (Φ x z))
    (fun u ↦ hν.aemeasurable_ofReal_apply_Lp u hΦ_meas (hΦ_cont.mono fun _ h ↦ h.continuousAt))
    (hΦ_cont.mono fun _ h ↦ (ENNReal.continuous_ofReal.comp h).lowerSemicontinuous)

/-- Sublevel sets of the extended integral of the positive part of a convex Carathéodory
integrand are convex. No integrability assumption on the integrand is required. -/
theorem convex_setOf_lintegral_ofReal_apply_Lp_le [NormedSpace ℝ F]
    (hν : ν ≪ μ) (hΦ_meas : ∀ z, AEStronglyMeasurable (fun x ↦ Φ x z) ν)
    (hΦ_cont : ∀ᵐ x ∂ν, Continuous (Φ x)) (hΦ_conv : ∀ᵐ x ∂ν, ConvexOn ℝ univ (Φ x))
    (c : ℝ≥0∞) :
    Convex ℝ {u : Lp F p μ | ∫⁻ x, ENNReal.ofReal (Φ x (u x)) ∂ν ≤ c} := by
  simpa only [mem_univ, true_and] using NNReal.convex_iff.mp
    ((hν.convexOn_lintegral_apply_Lp (Ψ := fun x z ↦ ENNReal.ofReal (Φ x z))
      (fun u ↦ hν.aemeasurable_ofReal_apply_Lp u hΦ_meas (hΦ_cont.mono fun _ h ↦ h.continuousAt))
      (hΦ_conv.mono fun _ h ↦ h.ennreal_ofReal)).convex_le c)

/-- A convex Carathéodory integrand has weakly lower semicontinuous extended integral on `Lp`.
The value `∞` is allowed, so no integrability or growth assumption is required. -/
theorem lowerSemicontinuous_lintegral_ofReal_apply_toWeakSpace_symm [Fact (1 ≤ p)]
    [NormedSpace ℝ F] (hν : ν ≪ μ) (hΦ_meas : ∀ z, AEStronglyMeasurable (fun x ↦ Φ x z) ν)
    (hΦ_cont : ∀ᵐ x ∂ν, Continuous (Φ x)) (hΦ_conv : ∀ᵐ x ∂ν, ConvexOn ℝ univ (Φ x)) :
    LowerSemicontinuous (fun u : WeakSpace ℝ (Lp F p μ) ↦
      ∫⁻ x, ENNReal.ofReal (Φ x ((toWeakSpace ℝ (Lp F p μ)).symm u x)) ∂ν) := by
  refine QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm (fun c ↦ ?_)
    (hν.lowerSemicontinuous_lintegral_ofReal_apply_Lp hΦ_meas hΦ_cont)
  simpa only [mem_univ, true_and] using
    hν.convex_setOf_lintegral_ofReal_apply_Lp_le hΦ_meas hΦ_cont hΦ_conv c

end MeasureTheory.Measure.AbsolutelyContinuous
