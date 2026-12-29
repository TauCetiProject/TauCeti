/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Lower semicontinuity of Carathéodory integral functionals on Lp

Let `Φ : α → F → ℝ` be a Carathéodory integrand on a measure space `(α, μ)`: for every `z : F`,
`x ↦ Φ x z` is almost everywhere strongly measurable for a measure `ν ≪ μ`, and for `ν`-almost
every `x`, `z ↦ Φ x z` is continuous. This file proves that the extended nonnegative integral

`u ↦ ∫⁻ x, ENNReal.ofReal (Φ x (u x)) ∂ν`

is lower semicontinuous in the norm topology of `Lp F p μ` (`1 ≤ p`), via almost-everywhere
convergent subsequences and Fatou's lemma. When `Φ x` is convex on `Set.univ` for `ν`-almost every
`x`, the sublevel sets of this functional are convex, and hence the functional is lower
semicontinuous in the weak topology of `Lp F p μ`.

This generalizes the autonomous case in `TauCeti.MeasureTheory.Function.Lp.Integral.Functional`
(which specializes these theorems to autonomous integrands) to space-dependent integrands, without
assuming integrability of the integrand or separability of `F`.

## Main declarations

* `MeasureTheory.Measure.AbsolutelyContinuous.aemeasurable_ofReal_apply_Lp`: almost-everywhere
  measurability of `x ↦ ENNReal.ofReal (Φ x (u x))` for `u : Lp F p μ`.
* `MeasureTheory.Measure.AbsolutelyContinuous.lowerSemicontinuous_lintegral_ofReal_apply_Lp`: norm
  lower semicontinuity on `Lp F p μ`.
* `MeasureTheory.Measure.AbsolutelyContinuous.convex_setOf_lintegral_ofReal_apply_Lp_le`: convexity
  of sublevel sets for convex Carathéodory integrands.
*
  `MeasureTheory.Measure.AbsolutelyContinuous.lowerSemicontinuous_lintegral_ofReal_apply_toWeakSpace_symm`:
  weak lower semicontinuity on `WeakSpace ℝ (Lp F p μ)`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2011, Corollary 3.9.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure.AbsolutelyContinuous

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {μ ν : Measure α} {p : ℝ≥0∞} {Φ : α → F → ℝ}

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
    LowerSemicontinuous (fun u : Lp F p μ ↦ ∫⁻ x, ENNReal.ofReal (Φ x (u x)) ∂ν) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  apply isSeqClosed_iff_isClosed.mp
  intro u v hu huv
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  have hsν := hν.ae_le hs
  have hmeas (n : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (Φ x (u (s n) x))) ν :=
    hν.aemeasurable_ofReal_apply_Lp (u (s n)) hΦ_meas (hΦ_cont.mono fun _ h ↦ h.continuousAt)
  calc
    ∫⁻ x, ENNReal.ofReal (Φ x (v x)) ∂ν =
        ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (Φ x (u (s n) x))) atTop ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hsν, hΦ_cont] with x hx hcx
      exact ((ENNReal.continuous_ofReal.comp hcx).continuousAt.tendsto.comp hx).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (Φ x (u (s n) x)) ∂ν) atTop :=
      lintegral_liminf_le' hmeas
    _ ≤ c := liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ hu (s n))

/-- Sublevel sets of the extended integral of the positive part of a convex Carathéodory
integrand are convex. No integrability assumption on the integrand is required. -/
theorem convex_setOf_lintegral_ofReal_apply_Lp_le [NormedSpace ℝ F]
    (hν : ν ≪ μ) (hΦ_meas : ∀ z, AEStronglyMeasurable (fun x ↦ Φ x z) ν)
    (hΦ_cont : ∀ᵐ x ∂ν, Continuous (Φ x)) (hΦ_conv : ∀ᵐ x ∂ν, ConvexOn ℝ univ (Φ x))
    (c : ℝ≥0∞) :
    Convex ℝ {u : Lp F p μ | ∫⁻ x, ENNReal.ofReal (Φ x (u x)) ∂ν ≤ c} := by
  intro u hu v hv a b ha hb hab
  have hmeas (w : Lp F p μ) : AEMeasurable (fun x ↦ ENNReal.ofReal (Φ x (w x))) ν :=
    hν.aemeasurable_ofReal_apply_Lp w hΦ_meas (hΦ_cont.mono fun _ h ↦ h.continuousAt)
  have hpoint : ∀ᵐ x ∂ν,
      ENNReal.ofReal (Φ x ((a • u + b • v) x)) ≤
        ENNReal.ofReal a * ENNReal.ofReal (Φ x (u x)) +
          ENNReal.ofReal b * ENNReal.ofReal (Φ x (v x)) := by
    filter_upwards [hν.ae_le (Lp.coeFn_add (a • u) (b • v)),
      hν.ae_le (Lp.coeFn_smul a u), hν.ae_le (Lp.coeFn_smul b v), hΦ_conv]
      with x hx hxu hxv hcx
    simp only [Pi.add_apply, Pi.smul_apply] at hx hxu hxv
    rw [hx, hxu, hxv]
    calc
      ENNReal.ofReal (Φ x (a • u x + b • v x)) ≤
          ENNReal.ofReal (a * Φ x (u x) + b * Φ x (v x)) :=
        ENNReal.ofReal_le_ofReal (hcx.2 (mem_univ _) (mem_univ _) ha hb hab)
      _ ≤ ENNReal.ofReal (a * Φ x (u x)) + ENNReal.ofReal (b * Φ x (v x)) :=
        ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  calc
    ∫⁻ x, ENNReal.ofReal (Φ x ((a • u + b • v) x)) ∂ν ≤
        ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (Φ x (u x)) +
          ENNReal.ofReal b * ENNReal.ofReal (Φ x (v x)) ∂ν := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (Φ x (u x)) ∂ν) +
        ENNReal.ofReal b * (∫⁻ x, ENNReal.ofReal (Φ x (v x)) ∂ν) := by
      rw [lintegral_add_left' ((hmeas u).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal a * c + ENNReal.ofReal b * c := by gcongr <;> assumption
    _ = c := by rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab]; simp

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
