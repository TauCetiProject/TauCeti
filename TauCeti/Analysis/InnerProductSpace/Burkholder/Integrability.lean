/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Support
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability and integrability of radial Burkholder supports

The affine supporting vectors of the radial Burkholder function preserve strong
measurability under composition. The radial function evaluated on two Lᵖ variables is
integrable for finite p ≥ 1, including on infinite measure spaces. These properties allow
one to integrate the supporting inequality after localizing its vectors to bounded sets.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–353.
-/

public section

open MeasureTheory Set

namespace MeasureTheory

section Support

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : Ω → H} {g : Ω → K}

/-- The radial Burkholder supporting vectors preserve strong measurability, with no
separability assumption on the Hilbert spaces. -/
theorem StronglyMeasurable.burkholderSlope (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (p : ℝ) :
    StronglyMeasurable (fun ω ↦ TauCeti.burkholderSlope p (f ω) (g ω)) := by
  simp_rw [TauCeti.burkholderSlope_def]
  by_cases hp : p = 2
  · simp only [ite_eq_left hp]
    exact (hf.const_smul _).prodMk (hg.const_smul _)
  simp only [ite_eq_right hp]
  suffices hs : StronglyMeasurable (fun ω ↦ ∫ t in Ioi (0 : ℝ),
      t ^ (p - 2) • TauCeti.osekSlope p (t⁻¹ • f ω) (t⁻¹ • g ω)) from
      hs.const_smul (if p < 2 then p ^ (3 - p) * (2 - p) / 2
        else p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2 : ℝ)
  apply StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))
    (f := fun z : Ω × ℝ ↦ z.2 ^ (p - 2) •
      TauCeti.osekSlope p (z.2⁻¹ • f z.1) (z.2⁻¹ • g z.1))
  have hf' : StronglyMeasurable (fun x : Ω × ℝ ↦ x.2⁻¹ • f x.1) :=
    measurable_snd.inv.stronglyMeasurable.smul (hf.comp_measurable measurable_fst)
  have hg' : StronglyMeasurable (fun x : Ω × ℝ ↦ x.2⁻¹ • g x.1) :=
    measurable_snd.inv.stronglyMeasurable.smul (hg.comp_measurable measurable_fst)
  have hw : StronglyMeasurable (fun z : Ω × ℝ ↦
      TauCeti.osekSlope p (z.2⁻¹ • f z.1) (z.2⁻¹ • g z.1)) := by
    simp_rw [TauCeti.osekSlope_def]
    split_ifs with hp'
    · exact StronglyMeasurable.ite (by measurability)
        ((hf'.const_smul _).prodMk (hg'.const_smul _))
        (((hf'.norm.measurable.const_div _).stronglyMeasurable.smul hf').prodMk
          stronglyMeasurable_const)
    · exact StronglyMeasurable.ite (by measurability) stronglyMeasurable_const
        ((hf'.const_smul _).prodMk
          ((measurable_const.sub (hg'.norm.measurable.const_div _)).stronglyMeasurable.smul hg'))
  exact (by fun_prop : StronglyMeasurable (fun z : Ω × ℝ ↦ z.2 ^ (p - 2))).smul hw

end Support

section Radial

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedAddCommGroup K] {f : Ω → H} {g : Ω → K}

/-- The radial Burkholder function of two Lᵖ variables is integrable at every finite
real exponent p ≥ 1. The underlying measure need not be finite. -/
theorem MemLp.integrable_burkholderU {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (.ofReal p) μ) (hg : MemLp g (.ofReal p) μ) :
    Integrable (fun ω ↦ TauCeti.burkholderU p ‖f ω‖ ‖g ω‖) μ := by
  let b := max p (Real.conjExponent p) - 1
  let a := p * (1 - 1 / max p (Real.conjExponent p)) ^ (p - 1)
  have hb : 0 ≤ b := by dsimp [b]; exact sub_nonneg.mpr (le_max_of_le_left hp)
  have hm := (hf.norm.add hg.norm).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), Real.norm_eq_abs, Pi.add_apply,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hm
  refine (hm.const_mul (|a| * (1 + b))).mono' ?_ (.of_forall fun ω ↦ ?_)
  · simp only [TauCeti.burkholderU_def]
    have hfm := hf.aestronglyMeasurable
    have hgm := hg.aestronglyMeasurable
    fun_prop (disch := linarith)
  · have hs : 0 ≤ ‖f ω‖ + ‖g ω‖ := by positivity
    have hl : |‖g ω‖ - b * ‖f ω‖| ≤ (1 + b) * (‖f ω‖ + ‖g ω‖) := by
      calc
        _ ≤ |‖g ω‖| + |b * ‖f ω‖| := abs_sub _ _
        _ = ‖g ω‖ + b * ‖f ω‖ := by simp [abs_of_nonneg, hb]
        _ ≤ _ := by nlinarith [norm_nonneg (f ω), norm_nonneg (g ω)]
    rw [TauCeti.burkholderU_def, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hs _)]
    calc
      _ ≤ |a| * ((1 + b) * (‖f ω‖ + ‖g ω‖)) * (‖f ω‖ + ‖g ω‖) ^ (p - 1) := by
        gcongr
      _ = |a| * (1 + b) * ((‖f ω‖ + ‖g ω‖) ^ (p - 1) * (‖f ω‖ + ‖g ω‖)) := by ring
      _ = |a| * (1 + b) * (‖f ω‖ + ‖g ω‖) ^ p := by
        rw [← Real.rpow_add_one' hs (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]

end Radial

end MeasureTheory
