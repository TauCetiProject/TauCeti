/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Support
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong measurability of radial Burkholder supports

The affine supporting vectors of the radial Burkholder function preserve strong
measurability under composition, without separability assumptions on the Hilbert spaces.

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

end MeasureTheory
