/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Polar factorization of symmetric scalar laws

A scalar law invariant under multiplication by every unit scalar is the law of an independent
Haar unit multiplied by the modulus. Over the reals the unit sphere consists of the two signs;
over the complex numbers it is the circle. Zero coefficients cause no exception: multiplying a
zero radius by any unit still gives zero.

The measure identity `MeasureTheory.Measure.eq_map_norm_mul_unitSphere` gives the factorization.
Its random-variable version `MeasureTheory.AEMeasurable.polar_law` accepts almost everywhere
measurable representatives on any s-finite measure space. The finite-family version keeps the
entire vector of moduli on one factor of a product probability space and all the independent
Haar units on the other.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Section 6.1, pp. 2–8.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Multiplication of a Haar unit by a scalar depends in law only on the scalar's modulus.
No nonzero assumption on the scalar is needed. -/
theorem map_mul_unitSphere_eq_map_norm_mul (ν : Measure (Metric.sphere (0 : 𝕜) 1))
    [IsMulLeftInvariant ν] (a : 𝕜) :
    ν.map (fun u : Metric.sphere (0 : 𝕜) 1 => a * (u : 𝕜)) =
      ν.map (fun u : Metric.sphere (0 : 𝕜) 1 => (‖a‖ : 𝕜) * (u : 𝕜)) := by
  by_cases ha : a = 0
  · simp [ha]
  let u : Metric.sphere (0 : 𝕜) 1 := ⟨a / (‖a‖ : 𝕜), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_div, ha]⟩
  have hau : (‖a‖ : 𝕜) * (u : 𝕜) = a := by
    dsimp [u]
    exact mul_div_cancel₀ _ (by simpa using ha)
  calc
    ν.map (fun v : Metric.sphere (0 : 𝕜) 1 => a * (v : 𝕜)) =
        ν.map ((fun v : Metric.sphere (0 : 𝕜) 1 => (‖a‖ : 𝕜) * (v : 𝕜)) ∘ (u * ·)) := by
      congr 1
      funext v
      simp only [Function.comp_apply, Metric.unitSphere.coe_mul, ← mul_assoc, hau]
    _ = ν.map (fun v : Metric.sphere (0 : 𝕜) 1 => (‖a‖ : 𝕜) * (v : 𝕜)) := by
      rw [← map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self]

/-- A scalar measure invariant under all unit multiplications is the mixture of Haar units
with its modulus distribution. This includes measures with an atom at zero. -/
theorem eq_map_norm_mul_unitSphere (μ : Measure 𝕜) [SFinite μ]
    (ν : Measure (Metric.sphere (0 : 𝕜) 1)) [IsProbabilityMeasure ν] [IsMulLeftInvariant ν]
    (hμ : ∀ u : Metric.sphere (0 : 𝕜) 1, μ.map (fun a => (u : 𝕜) * a) = μ) :
    μ = ((μ.map norm).prod ν).map (fun p => (p.1 : 𝕜) * (p.2 : 𝕜)) := by
  have hleft : (ν.prod μ).map (fun p => (p.1 : 𝕜) * p.2) = μ := by
    have h := map_uncurry_prod_eq_bind_map ν μ
      (f := fun u a => (u : 𝕜) * a) (by fun_prop)
    simp only [Function.uncurry_def] at h
    rw [h]
    simp_rw [hμ]
    simp [bind_const]
  have hpolar : (μ.prod ν).map (fun p => p.1 * (p.2 : 𝕜)) =
      (μ.prod ν).map (fun p => (‖p.1‖ : 𝕜) * (p.2 : 𝕜)) := by
    have h₁ := map_uncurry_prod_eq_bind_map μ ν
      (f := fun a u => a * (u : 𝕜)) (by fun_prop)
    have h₂ := map_uncurry_prod_eq_bind_map μ ν
      (f := fun a u => (‖a‖ : 𝕜) * (u : 𝕜)) (by fun_prop)
    simp only [Function.uncurry_def] at h₁ h₂
    rw [h₁, h₂]
    exact bind_congr_right (.of_forall fun a => map_mul_unitSphere_eq_map_norm_mul ν a)
  calc
    μ = (ν.prod μ).map (fun p => (p.1 : 𝕜) * p.2) := hleft.symm
    _ = (μ.prod ν).map (fun p => p.1 * (p.2 : 𝕜)) := by
      rw [← prod_swap, map_map (by fun_prop) measurable_swap]
      simp [Function.comp_def, mul_comm]
    _ = (μ.prod ν).map (fun p => (‖p.1‖ : 𝕜) * (p.2 : 𝕜)) := hpolar
    _ = ((μ.map norm).prod ν).map (fun p => (p.1 : 𝕜) * (p.2 : 𝕜)) := by
      conv_rhs => rw [← map_id (μ := ν), map_prod_map μ ν measurable_norm measurable_id]
      rw [map_map (by fun_prop) (by fun_prop)]
      rfl

end MeasureTheory.Measure

namespace MeasureTheory.AEMeasurable

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  {μ : Measure Ω} [SFinite μ] {a : Ω → 𝕜}

/-- A symmetric scalar random variable has the law of its modulus times an independent Haar
unit, realized on the product of its modulus distribution and the Haar probability. -/
theorem polar_law (ha : AEMeasurable a μ)
    (ν : Measure (Metric.sphere (0 : 𝕜) 1)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hsymm : ∀ u : Metric.sphere (0 : 𝕜) 1,
      μ.map (fun ω => (u : 𝕜) * a ω) = μ.map a) :
    IdentDistrib a (fun p : ℝ × Metric.sphere (0 : 𝕜) 1 => (p.1 : 𝕜) * (p.2 : 𝕜))
      μ ((μ.map (fun ω => ‖a ω‖)).prod ν) where
  aemeasurable_fst := ha
  aemeasurable_snd := by fun_prop
  map_eq := by
    have h := (μ.map a).eq_map_norm_mul_unitSphere ν (fun u => by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) ha]
      exact hsymm u)
    simpa only [AEMeasurable.map_map_of_aemeasurable measurable_norm.aemeasurable ha,
      Function.comp_def] using h

end MeasureTheory.AEMeasurable

namespace ProbabilityTheory.iIndepFun

variable {𝕜 Ω ι : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} {a : ι → Ω → 𝕜}

/-- The polar factorization of independent symmetric scalars preserves their joint law.
All the Haar units are independent of one another and of the entire original modulus vector.
The original scalar variables need only be almost everywhere measurable. -/
theorem polar_law (hind : iIndepFun a μ) (ha : ∀ i, AEMeasurable (a i) μ)
    (ν : Measure (Metric.sphere (0 : 𝕜) 1)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hsymm : ∀ i (u : Metric.sphere (0 : 𝕜) 1),
      μ.map (fun ω => (u : 𝕜) * a i ω) = μ.map (a i)) :
    IdentDistrib (fun ω i => a i ω)
      (fun p : Ω × (ι → Metric.sphere (0 : 𝕜) 1) => fun i =>
        (‖a i p.1‖ : 𝕜) * (p.2 i : 𝕜)) μ (μ.prod (Measure.pi fun _ : ι => ν)) := by
  have := hind.isProbabilityMeasure
  let r (i : ι) : Measure ℝ := μ.map (fun ω => ‖a i ω‖)
  have hnorm : μ.map (fun ω i => ‖a i ω‖) = Measure.pi r :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (ha i).norm)).mp
      (hind.comp (fun _ => norm) (fun _ => measurable_norm))
  have hscalar (i : ι) : μ.map (a i) =
      ((r i).prod ν).map (fun p => (p.1 : 𝕜) * (p.2 : 𝕜)) :=
    ((ha i).polar_law ν (hsymm i)).map_eq
  have hpair := (measurePreserving_arrowProdEquivProdArrow ℝ
    (Metric.sphere (0 : 𝕜) 1) ι r (fun _ => ν)).symm
  refine ⟨.of_eval ha, .of_eval (fun i => ?_), ?_⟩
  · exact ((RCLike.continuous_ofReal.measurable.comp_aemeasurable (ha i).norm).comp_fst).mul
      (by fun_prop : Measurable (fun p : Ω × (ι → Metric.sphere (0 : 𝕜) 1) =>
        (p.2 i : 𝕜))).aemeasurable
  · rw [(iIndepFun_iff_map_fun_eq_pi_map ha).mp hind]
    calc
      Measure.pi (fun i => μ.map (a i)) =
          (Measure.pi fun i => (r i).prod ν).map
            (fun p i => (p i |>.1 : 𝕜) * (p i |>.2 : 𝕜)) := by
        rw [Measure.pi_map_pi (f := fun _ (p : ℝ × Metric.sphere (0 : 𝕜) 1) =>
          (p.1 : 𝕜) * (p.2 : 𝕜)) (fun _ => by fun_prop)]
        simp_rw [← hscalar]
      _ = ((Measure.pi r).prod (Measure.pi fun _ : ι => ν)).map
          (fun p i => (p.1 i : 𝕜) * (p.2 i : 𝕜)) := by
        rw [← hpair.map_eq, Measure.map_map (by fun_prop) hpair.measurable]
        rfl
      _ = (μ.prod (Measure.pi fun _ : ι => ν)).map
          (fun p i => (‖a i p.1‖ : 𝕜) * (p.2 i : 𝕜)) := by
        rw [← hnorm]
        conv_lhs =>
          rw [← Measure.map_id (μ := Measure.pi fun _ : ι => ν),
            Measure.map_prod_map_of_aemeasurable μ _
              (.of_eval fun i => (ha i).norm) aemeasurable_id]
        rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          ((AEMeasurable.of_eval fun i => (ha i).norm).prodMap aemeasurable_id)]
        rfl

end ProbabilityTheory.iIndepFun
