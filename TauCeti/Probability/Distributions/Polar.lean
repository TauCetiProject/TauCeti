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
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.HasLaw

/-!
# Polar factorization of symmetric scalar laws

An s-finite scalar measure invariant under multiplication by every unit scalar is the
pushforward of the product of its modulus distribution and a Haar probability on the unit sphere.
For probability measures this is the law of the modulus times an independent Haar unit.
Over the reals the unit sphere consists of the two signs; over the complex numbers it is the
circle. Zero coefficients cause no exception: multiplying a zero radius by any unit still
gives zero.

The measure identity `MeasureTheory.Measure.eq_map_norm_mul_unitSphere` gives the factorization.
Its random-variable version `AEMeasurable.polar_law` accepts almost everywhere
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
  obtain ⟨c, hc, hca⟩ := RCLike.exists_norm_mul_eq_self a
  let u : Metric.sphere (0 : 𝕜) 1 := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  -- The carrier of `Submonoid.unitSphere 𝕜` is definitionally this metric sphere.
  -- Mathlib's `Metric.unitSphere.instMonoid` uses the same transfer; here we reuse
  -- the submonoid's scalar action and measurability, with coercions given by `smul_def`.
  let : MulAction (Metric.sphere (0 : 𝕜) 1) 𝕜 :=
    inferInstanceAs (MulAction (Submonoid.unitSphere 𝕜) 𝕜)
  let : MeasurableSMul (Metric.sphere (0 : 𝕜) 1) 𝕜 :=
    inferInstanceAs (MeasurableSMul (Submonoid.unitSphere 𝕜) 𝕜)
  have hsmul (v : Metric.sphere (0 : 𝕜) 1) (b : 𝕜) : v • b = (v : 𝕜) * b :=
    Submonoid.smul_def (S := Submonoid.unitSphere 𝕜) v b
  simpa only [hsmul, u, hca, mul_comm] using (map_smul_const_smul ν u (‖a‖ : 𝕜))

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
      exact ((hasLaw_map (by fun_prop : Measurable
        (fun p : ℝ × Metric.sphere (0 : 𝕜) 1 => (p.1 : 𝕜) * (p.2 : 𝕜))).aemeasurable).fun_comp
        (hasLaw_map measurable_norm.aemeasurable).prod_extension).map_eq

end MeasureTheory.Measure

namespace AEMeasurable

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  {μ : Measure Ω} [SFinite μ] {a : Ω → 𝕜}

/-- The law of a symmetric scalar variable on an s-finite measure space is the pushforward
of the product of its modulus distribution and the Haar probability under multiplication.
For probability measures this realizes the modulus times an independent Haar unit. -/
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

end AEMeasurable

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
  have hmod : HasLaw (fun ω i => ‖a i ω‖) (Measure.pi r) μ :=
    (hind.comp (fun _ => norm) (fun _ => measurable_norm)).hasLaw_pi
      (fun i => hasLaw_map (ha i).norm)
  have horig := hind.hasLaw_pi (fun i => hasLaw_map (ha i))
  have hscalar (i : ι) : MeasurePreserving
      (fun p : ℝ × Metric.sphere (0 : 𝕜) 1 => (p.1 : 𝕜) * (p.2 : 𝕜))
      ((r i).prod ν) (μ.map (a i)) :=
    ⟨by fun_prop, ((ha i).polar_law ν (hsymm i)).map_eq.symm⟩
  have hpair := (measurePreserving_arrowProdEquivProdArrow ℝ
    (Metric.sphere (0 : 𝕜) 1) ι r (fun _ => ν)).symm
  exact horig.identDistrib
    (((measurePreserving_pi _ _ hscalar).comp hpair).hasLaw.comp hmod.prod_extension)

/-- A finite sum with independent symmetric scalar coefficients has the same law as its
polar representation, with independent Haar units independent of the full modulus vector. -/
theorem identDistrib_sum_smul_unitSphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure (Metric.sphere (0 : 𝕜) 1)} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hind : iIndepFun a μ)
    (ha : ∀ i, AEMeasurable (a i) μ)
    (hs : ∀ i (u : Metric.sphere (0 : 𝕜) 1),
      μ.map (fun ω ↦ (u : 𝕜) * a i ω) = μ.map (a i)) (x : ι → E) :
    IdentDistrib (fun ω ↦ ∑ i, a i ω • x i)
      (fun q : Ω × (ι → Metric.sphere (0 : 𝕜) 1) ↦
        ∑ i, (‖a i q.1‖ : 𝕜) • (q.2 i : 𝕜) • x i)
      μ (μ.prod (Measure.pi fun _ : ι ↦ ν)) := by
  have hS : Continuous (fun v : ι → 𝕜 ↦ ∑ i, v i • x i) := by fun_prop
  simpa only [Function.comp_def, mul_smul] using (hind.polar_law ha ν hs).comp hS.measurable

end ProbabilityTheory.iIndepFun
