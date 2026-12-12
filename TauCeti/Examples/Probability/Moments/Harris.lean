/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Harris.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Integral.UnitInterval
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Reflection of the uniform cube

Reflecting every coordinate of the unit cube is an antithetic transformation. For the identity
on the unit interval the pair has covariance exactly -1/12 and its average is constant.
The centered quadratic is invariant under reflection, so averaging the pair preserves its variance.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval

namespace TauCeti.Examples

/-- Coordinatewise reflection bounds the variance for every monotone observable of the cube. -/
theorem variance_unitCube_reflection_le {ι : Type*} [Fintype ι] {f : (ι → I) → ℝ}
    (hfm : Monotone f) (hf : MemLp f 2 (Measure.pi fun _ : ι ↦ volume)) :
    variance (fun x ↦ (f x + f (fun i ↦ unitInterval.symm (x i))) / 2)
      (Measure.pi fun _ : ι ↦ volume) ≤ variance f (Measure.pi fun _ : ι ↦ volume) / 2 := by
  apply hfm.variance_add_comp_antitone_div_two_le (ν := fun _ : ι ↦ volume) hf
    (T := fun x i ↦ unitInterval.symm (x i))
    (fun _ _ h i ↦ unitInterval.symm_le_symm.mpr (h i))
    (measurePreserving_pi _ _ (fun _ ↦ unitInterval.measurePreserving_symm))

private theorem variance_uniform_coordinate :
    variance (fun x : I ↦ (x : ℝ)) volume = 1 / 12 := by
  have he : uniformMeasure 0 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul, restrict_Ioc_eq_restrict_Icc]
    norm_num
  have hv := variance_id_uniformMeasure (a := 0) (b := 1) zero_le_one
  rw [he] at hv
  have hmap := unitInterval.measurePreserving_subtypeVal.variance_fun_comp
    (f := id) measurable_id.aemeasurable
  simpa using hmap.trans hv

/-- Reflection of a uniform coordinate produces covariance -1/12 and a deterministic average. -/
theorem uniform_reflection_covariance_variance :
    covariance (fun x : I ↦ (x : ℝ)) (fun x : I ↦ (unitInterval.symm x : ℝ)) volume = -(1 / 12) ∧
      variance (fun x : I ↦ ((x : ℝ) + (unitInterval.symm x : ℝ)) / 2) volume = 0 := by
  let f := fun x : I ↦ (x : ℝ)
  have hcont : Continuous f := continuous_subtypeVal
  have hf : MemLp f 2 volume := hcont.memLp_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · simp_rw [unitInterval.coe_symm_eq]
    rw [covariance_const_sub_right (hf.integrable (by norm_num)), covariance_self hf.aemeasurable,
      variance_uniform_coordinate]
  · have he (x : I) : ((x : ℝ) + (unitInterval.symm x : ℝ)) / 2 = 1 / 2 := by
      rw [unitInterval.coe_symm_eq]
      ring
    simp_rw [he]
    rw [variance_eq_integral aemeasurable_const]
    simp

/-- Reflect and swap two independent uniform coordinates. The first coordinate is
nonconstant and monotone, while its antithetic partner is independent of it. -/
theorem swapReflection_boundary :
    let T := fun x : I × I ↦ (unitInterval.symm x.2, unitInterval.symm x.1)
    let f := fun x : I × I ↦ (x.1 : ℝ)
    let μ := (volume : Measure I).prod volume
    Antitone T ∧ MeasurePreserving T μ μ ∧ Monotone f ∧
      variance f μ = 1 / 12 ∧ covariance f (f ∘ T) μ = 0 ∧
      variance (fun x ↦ (f x + f (T x)) / 2) μ = 1 / 24 := by
  intro T f μ
  let g := fun x : I ↦ (x : ℝ)
  let r := unitInterval.symm
  have hcont : Continuous g := continuous_subtypeVal
  have hg : MemLp g 2 volume := hcont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hr : MeasurePreserving r volume volume := unitInterval.measurePreserving_symm
  have hv : variance g volume = 1 / 12 := variance_uniform_coordinate
  refine ⟨fun _ _ h ↦ ⟨unitInterval.symm_le_symm.mpr h.2, unitInterval.symm_le_symm.mpr h.1⟩,
    (hr.prod hr).comp Measure.measurePreserving_swap, fun _ _ h ↦ h.1, ?_, ?_, ?_⟩
  · exact (measurePreserving_fst.variance_fun_comp hg.aemeasurable).trans hv
  · simpa only [f, T, g, r, Function.comp_def, μ] using
      covariance_fst_snd_prod (X := g) (Y := g ∘ r) (μ := volume) (ν := volume)
        hg (hg.comp_measurePreserving hr)
  · have he (x : I × I) : (f x + f (T x)) / 2 =
        (1 / 2 : ℝ) * (g x.1 + (g ∘ r) x.2) := by dsimp [f, g, T, r]; ring
    have hvr : variance (g ∘ r) volume = variance g volume := hr.variance_fun_comp hg.aemeasurable
    simp_rw [he]
    rw [variance_const_mul, variance_add_prod (X := g) (Y := g ∘ r) (μ := volume) (ν := volume)
      hg (hg.comp_measurePreserving hr), hvr, hv]
    norm_num

/-- The centered quadratic is nonmonotone and unchanged by antithetic reflection. The pair
therefore has twice the variance of an average of two independent copies. -/
theorem uniform_antithetic_centered_quadratic :
    let f := fun x : I ↦ ((x : ℝ) - 1 / 2) ^ 2
    ¬ Monotone f ∧ (∀ x, f (unitInterval.symm x) = f x) ∧ variance f volume = 1 / 180 ∧
      variance (fun x ↦ (f x + f (unitInterval.symm x)) / 2) volume = 1 / 180 ∧
      variance (fun x : I × I ↦ (f x.1 + f x.2) / 2) (volume.prod volume) = 1 / 360 := by
  intro f
  have hr (x : I) : f (unitInterval.symm x) = f x := by
    dsimp [f]
    ring
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hf : MemLp f 2 volume := hcont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hm : (∫ x, f x) = 1 / 12 := by
    norm_num [f, unitInterval.integral_sub_pow]
  have hs : (∫ x, f x ^ 2) = 1 / 80 := by
    simp only [f, ← pow_mul]
    norm_num [unitInterval.integral_sub_pow]
  have hv : variance f volume = 1 / 180 := by
    rw [variance_eq_sub hf, hm]
    simp only [Pi.pow_apply]
    rw [hs]
    norm_num
  refine ⟨?_, hr, hv, ?_, ?_⟩
  · intro h
    let midpoint : I := ⟨1 / 2, by constructor <;> norm_num⟩
    have hmid : (0 : I) ≤ midpoint := bot_le
    have bad := h hmid
    norm_num [f, midpoint] at bad
  · simpa only [hr, add_self_div_two] using hv
  · have he (x : I × I) : (f x.1 + f x.2) / 2 = (1 / 2 : ℝ) * (f x.1 + f x.2) := by ring
    simp_rw [he]
    rw [variance_const_mul, variance_add_prod (μ := volume) (ν := volume) hf hf, hv]
    norm_num

end TauCeti.Examples
