/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Harris.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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
  apply variance_add_comp_antitone_div_two_le (fun _ : ι ↦ volume) hfm hf
    (T := fun x i ↦ unitInterval.symm (x i))
    (fun _ _ h i ↦ unitInterval.symm_le_symm.mpr (h i))
    (measurePreserving_pi _ _ (fun _ ↦ unitInterval.measurePreserving_symm))

private theorem unitInterval_integral_sub_pow (c : ℝ) (n : ℕ) :
    (∫ x : I, ((x : ℝ) - c) ^ n) = ((1 - c) ^ (n + 1) - (-c) ^ (n + 1)) / (n + 1) := by
  rw [unitInterval.measurePreserving_subtypeVal.integral_comp
    unitInterval.measurableEmbedding_subtypeVal (fun x ↦ (x - c) ^ n),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ n) c,
    integral_pow]
  simp

private theorem unitInterval_integral_pow (n : ℕ) :
    (∫ x : I, (x : ℝ) ^ n) = 1 / (n + 1) := by
  simpa using unitInterval_integral_sub_pow 0 n

/-- Reflection of a uniform coordinate produces covariance -1/12 and a deterministic average. -/
theorem uniform_reflection_covariance_variance :
    covariance (fun x : I ↦ (x : ℝ)) (fun x : I ↦ (unitInterval.symm x : ℝ)) volume = -(1 / 12) ∧
      variance (fun x : I ↦ ((x : ℝ) + (unitInterval.symm x : ℝ)) / 2) volume = 0 := by
  let f := fun x : I ↦ (x : ℝ)
  have hf : MemLp f 2 volume := MemLp.of_bound (by fun_prop) 1 <|
    .of_forall fun x ↦ by simpa [f, Real.norm_eq_abs, abs_of_nonneg x.property.1] using x.property.2
  have hm : (∫ x : I, f x) = 1 / 2 := by
    simpa [f, show (1 : ℝ) + 1 = 2 by norm_num] using unitInterval_integral_pow 1
  have hs : (∫ x : I, f x ^ 2) = 1 / 3 := by
    simpa [f, show (2 : ℝ) + 1 = 3 by norm_num] using unitInterval_integral_pow 2
  constructor
  · simp_rw [unitInterval.coe_symm_eq]
    rw [covariance_const_sub_right (hf.integrable (by norm_num)), covariance_self hf.aemeasurable,
      variance_eq_sub hf, hm]
    simp only [Pi.pow_apply]
    rw [hs]
    norm_num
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
  have hg : MemLp g 2 volume := MemLp.of_bound (by fun_prop) 1 <|
    .of_forall fun x ↦ by
      simpa [g, Real.norm_eq_abs, abs_of_nonneg x.property.1] using x.property.2
  have hr : MeasurePreserving r volume volume := unitInterval.measurePreserving_symm
  have hv : variance g volume = 1 / 12 := by
    have h := uniform_reflection_covariance_variance.1
    simp_rw [unitInterval.coe_symm_eq] at h
    rw [covariance_const_sub_right (hg.integrable (by norm_num)),
      covariance_self hg.aemeasurable] at h
    linarith
  refine ⟨fun _ _ h ↦ ⟨unitInterval.symm_le_symm.mpr h.2, unitInterval.symm_le_symm.mpr h.1⟩,
    (hr.prod hr).comp Measure.measurePreserving_swap, fun _ _ h ↦ h.1, ?_, ?_, ?_⟩
  · exact (measurePreserving_fst.variance_fun_comp hg.aemeasurable).trans hv
  · change covariance (fun z : I × I ↦ g z.1) (fun z ↦ (g ∘ r) z.2)
      ((volume : Measure I).prod volume) = 0
    exact covariance_fst_snd_prod (X := g) (Y := g ∘ r) (μ := volume) (ν := volume)
      hg (hg.comp_measurePreserving hr)
  · have he (x : I × I) : (f x + f (T x)) / 2 =
        (1 / 2 : ℝ) * (g x.1 + (g ∘ r) x.2) := by dsimp [f, g, T, r]; ring
    simp_rw [he]
    rw [variance_const_mul, variance_add_prod (X := g) (Y := g ∘ r) (μ := volume) (ν := volume)
      hg (hg.comp_measurePreserving hr),
      show variance (g ∘ r) volume = variance g volume from
        hr.variance_fun_comp hg.aemeasurable, hv]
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
  have hf : MemLp f 2 volume := MemLp.of_bound (by dsimp [f]; fun_prop) 1 <| .of_forall fun x ↦ by
    change ‖((x : ℝ) - 1 / 2) ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [x.property.1, x.property.2, mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)]
  have hm : (∫ x, f x) = 1 / 12 := by
    norm_num [f, unitInterval_integral_sub_pow]
  have hs : (∫ x, f x ^ 2) = 1 / 80 := by
    simp only [f, ← pow_mul]
    norm_num [unitInterval_integral_sub_pow]
  have hv : variance f volume = 1 / 180 := by
    rw [variance_eq_sub hf, hm]
    simp only [Pi.pow_apply]
    rw [hs]
    norm_num
  refine ⟨?_, hr, hv, ?_, ?_⟩
  · intro h
    have bad := h (show (0 : I) ≤ ⟨1 / 2, by constructor <;> norm_num⟩ from bot_le)
    norm_num [f] at bad
  · simpa only [hr, add_self_div_two] using hv
  · have he (x : I × I) : (f x.1 + f x.2) / 2 = (1 / 2 : ℝ) * (f x.1 + f x.2) := by ring
    simp_rw [he]
    rw [variance_const_mul, variance_add_prod (μ := volume) (ν := volume) hf hf, hv]
    norm_num

end TauCeti.Examples
