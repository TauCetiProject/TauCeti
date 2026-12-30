/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.PolarAngle
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Integration by parts for zonal functions on the sphere

Let `η` be a unit vector of a `d`-dimensional real inner product space and `σ` the uniform law on
its unit sphere. For a function `g` that is continuous on `[-1, 1]` and differentiable on
`(-1, 1)`,

`∫ ((1 - s²) g'(s) - (d - 1) s g(s)) dσ(x) = 0`, where `s = ⟪η, x⟫`

(`TauCeti.Probability.integral_one_sub_inner_sq_smul_deriv_sub_uniformSphereMeasure`). The
integrand is the divergence on the sphere of the vector field `g(⟪η, x⟫) (η - ⟪η, x⟫ x)`. In the
polar angle it is `(1 - s²)^{-(d-3)/2}` times the derivative of `(1 - s²)^{(d-1)/2} g(s)`, so for
`d ≥ 2` the identity is the fundamental theorem of calculus on `[-1, 1]`; for `d = 1` the integrand
vanishes.
-/

public section

open MeasureTheory Metric Module Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `(1 - s²)^{(d-1)/2} g(s)` on `(-1, 1)`, with the factor `(1 - s²)^{(d-3)/2}`
of the polar-angle density taken out. -/
private theorem hasDerivAt_one_sub_sq_rpow_smul {g : ℝ → F} {g' : F} {s : ℝ} (d : ℝ)
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s ↦ (1 - s ^ 2) ^ ((d - 1) / 2) • g s)
      ((1 - s ^ 2) ^ ((d - 3) / 2) • ((1 - s ^ 2) • g' - ((d - 1) * s) • g s)) s := by
  have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h := (((hasDerivAt_pow 2 s).const_sub 1).rpow_const (p := (d - 1) / 2) (.inl hpos.ne')).smul
    hg
  convert h using 1
  have hexp : (1 - s ^ 2) ^ ((d - 1) / 2) = (1 - s ^ 2) ^ ((d - 3) / 2) * (1 - s ^ 2) := by
    rw [← rpow_add_one hpos.ne']
    ring_nf
  rw [show (d - 1) / 2 - 1 = (d - 3) / 2 by ring, hexp, smul_sub, smul_smul, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast
  ring

/-- **Integration by parts for zonal functions on the sphere.** Let `η` be a unit vector in
dimension `d`, let `g` be continuous on `[-1, 1]` with derivative `g'` on `(-1, 1)`, and let `σ` be
the uniform law on the unit sphere. Then
`∫ ((1 - s²) g'(s) - (d - 1) s g(s)) dσ(x) = 0` with `s = ⟪η, x⟫`. If the integrand is not
integrable, the integral is `0` by convention. -/
theorem integral_one_sub_inner_sq_smul_deriv_sub_uniformSphereMeasure {η : E} (hη : ‖η‖ = 1)
    {g g' : ℝ → F} (hg : ContinuousOn g (Icc (-1) 1))
    (hg' : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' s) s) :
    ∫ x : sphere (0 : E) 1, ((1 - ⟪η, (x : E)⟫ ^ 2) • g' ⟪η, (x : E)⟫ -
      (((finrank ℝ E : ℝ) - 1) * ⟪η, (x : E)⟫) • g ⟪η, (x : E)⟫) ∂uniformSphereMeasure E = 0 := by
  by_cases hF : CompleteSpace F
  swap
  · exact integral_of_not_completeSpace hF
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by simp [hη])
  have hd0 : 0 < finrank ℝ E := finrank_pos_iff_exists_ne_zero.mpr ⟨η, hη0⟩
  rcases (show finrank ℝ E = 1 ∨ 2 ≤ finrank ℝ E by omega) with hd | hd
  · -- in dimension one `⟪η, x⟫ = ±1`, and the integrand vanishes
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    have hx : ‖(x : E)‖ = 1 := by simp
    rcases eq_or_eq_neg_of_norm_eq_of_finrank_eq_one hd (hx.trans hη.symm) with h | h <;>
      simp [h, hd, hη]
  have hmeas : AEStronglyMeasurable
      (fun s ↦ (1 - s ^ 2) • g' s - (((finrank ℝ E : ℝ) - 1) * s) • g s)
      (volume.restrict (Ioo (-1) 1)) := by
    have h1 : AEStronglyMeasurable g' (volume.restrict (Ioo (-1) 1)) :=
      (aestronglyMeasurable_deriv g _).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hg' s hs).deriv)
    have h2 : AEStronglyMeasurable g (volume.restrict (Ioo (-1) 1)) :=
      (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    exact ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s ^ 2).aestronglyMeasurable.smul h1).sub
      ((by fun_prop : Continuous fun s : ℝ ↦
        ((finrank ℝ E : ℝ) - 1) * s).aestronglyMeasurable.smul h2)
  rw [integral_comp_inner_uniformSphereMeasure hd hη hmeas, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hint : IntervalIntegrable (fun s ↦ (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 3) / 2) •
      ((1 - s ^ 2) • g' s - (((finrank ℝ E : ℝ) - 1) * s) • g s)) volume (-1) 1
  swap
  · rw [intervalIntegral.integral_undef hint, smul_zero]
  have hexp : 0 < ((finrank ℝ E : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (ContinuousOn.smul (f := fun s : ℝ ↦ (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2))
      (by fun_prop (disch := exact hexp.le)) hg)
    (fun s hs ↦ hasDerivAt_one_sub_sq_rpow_smul _ hs (hg' s hs)) hint]
  simp [zero_rpow hexp.ne']

end TauCeti.Probability
