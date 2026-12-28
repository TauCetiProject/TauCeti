/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Slice.Basic
import TauCeti.Analysis.Distribution.Mass.Measurable
import TauCeti.Analysis.Distribution.Mass.Polar.Restriction
import TauCeti.Analysis.Normed.Module.Alternating.SecondCountable
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Integrating slices over the level

Let `T` be a locally normal `(k + 1)`-current on an open set `Ω`, let `u` be a smooth function and
let `g` be a smooth compactly supported function of the level. This file proves the integrated form
of the slice (`Distribution.integral_mul_slice_apply`),

`∫ g(t) ⟨T, u, t⟩(φ) dt = T(g(u) du ∧ φ)`,

which characterizes `⟨T, u, t⟩(φ)` for almost every `t`. By Fubini's theorem for the polar
decompositions of `T` and `∂T`, the left-hand side is `T(G(u) dφ) - ∂T(G(u) φ)` with
`G(s) = ∫_s^∞ g`, and the Leibniz rule turns this into `-T(d(G(u)) ∧ φ)`.

The integrals on the left also pass to the limit when functions `vᵢ` converge pointwise to `u`
(`Distribution.tendsto_integral_mul_slice_apply`), so for a Lipschitz `u` they can be computed from
smooth approximations.

## Main declarations

* `Distribution.integral_mul_slice_apply`: the integrated slice for smooth `u`.
* `Distribution.tendsto_integral_mul_slice_apply`: convergence of integrated slices.

## References

* H. Federer, *Geometric Measure Theory*, §4.2.1 (slicing normal currents by a Lipschitz
  function).
-/

public section

noncomputable section

open Function MeasureTheory TopologicalSpace Set Filter TestFunction
open scoped ENNReal NNReal Distributions Topology ContDiff

namespace Distribution

section PolarDensity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens E}
  {T : 𝓓(Ω, F) →L[ℝ] ℝ}

/-- **Integrating sublevel restrictions over the level.** For an integrable function `g` of the
level, `∫ g(t) (T ⌞ {u < t}) φ dt = ∫ G(u(x)) τ(x) (φ x) d‖T‖` with `G(s) = ∫_s^∞ g`. -/
private theorem integral_mul_massRestrict_lt_apply [FiniteDimensional ℝ E]
    (hT : HasLocallyFiniteMass T) {u : Ω → ℝ} (hu : Measurable u) {g : ℝ → ℝ} (hg : Integrable g)
    (φ : 𝓓(Ω, F)) :
    Integrable (fun t ↦
      g t * massRestrict T (measurableSet_lt hu (measurable_const (a := t))) φ) ∧
    ∫ t, g t * massRestrict T (measurableSet_lt hu (measurable_const (a := t))) φ =
      ∫ x, (∫ t in Ioi (u x), g t) * polarDensity T x (φ x) ∂massMeasure T := by
  have := Ω.isOpen.locallyCompactSpace
  have hφ := integrable_polarDensity_apply (T := T) φ
  have hset : MeasurableSet {p : ℝ × Ω | u p.2 < p.1} :=
    measurableSet_lt (hu.comp measurable_snd) measurable_fst
  have hint : Integrable (uncurry fun t (x : Ω) ↦ {p : ℝ × Ω | u p.2 < p.1}.indicator
      (fun p ↦ g p.1 * polarDensity T p.2 (φ p.2)) (t, x)) (volume.prod (massMeasure T)) :=
    (hg.mul_prod hφ).indicator hset
  have hslice (t : ℝ) : g t * massRestrict T (measurableSet_lt hu (measurable_const (a := t))) φ =
      ∫ x, {p : ℝ × Ω | u p.2 < p.1}.indicator
        (fun p ↦ g p.1 * polarDensity T p.2 (φ p.2)) (t, x) ∂massMeasure T := by
    rw [massRestrict_apply_eq_setIntegral_polarDensity hT, ← integral_const_mul,
      ← integral_indicator (measurableSet_lt hu measurable_const)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : u x < t <;> simp [hx]
  simp_rw [hslice]
  refine ⟨hint.integral_prod_left, ?_⟩
  calc ∫ t, ∫ x, {p : ℝ × Ω | u p.2 < p.1}.indicator
          (fun p ↦ g p.1 * polarDensity T p.2 (φ p.2)) (t, x) ∂massMeasure T
      = ∫ x, (∫ t, {p : ℝ × Ω | u p.2 < p.1}.indicator
          (fun p ↦ g p.1 * polarDensity T p.2 (φ p.2)) (t, x)) ∂massMeasure T :=
        integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [← integral_mul_const, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        by_cases hx : u x < t <;> simp [hx]

end PolarDensity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {k : ℕ}

/-- **The integrated slice.** Let `T` be a locally normal `(k + 1)`-current, `u` a smooth function
and `g` a smooth compactly supported function of the level. Then
`∫ g(t) ⟨T, u, t⟩(φ) dt = T(g(u) du ∧ φ)`. -/
theorem integral_mul_slice_apply [FiniteDimensional ℝ F]
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsLocallyNormal T) {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    ∫ t, g t * slice T u t φ =
      T (oneFormWedgeCLM (n := ⊤) (α := fun x ↦ g (u x) • fderiv ℝ u x)
        ((hg.comp hu).smul (contDiff_infty_iff_fderiv.1 hu).2) φ) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]
  have hα : ContDiff ℝ ∞ fun x ↦ g (u x) • fderiv ℝ u x :=
    (hg.comp hu).smul (contDiff_infty_iff_fderiv.1 hu).2
  obtain ⟨hT₁, hT₂⟩ := isLocallyNormal_succ_iff.1 hT
  have hum : Measurable u := hu.continuous.measurable
  have huΩ : Measurable fun x : Ω ↦ u x := hum.comp measurable_subtypeVal
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hG : ContDiff ℝ ∞ fun s ↦ ∫ t in Ioi s, g t :=
    contDiff_integral_Ioi (n := ⊤) hg fun _ ↦ hgi.integrableOn
  have hGd (s : ℝ) : HasDerivAt (fun s ↦ ∫ t in Ioi s, g t) (-g s) s :=
    hgi.integrableOn.hasDerivAt_integral_Ioi hg.continuous.continuousAt (sub_one_lt s)
  -- The primitive `G(s) = ∫_s^∞ g`, composed with `u`.
  have hf : ContDiff ℝ ∞ fun x ↦ ∫ t in Ioi (u x), g t := hG.comp hu
  obtain ⟨hi₁, h₁⟩ := integral_mul_massRestrict_lt_apply hT₁ huΩ hgi (extDerivCLM φ)
  obtain ⟨hi₂, h₂⟩ := integral_mul_massRestrict_lt_apply hT₂ huΩ hgi φ
  -- The right-hand sides are values of `T` and `∂T` on multiples of the test forms.
  have hsmul {j : ℕ} {R : 𝓓(Ω, E [⋀^Fin j]→L[ℝ] F) →L[ℝ] ℝ} (hR : HasLocallyFiniteMass R)
      (ψ : 𝓓(Ω, E [⋀^Fin j]→L[ℝ] F)) :
      ∫ x, (∫ t in Ioi (u x), g t) * polarDensity R x (ψ x) ∂massMeasure R =
        R (TestFunction.smulLeftCLM Ω _ ⊤ (fun x ↦ ∫ t in Ioi (u x), g t) ψ) := by
    rw [apply_eq_integral_polarDensity hR]
    simp [TestFunction.smulLeftCLM_apply_apply hf]
  rw [hsmul hT₁] at h₁
  rw [hsmul hT₂] at h₂
  have hL := DFunLike.congr_fun (ContinuousLinearMap.comp_smulLeftCLM_comp_extDerivCLM T hf) φ
  simp only [ContinuousLinearMap.comp_apply, sub_apply] at hL h₂
  have hwedge : oneFormWedgeCLM (n := ⊤) (contDiff_infty_iff_fderiv.1 hf).2 φ =
      -oneFormWedgeCLM (n := ⊤) hα φ := by
    ext x : 1
    have hd : fderiv ℝ (fun x ↦ ∫ t in Ioi (u x), g t) x = -(g (u x) • fderiv ℝ u x) := by
      rw [← neg_smul]
      exact ((hGd (u x)).comp_hasFDerivAt x (hu.differentiable (by simp) x).hasFDerivAt).fderiv
    have hneg (a : E →L[ℝ] ℝ) (η : E [⋀^Fin k]→L[ℝ] F) : (-a).smulRight η = -a.smulRight η := by
      ext
      simp
    simp only [oneFormWedgeCLM_apply, neg_apply, hd, hneg]
    exact map_neg (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F) _
  rw [hwedge, map_neg] at hL
  simp_rw [slice_apply _ hum, mul_sub]
  rw [integral_sub hi₁ hi₂, h₁, h₂, hL]
  ring

/-- **Convergence of integrated slices.** If the measurable functions `vᵢ` converge pointwise on
`Ω` to `u`, then `∫ g(t) ⟨T, vᵢ, t⟩(φ) dt → ∫ g(t) ⟨T, u, t⟩(φ) dt` for every integrable `g`. -/
theorem tendsto_integral_mul_slice_apply [CompleteSpace F] [SecondCountableTopology F]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) {v : ι → E → ℝ} (hv : ∀ i, Measurable (v i))
    {u : E → ℝ} (hu : Measurable u) (hlim : ∀ x ∈ Ω, Tendsto (fun i ↦ v i x) l (𝓝 (u x)))
    {g : ℝ → ℝ} (hg : Integrable g) (φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    Tendsto (fun i ↦ ∫ t, g t * slice T (v i) t φ) l (𝓝 (∫ t, g t * slice T u t φ)) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE, tendsto_const_nhds]
  have := Ω.isOpen.locallyCompactSpace
  obtain ⟨C, hC⟩ := exists_norm_slice_apply_le T φ
  -- All but countably many levels are charged neither by `‖T‖` nor by `‖∂T‖`.
  have hae (ν : Measure Ω) [SigmaFinite ν] : ∀ᵐ t : ℝ, ν {x : Ω | u x = t} = 0 := by
    have h := Measure.countable_meas_level_set_pos (μ := ν) (hu.comp measurable_subtypeVal)
    filter_upwards [h.ae_notMem volume] with t ht
    simpa using ht
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖ * C)
    (.of_forall fun i ↦ hg.aestronglyMeasurable.mul 
      (measurable_slice_apply_level T (v i) φ).aestronglyMeasurable)
    (.of_forall fun i ↦ .of_forall fun t ↦ ?_) (hg.norm.mul_const C) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)
  · filter_upwards [hae (massMeasure T), hae (massMeasure (T ∘L extDerivCLM))] with t h₁ h₂
    exact (tendsto_slice_apply T hv hu hlim h₁ h₂ φ).const_mul _

end Distribution
