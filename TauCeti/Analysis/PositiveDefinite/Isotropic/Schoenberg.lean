/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Isotropic.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.SphereCharFun
import TauCeti.Analysis.Bochner.CharFun.Bochner
import TauCeti.Probability.Distributions.Uniform.Sphere.Radial

/-!
# Schoenberg's theorem on isotropic correlation functions

Let `d ≥ 1` and let `Ω_d = TauCeti.sphereCharFun d` be the characteristic function of the uniform
law on the unit sphere of `ℝ^d`. Schoenberg's theorem describes the class
`Φ_d = TauCeti.isotropicClass d` of the isotropic correlation functions on `ℝ^d`: these are, on
`[0, ∞)`, the scale mixtures `φ(t) = ∫ Ω_d(r t) dF₀(r)` over the probability measures `F₀` on
`[0, ∞)`. The measure `F₀` is determined by `φ`. It is the image under the norm of the spectral
measure of `φ`, the measure on `ℝ^d` with characteristic function `x ↦ φ(‖x‖)`.

## Main statements

* `TauCeti.integral_sphereCharFun_map_norm`: the image under the norm of the spectral measure is a
  mixing measure of `φ`.
* `TauCeti.eq_of_integral_sphereCharFun_eq`: uniqueness of the mixing measure, among the finite
  measures on `[0, ∞)`.
* `TauCeti.mem_isotropicClass_iff`: Schoenberg's theorem.
* `TauCeti.sphereCharFun_mul_mem_isotropicClass`: `t ↦ Ω_d(s t)` lies in `Φ_d`.

## References

* I. J. Schoenberg, *Metric spaces and completely monotone functions*, Annals of Mathematics 39
  (1938), 811–841.
* A. E. Gelfand, P. J. Diggle, M. Fuentes and P. Guttorp (eds.), *Handbook of Spatial Statistics*,
  CRC Press, 2010, (2.9), p. 21.
* M. L. Stein, *Interpolation of Spatial Data*, Springer, 1999, (26) and Theorem 5, pp. 43–44.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 5.7.2,
  p. 116.

The statements follow `MSSS/RandomFields/Isotropic.lean` (`MSSS.mem_isotropicClass_iff`,
`MSSS.eq_of_integral_sphereCharFun_eq`, `MSSS.integral_sphereCharFun_map_norm`) of B. Braams,
`lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>), where they are stated without proof.
-/

public section

open MeasureTheory Set Metric
open TauCeti.Probability (uniformSphereMeasure)

namespace TauCeti

/-- **The mixing measure is the image of the spectral measure under the norm.** If a finite measure
`F` on a real inner product space `E` of dimension `n ≥ 1` has the radial characteristic function
`x ↦ φ(‖x‖)`, then `φ(t) = ∫ Ω_n(r t) dF₀(r)` for `t ≥ 0`, where `F₀` is the image of `F` under the
norm. -/
theorem integral_sphereCharFun_map_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {φ : ℝ → ℝ}
    (F : Measure E) [IsFiniteMeasure F] (hF : ∀ x, charFun F x = φ ‖x‖) {t : ℝ} (ht : 0 ≤ t) :
    φ t = ∫ r, sphereCharFun (Module.finrank ℝ E) (r * t) ∂F.map norm := by
  -- average the characteristic function over the sphere of radius `t`
  have h := integral_charFun_smul_uniformSphereMeasure F t
  simp only [hF, norm_smul, Real.norm_of_nonneg ht, norm_eq_of_mem_sphere, mul_one, integral_const,
    probReal_univ, one_smul, Complex.ofReal_inj] at h
  rw [h, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_comm]

/-- **Uniqueness of the mixing measure**: for `d ≥ 1`, two finite measures on `[0, ∞)` with the
same transform `t ↦ ∫ Ω_d(r t) dF(r)` on `[0, ∞)` are equal. -/
theorem eq_of_integral_sphereCharFun_eq {d : ℕ} (hd : 1 ≤ d) {F₀ F₁ : Measure ℝ}
    [IsFiniteMeasure F₀] [IsFiniteMeasure F₁] (h₀ : F₀ (Iio 0) = 0) (h₁ : F₁ (Iio 0) = 0)
    (h : ∀ t, 0 ≤ t → ∫ r, sphereCharFun d (r * t) ∂F₀ = ∫ r, sphereCharFun d (r * t) ∂F₁) :
    F₀ = F₁ := by
  have : NeZero d := ⟨by omega⟩
  -- both are the radial part of the same rotation-invariant measure on `ℝ^d`
  have hG : ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod F₀).map
      (fun z ↦ z.2 • (z.1 : EuclideanSpace ℝ (Fin d))) =
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod F₁).map
        (fun z ↦ z.2 • (z.1 : EuclideanSpace ℝ (Fin d))) := by
    refine Measure.ext_of_charFun (funext fun x ↦ ?_)
    simp only [charFun_map_smul_prod_uniformSphereMeasure, finrank_euclideanSpace_fin,
      h _ (norm_nonneg x)]
  have hae {F : Measure ℝ} (hF : F (Iio 0) = 0) : ∀ᵐ r ∂F, 0 ≤ r := by
    simpa [ae_iff, ← Iio_def] using hF
  rw [← Probability.map_norm_map_smul_prod_uniformSphereMeasure_of_ae_nonneg
      (E := EuclideanSpace ℝ (Fin d)) (hae h₀), hG,
    Probability.map_norm_map_smul_prod_uniformSphereMeasure_of_ae_nonneg (hae h₁)]

/-- **Schoenberg's theorem**: for `d ≥ 1`, a function `φ` is an isotropic correlation function on
`ℝ^d` exactly when `φ(t) = ∫ Ω_d(r t) dF₀(r)`, `t ≥ 0`, for a probability measure `F₀` on
`[0, ∞)`. The measure `F₀` is unique by `TauCeti.eq_of_integral_sphereCharFun_eq`. -/
theorem mem_isotropicClass_iff {d : ℕ} (hd : 1 ≤ d) {φ : ℝ → ℝ} :
    φ ∈ isotropicClass d ↔ ∃ F₀ : Measure ℝ, IsProbabilityMeasure F₀ ∧ F₀ (Iio 0) = 0 ∧
      ∀ t, 0 ≤ t → φ t = ∫ r, sphereCharFun d (r * t) ∂F₀ := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · intro h
    obtain ⟨hc, h0, hpd⟩ := mem_isotropicClass.1 h
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (φ ‖x‖ : ℂ) :=
      Complex.continuous_ofReal.comp
        (hc.comp_continuous continuous_norm fun x ↦ mem_Ici.2 (norm_nonneg x))
    obtain ⟨F, ⟨_, hF⟩, -⟩ := (bochner_charFun_probabilityMeasure _).1 ⟨hcont, hpd, by simp [h0]⟩
    refine ⟨F.map norm, (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 ‹_›, ?_,
      fun t ht ↦ ?_⟩
    · rw [Measure.map_apply measurable_norm measurableSet_Iio]
      simp [preimage, (norm_nonneg _).not_gt]
    · simpa using integral_sphereCharFun_map_norm F (congrFun hF) ht
  · rintro ⟨F₀, _, -, hφ⟩
    -- `φ(‖·‖)` is the characteristic function of the mixture of spheres
    have hchar (x : EuclideanSpace ℝ (Fin d)) :
        charFun (((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod F₀).map
          fun z ↦ z.2 • (z.1 : EuclideanSpace ℝ (Fin d))) x = φ ‖x‖ := by
      rw [charFun_map_smul_prod_uniformSphereMeasure, finrank_euclideanSpace_fin,
        hφ _ (norm_nonneg x)]
    refine mem_isotropicClass.2
      ⟨?_, by simp [hφ 0 le_rfl, hd], funext hchar ▸ isPositiveDefiniteSub_charFun⟩
    refine (continuous_of_dominated (F := fun t r ↦ sphereCharFun d (r * t)) (bound := fun _ ↦ 1)
      (fun t ↦ by fun_prop) (fun t ↦ .of_forall fun r ↦ abs_sphereCharFun_le_one d _)
      (integrable_const _) (.of_forall fun r ↦ by fun_prop)).continuousOn.congr hφ

/-- For `d ≥ 1` and real `s`, the function `t ↦ Ω_d(s t)` is an isotropic correlation function
on `ℝ^d`; its mixing measure is the unit mass at `|s|`. -/
theorem sphereCharFun_mul_mem_isotropicClass {d : ℕ} (hd : 1 ≤ d) (s : ℝ) :
    (fun t ↦ sphereCharFun d (s * t)) ∈ isotropicClass d := by
  refine (mem_isotropicClass_iff hd).2 ⟨.dirac |s|, inferInstance, by simp, fun t ht ↦ ?_⟩
  rw [integral_dirac, ← sphereCharFun_abs, abs_mul, abs_of_nonneg ht]

end TauCeti
