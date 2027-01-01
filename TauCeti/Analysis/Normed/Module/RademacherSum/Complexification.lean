/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Projection
public import TauCeti.Probability.Distributions.Gaussian.Complexification.Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.CountableFamily
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Distributions.Gaussian.Complexification.Embedding

/-!
# Rademacher projections on complexifications

On each finite cube, the norm of the first-order Walsh projection can only increase
when passing from a real space to a complexification with an isometric real inclusion
(`LinearIsometry.eLpNorm_rademacherProjection_le`). If the real part is also contractive,
the loss is at most a factor of two for `1 ≤ p ≤ ∞`.

For the Gaussian complexification at the same finite exponent, the admissible bounds
coincide exactly. Thus real-sign projection estimates pass between real spaces and
their Gaussian complexifications without changing constants or the dimension of the cube.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, pp. 113–114.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p C : ℝ≥0∞}

/-- A Rademacher projection bound for a real space transfers to its complexification with
loss at most two if both the real inclusion and the real part are contractions. This includes
the essential supremum. -/
theorem LinearEquiv.eLpNorm_rademacherProjection_le_two_mul
    {E Z : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup Z] [NormedSpace ℂ Z] (e : Z ≃ₗ[ℂ] Complexification E)
    (hr : ∀ x, ‖e.symm (Complexification.ofReal x)‖ ≤ ‖x‖)
    (hc : ∀ z, ‖(e z).re‖ ≤ ‖z‖) (hp : 1 ≤ p)
    (hC : ∀ g : (ι → ZMod 2) → E, eLpNorm (rademacherProjection g) p (uniformOn Set.univ) ≤
      C * eLpNorm g p (uniformOn Set.univ)) (f : (ι → ZMod 2) → Z) :
    eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
      2 * C * eLpNorm f p (uniformOn Set.univ) := by
  have hcoord (L : Z →ₗ[ℝ] E) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) :
      eLpNorm (fun x ↦ ‖L (rademacherProjection f x)‖ₑ) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ) := by
    rw [eLpNorm_eNorm (fun x ↦ L (rademacherProjection f x)) .of_discrete]
    simp_rw [L.map_rademacherProjection]
    refine (hC _).trans (mul_le_mul' le_rfl ?_)
    exact eLpNorm_mono_eNorm .of_discrete fun x ↦ eNorm_le_iff_norm_le.mpr (hL (f x))
  have him (z : Z) : ‖(e z).im‖ ≤ ‖z‖ := by
    simpa [Complexification.smul_re, norm_smul] using hc (Complex.I • z)
  have hsum (z : Z) : ‖z‖ ≤ ‖(e z).re‖ + ‖(e z).im‖ := by
    have hz := congrArg e.symm (Complexification.re_add_I_smul_im (e z))
    rw [map_add, map_smul, e.symm_apply_apply] at hz
    refine (congrArg norm hz.symm).trans_le ((norm_add_le _ _).trans (add_le_add (hr _) ?_))
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hr _
  let R := Complexification.reLm E ∘ₗ (e.restrictScalars ℝ).toLinearMap
  let I := Complexification.imLm E ∘ₗ (e.restrictScalars ℝ).toLinearMap
  have hR := hcoord R (by simpa [R] using hc)
  have hI := hcoord I (by simpa [I] using him)
  rw [mul_assoc, two_mul]
  refine le_trans ?_ ((eLpNorm_add_le hp).trans (add_le_add hR hI))
  apply eLpNorm_mono_eNorm .of_discrete
  intro x
  simp only [Pi.add_apply, eNorm_eq_self, R, I, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
    Complexification.reLm_apply, Complexification.imLm_apply]
  simpa only [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm] using
    ENNReal.ofReal_le_ofReal (hsum (rademacherProjection f x))

namespace TauCeti

open GaussianComplexification

/-- At the matching exponent, the Gaussian complexification and the original real normed
space admit exactly the same Rademacher projection bounds on each finite cube. -/
theorem rademacherProjection_bound_gaussianComplexification_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    (∀ g : (ι → ZMod 2) → GaussianComplexification p E,
      eLpNorm (rademacherProjection g) p (uniformOn Set.univ) ≤
        C * eLpNorm g p (uniformOn Set.univ)) ↔
    (∀ f : (ι → ZMod 2) → E, eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
      C * eLpNorm f p (uniformOn Set.univ)) := by
  refine ⟨fun h ↦ ofRealLI.eLpNorm_rademacherProjection_le h, fun h f ↦ ?_⟩
  let J := toGaussianLpₗᵢ (p := p) (X := E)
  rw [← J.eLpNorm_comp f, ← J.eLpNorm_comp (rademacherProjection f)]
  refine eLpNorm_le_mul_of_ae_section_le _ _ Fact.out ?_
  -- For a fixed Gaussian pair the embedding acts by one real linear map on the whole cube.
  let L (a : ℝ × ℝ) : GaussianComplexification p E →ₗ[ℝ] E :=
    (eLpNorm id p (gaussianReal 0 1)).toReal⁻¹ •
      (a.1 • reCLM.toLinearMap + a.2 • imCLM.toLinearMap)
  have hrep (g : (ι → ZMod 2) → GaussianComplexification p E) :
      ∀ᵐ a ∂(gaussianReal 0 1).prod (gaussianReal 0 1), ∀ x, J (g x) a = L a (g x) :=
    ae_all_iff.mpr fun x ↦ toGaussianLpₗᵢ_ae_eq (g x)
  filter_upwards [hrep f, hrep (rademacherProjection f)] with a ha ha'
  simp_rw [ha', ha, (L a).map_rademacherProjection]
  exact h _

end TauCeti
