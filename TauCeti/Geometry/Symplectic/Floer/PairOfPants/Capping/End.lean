/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# The negative plane datum in the end coordinates of its end at `∞`

The negative plane datum of a period-one Hamiltonian `H`
(`TauCeti.Floer.negativePlanePerturbation`), used to cap an input end of the pair of pants, is
read here in the end coordinates `z = (s, t)` of its end at `∞`, through the end chart `φ_∞`
(`TauCeti.Floer.endChart`).

* **The data.** The negative plane datum of `H` pulls back along `φ_∞` to the datum
  `β(-s - 1) H(t) dt` of the negative PSS plane in its end coordinates
  (`TauCeti.Floer.perturbationPullback_endChart_inf_negativePlanePerturbation`, with
  `TauCeti.Floer.PSSPlane.endComponent`).
* **The equation.** Since `φ_∞` is holomorphic, a solution of the plane equation read through
  `φ_∞` solves the equation of these data
  (`isComplexLinearMap_perturbedMFDeriv_comp_endChart_inf_negativePlanePerturbation` in the
  namespace `TauCeti.SmoothTwoForm`).
* **The energy.** The energy density of the reading is the Jacobian of `φ_∞` times that of the
  solution (`floerEnergyDensity_comp_endChart_inf_negativePlanePerturbation` in the same
  namespace), so on a band of angular width one the energy over a region is the energy over its
  image (`integral_floerEnergyDensity_image_endChart_inf_negativePlanePerturbation` in the
  namespace `TauCeti.SmoothTwoForm`).

These are used by
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Plane` to read the
inserted plane of the capping families in end coordinates.
-/

public section

open Complex Function MeasureTheory Set
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.Floer

variable {X : Type*} {H : ℝ → X → ℝ}

/-- **The negative plane datum in end coordinates.** The pullback of the negative plane datum of
a period-one Hamiltonian `H` along the end chart `φ_∞` of the end at `∞`, evaluated on a tangent
vector `v`, is the component along `v` of the datum `β(-s - 1) H(t) dt` of the negative PSS plane in
its end coordinates. -/
theorem perturbationPullback_endChart_inf_negativePlanePerturbation (hH : Periodic H 1)
    (v : ℝ × ℝ) :
    perturbationPullback (endChart inf)
        (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x Complex.I) v =
      PSSPlane.negative.endComponent H (equivRealProdCLM.symm v) := by
  rw [perturbationPullback_endChart_eq_cylindricalEndLift (negativePlanePerturbation H),
    PSSPlane.endComponent_eq hH]
  funext z x
  rw [negativePlanePerturbation_cylindricalEndLift_apply hH]
  simp

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {H : ℝ → M → ℝ}

/-- **The Floer equation of the negative plane in end coordinates.** If `u` solves the Floer
equation of the negative plane datum of `H` at the image `φ_∞(z)` of `z` under the end chart of the
end at `∞`, then `u ∘ φ_∞` solves at `z` the Floer equation of the datum of the negative PSS plane
in its end coordinates, for the same almost complex structure, because `φ_∞` is holomorphic. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_endChart_inf_negativePlanePerturbation
    (ω : SmoothTwoForm I M) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {z : ℝ × ℝ} {u : ℝ × ℝ → M}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (endChart inf z))
    {J : AlmostComplexStructure (TangentSpace I (u (endChart inf z)))}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x Complex.I) u
        (endChart inf z)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (PSSPlane.negative.endComponent H 1)
        (PSSPlane.negative.endComponent H Complex.I) (u ∘ endChart inf) z).toLinearMap := by
  have h' := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    ((contDiff_endChart inf 1).differentiable one_ne_zero z) hu
    (mdifferentiableAt_negativePlanePerturbation_apply hH hHs _ 1 _)
    (mdifferentiableAt_negativePlanePerturbation_apply hH hHs _ Complex.I _)
    (isComplexLinearMap_fderiv_endChart inf z) h
  rwa [perturbationPullback_endChart_inf_negativePlanePerturbation hH,
    perturbationPullback_endChart_inf_negativePlanePerturbation hH,
    equivRealProdCLM_symm_stdComplexLineReal, equivRealProdCLM_symm_stdComplexLineImag] at h'

/-- **The energy density of the negative plane in end coordinates.** The energy density of
`u ∘ φ_∞` for the datum of the negative PSS plane in its end coordinates is the Jacobian of the end
chart `φ_∞` at `z` times the energy density of `u` for the negative plane datum at `φ_∞(z)`. -/
theorem floerEnergyDensity_comp_endChart_inf_negativePlanePerturbation (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    {z : ℝ × ℝ} {u : ℝ × ℝ → M} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (endChart inf z)) :
    ω.floerEnergyDensity (PSSPlane.negative.endComponent H 1)
        (PSSPlane.negative.endComponent H Complex.I) (u ∘ endChart inf) z =
      (fderiv ℝ (endChart inf) z).det * ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x Complex.I) u
        (endChart inf z) := by
  have h := ω.floerEnergyDensity_perturbationPullback
    (Ks := fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x Complex.I)
    ((contDiff_endChart inf 1).differentiable one_ne_zero z) hu
    (mdifferentiableAt_negativePlanePerturbation_apply hH hHs _ 1 _)
    (mdifferentiableAt_negativePlanePerturbation_apply hH hHs _ Complex.I _)
  rwa [perturbationPullback_endChart_inf_negativePlanePerturbation hH,
    perturbationPullback_endChart_inf_negativePlanePerturbation hH,
    equivRealProdCLM_symm_stdComplexLineReal, equivRealProdCLM_symm_stdComplexLineImag] at h

/-- **The energy of the negative plane in end coordinates.** On a measurable subset `Ω` of a band
`ℝ × [t₀, t₀ + 1)` of angular width one, the energy of `u` for the negative plane datum of `H` over
the image `φ_∞(Ω)` under the end chart of the end at `∞` is the energy of `u ∘ φ_∞` over `Ω` for the
datum of the negative PSS plane in its end coordinates. -/
theorem integral_floerEnergyDensity_image_endChart_inf_negativePlanePerturbation
    (ω : SmoothTwoForm I M) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {Ω : Set (ℝ × ℝ)} {t₀ : ℝ}
    (hΩm : MeasurableSet Ω) (hΩb : Ω ⊆ univ ×ˢ Ico t₀ (t₀ + 1)) {u : ℝ × ℝ → M}
    (hu : ∀ z ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (endChart inf z)) :
    ∫ y in endChart inf '' Ω, ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x Complex.I) u y =
      ∫ z in Ω, ω.floerEnergyDensity (PSSPlane.negative.endComponent H 1)
        (PSSPlane.negative.endComponent H Complex.I) (u ∘ endChart inf) z :=
  (volume.prod volume).integral_image_eq_integral_of_eq_abs_det_smul hΩm
    ((injOn_endChart_univ_prod_Ico inf t₀).mono hΩb)
    (fun z _ ↦ ((contDiff_endChart inf 1).differentiable one_ne_zero z).hasFDerivAt
      |>.hasFDerivWithinAt)
    fun z hz ↦ by
      rw [abs_of_nonneg (det_fderiv_endChart_nonneg inf z), smul_eq_mul,
        ω.floerEnergyDensity_comp_endChart_inf_negativePlanePerturbation hH hHs (hu z hz)]

end TauCeti.SmoothTwoForm
