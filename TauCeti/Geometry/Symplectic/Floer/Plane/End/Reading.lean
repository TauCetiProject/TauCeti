/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# The end of a Floer plane whose perturbation is arbitrary on a disc

Let `K` be a perturbation of the plane which outside the disc of radius `exp (2πT)`, `T ≥ 2`, is
the perturbation of the positive PSS plane given by a Hamiltonian `H`; on the disc it is arbitrary.
Such perturbations are needed for transversality. On the part `s ≥ T` of the end, read in the end
lift `ℓ` of the positive plane, the datum is `H(t) dt`, so there

* the energy density of `u ∘ ℓ` is the Jacobian of `ℓ` times that of `u`
  (`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_realChart_of_forall_exp_le`);
* if `u` solves the Floer equation of `K` with finite energy, then `u ∘ ℓ` solves that of `H(t) dt`,
  with at most the energy of `u`
  (`TauCeti.SmoothTwoForm.isComplexLinearMap_comp_realChart_of_forall_exp_le` and
  `TauCeti.SmoothTwoForm.integrableOn_and_setIntegral_comp_realChart_le_of_forall_exp_le`).

The negative plane is the positive plane for the reflected Hamiltonian `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so this treats both signs of the end.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

open Complex Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T : ℝ} {u : ℝ × ℝ → M}

omit [IsManifold I (⊤ : ℕ∞) M] [TopologicalSpace M] [ChartedSpace G M] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At the points of the end beyond `T` the perturbation is that of the positive plane. -/
private theorem apply_realChart_eq (hKH : ∀ w, Real.exp (2 * Real.pi * T) ≤ ‖w‖ →
      K w = positive.perturbation H w) {z : ℝ × ℝ} (hz : T ≤ z.1) (v : ℂ) :
    (fun x ↦ K (equivRealProdCLM.symm (realChart positive.cylindricalEndLift z)) x v) =
      fun x ↦ positive.perturbation H
        (equivRealProdCLM.symm (realChart positive.cylindricalEndLift z)) x v := by
  rw [hKH _ (by
    rw [norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hz Real.two_pi_pos.le)]

/-- **The Floer equation on the end.** Let `K` be the perturbation of the positive plane given by
`H` outside the disc of radius `exp (2πT)`, `T ≥ 2`. Where `u` solves the Floer equation of `K` at
the image `ℓ(z)` of a point with `s ≥ T` under the end lift, `u ∘ ℓ` solves at `z` the Floer
equation of the cylinder for `H(t) dt` and the same almost complex structure. -/
theorem isComplexLinearMap_comp_realChart_of_forall_exp_le (hT : 2 ≤ T)
    (hKH : ∀ w, Real.exp (2 * Real.pi * T) ≤ ‖w‖ → K w = positive.perturbation H w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {z : ℝ × ℝ}
    (hz : T ≤ z.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart positive.cylindricalEndLift z))
    {J : AlmostComplexStructure (TangentSpace I (u (realChart positive.cylindricalEndLift z)))}
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift z)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart positive.cylindricalEndLift) z).toLinearMap := by
  refine ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_positive hH hHs (hT.trans hz) hu ?_
  rwa [ω.perturbedMFDeriv_congr_perturbation
    (Ks' := fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) u
    (apply_realChart_eq hKH hz 1) (apply_realChart_eq hKH hz Complex.I)] at hfl

/-- **The energy density on the end.** Let `K` be the perturbation of the positive plane given by
`H` outside the disc of radius `exp (2πT)`, `T ≥ 2`. At a point with `s ≥ T`, the energy density of
`u ∘ ℓ` for `H(t) dt` is the Jacobian of the end lift `ℓ` times that of `u` for `K`. -/
theorem floerEnergyDensity_comp_realChart_of_forall_exp_le (hT : 2 ≤ T)
    (hKH : ∀ w, Real.exp (2 * Real.pi * T) ≤ ‖w‖ → K w = positive.perturbation H w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {z : ℝ × ℝ}
    (hz : T ≤ z.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart positive.cylindricalEndLift z)) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart positive.cylindricalEndLift) z =
      (fderiv ℝ (realChart positive.cylindricalEndLift) z).det *
        ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u
          (realChart positive.cylindricalEndLift z) := by
  rw [ω.floerEnergyDensity_comp_realChart_positive hH hHs (hT.trans hz) hu,
    ω.floerEnergyDensity_congr_perturbation (Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
      (Ks' := fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) u
      (apply_realChart_eq hKH hz 1) (apply_realChart_eq hKH hz Complex.I)]

variable (hT : 2 ≤ T)
  (hKH : ∀ w, Real.exp (2 * Real.pi * T) ≤ ‖w‖ → K w = positive.perturbation H w)
  (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
  (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u)

include hT hKH hH hHs hu

/-- **The end of a plane of finite energy has finite energy.** If the energy density of `u` for `K`
is nonnegative and integrable, with integral at most `A`, then the energy density of `u ∘ ℓ` for
`H(t) dt` is integrable over the half-strip `[T, ∞) × [0, 1)`, with integral at most `A`. -/
theorem integrableOn_and_setIntegral_comp_realChart_le_of_forall_exp_le
    (hnn : ∀ z, 0 ≤ ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z)
    (hint : Integrable (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u)) {A : ℝ}
    (hA : ∫ z, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤ A) :
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart positive.cylindricalEndLift)) (Ici T ×ˢ Ico 0 1) ∧
      ∫ z in Ici T ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart positive.cylindricalEndLift) z ≤ A := by
  have hS : MeasurableSet (Ici T ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ici.prod measurableSet_Ico
  have h {ζ : ℝ × ℝ} (hζ : ζ ∈ Ici T ×ˢ Ico (0 : ℝ) 1) :=
    (floerEnergyDensity_comp_realChart_of_forall_exp_le (ω := ω) hT hKH hH hHs hζ.1 (hu _)).symm
  refine ⟨((positive.integrableOn_det_mul_comp_realChart_cylindricalEndLift hint
    measurableSet_Ici).mono_set (prod_mono_right Ico_subset_Icc_self)).congr_fun
      (fun _ hζ ↦ h hζ) hS, ?_⟩
  rw [← setIntegral_congr_fun hS fun _ hζ ↦ h hζ]
  exact (setIntegral_det_mul_comp_le_integral hS
    ((positive.injOn_realChart_cylindricalEndLift 0).mono
      (prod_mono (subset_univ _) (by rw [zero_add])))
    (fun ζ _ ↦ (contDiff_realChart (positive.contDiff_cylindricalEndLift (n := 1))).differentiable
      one_ne_zero ζ)
    (fun ζ _ ↦ (positive.det_fderiv_realChart_cylindricalEndLift_pos ζ).le) hnn hint).trans hA

end TauCeti.SmoothTwoForm
