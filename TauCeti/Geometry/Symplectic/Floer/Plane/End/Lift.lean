/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart

/-!
# The Floer equation and the energy on the end of a PSS plane

Let `𝔎` be a perturbation on a PSS plane that is the cylindrical datum `H(t) dt` on the part
`ε s ≥ T₀` of the end, for a period-one Hamiltonian `H` on a symplectic vector space, and let `ψ`
be the end lift `z ↦ exp (2π ε z)` in real coordinates. There the pullback of `𝔎` along `ψ` is
`H(t) dt` (`TauCeti.Floer.PSSPlane.perturbationPullback_realChart_cylindricalEndLift_of_le`), so
the perturbed derivative of `u ∘ ψ` for `H(t) dt` is that of `u` for `𝔎`, read through `ψ`
(`TauCeti.SymplecticForm.perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le`).
This file draws the two consequences on the end: `ψ` carries solutions of the Floer equation of the
plane to solutions of the Floer equation of a cylinder and back, and it preserves the energy.

## Main results

* `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift`:
  a solution `u` of the Floer equation for `𝔎` read along the end lift `ψ` solves the Floer
  equation of a cylinder for the datum `H(t) dt` there.
* `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift`:
  conversely, if `u ∘ ψ` solves the Floer equation of a cylinder there, then `u` solves the Floer
  equation for `𝔎`, since the derivative of `ψ` is complex linear and onto.
* `TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_eq`
  and `TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_le`:
  the energy of `u ∘ ψ` over a part of `{ε s ≥ T₀}` in a half-open band `t₀ ≤ t < t₀ + 1` is the
  energy of `u` over its image, and over a band `P × [0, 1]` it is at most the energy of `u` over
  any set containing the image.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  ends of the PSS planes as Floer half-cylinders.
-/

public section

open Set Function MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)

namespace TauCeti

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : PSSPlane} {H : ℝ → V → ℝ} {ω : SymplecticForm V} {u : ℝ × ℝ → V}
  {𝔎 : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ}

omit [FiniteDimensional ℝ V] in
/-- On the part `ε s ≥ T₀` of the end, where `𝔎` is `H(t) dt`, the perturbation at the image of
`(s, t)` is differentiable in the target point wherever `H(t)` is. -/
private theorem differentiableAt_perturbation_realChart
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1) {y : V}
    (hHd : DifferentiableAt ℝ (H ζ.2) y) (v : ℂ) :
    DifferentiableAt ℝ
      (fun x ↦ 𝔎 (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) x v) y := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
  have hre : T₀ ≤ p.endSign *
      (p.endCoord (p.cylindricalEndLift (Complex.equivRealProdCLM.symm ζ))).re := by
    rw [re_endCoord_cylindricalEndLift]
    simpa using hζ
  simp_rw [hKH _ _ (p.cylindricalEndLift_ne_zero _) hre, smul_apply, smul_eq_mul,
    p.apply_im_endCoord_cylindricalEndLift hH, Complex.equivRealProdCLM_symm_apply_im]
  exact hHd.mul_const _

/-- On the part `ε s ≥ T₀` of the end, the perturbed derivative of a map `v` for the cylindrical
datum `H(t) dt` is its perturbed derivative for the pullback of `𝔎` along the end lift. -/
theorem perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) (v : ℝ × ℝ → V) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1) :
    ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v ζ =
      ω.perturbedFDeriv
        (perturbationPullback (realChart p.cylindricalEndLift)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineReal)
        (perturbationPullback (realChart p.cylindricalEndLift)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineImag) v ζ :=
  ω.perturbedFDeriv_congr _
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_cylindricalEndLift_of_le p hKH hH hζ]
      simp [stdComplexLineReal_eq])
    (funext fun x ↦ by
      rw [perturbationPullback_realChart_cylindricalEndLift_of_le p hKH hH hζ]
      simp [stdComplexLineImag_eq])

/-- **The end of a PSS plane solves the Floer equation of a cylinder.** Let `𝔎` be a perturbation
that is `H(t) dt` on the part `ε s ≥ T₀` of the end of a PSS plane, and let `u` solve the Floer
equation `(du - X_𝔎)^{0,1} = 0` for the almost complex structure `J` at the image `ψ(ζ)` of a point
`ζ = (s, t)` with `ε s ≥ T₀` under the end lift `ψ` in real coordinates, where `H(t)` is
differentiable at `u(ψ(ζ))`. Then `u ∘ ψ` solves the Floer equation
`∂_s v + J (∂_t v - X_{H_t}(v)) = 0` of a cylinder at `ζ`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {J : AlmostComplexStructure V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1)
    (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hHd : DifferentiableAt ℝ (H ζ.2) (u (realChart p.cylindricalEndLift ζ)))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift) ζ :
        ℝ × ℝ →ₗ[ℝ] V) := by
  rw [perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH _ hζ]
  exact ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback
    (Ks := fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I)
    ((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable one_ne_zero ζ)
    hu (differentiableAt_perturbation_realChart hKH hH hζ hHd 1)
    (differentiableAt_perturbation_realChart hKH hH hζ hHd Complex.I)
    (isComplexLinearMap_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _)) hfloer

/-- **The Floer equation of a cylinder on the end of a PSS plane gives that of the plane.** This is
the converse of
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift`. Let
`𝔎` be a perturbation that is `H(t) dt` on the part `ε s ≥ T₀` of the end of a PSS plane, and let
`ψ` be the end lift in real coordinates. At a point `ζ = (s, t)` with `ε s ≥ T₀` where `u` is
differentiable at `ψ(ζ)` and `𝔎` is differentiable in the target point at `u(ψ(ζ))`, if `u ∘ ψ`
solves the Floer equation `∂_s v + J (∂_t v - X_{H_t}(v)) = 0` of a cylinder at `ζ`, then `u` solves
the Floer equation `(du - X_𝔎)^{0,1} = 0` of the plane at `ψ(ζ)`. The derivative of `ψ` is complex
linear and onto, so it cancels. -/
theorem isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {J : AlmostComplexStructure V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1)
    (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hK : ∀ v, DifferentiableAt ℝ
      (fun x ↦ 𝔎 (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) x v)
      (u (realChart p.cylindricalEndLift ζ)))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift) ζ :
        ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  rw [perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH _ hζ,
    ω.perturbedFDeriv_perturbationPullback
      ((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable one_ne_zero ζ)
      hu (hK 1) (hK Complex.I), ContinuousLinearMap.toLinearMap_comp] at hfloer
  have hφ := isComplexLinearMap_fderiv_realChart (z := ζ) (p.hasDerivAt_cylindricalEndLift _)
  -- The derivative of the end lift is onto, since its determinant is positive.
  have hsurj : Surjective (fderiv ℝ (realChart p.cylindricalEndLift) ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
    ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (p.det_fderiv_realChart_cylindricalEndLift_pos ζ).ne'))).2
  exact hfloer.of_comp_of_surjective hφ hsurj

/-- On the part `ε s ≥ T₀` of the end, where the perturbation `𝔎` is `H(t) dt`, the energy
density of `u ∘ ψ` for the cylindrical datum `H(t) dt` is the Jacobian of the end lift `ψ` times the
energy density of `u` for `𝔎`. -/
private theorem floerEnergyDensity_comp_realChart_cylindricalEndLift
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1)
    (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hHd : DifferentiableAt ℝ (H ζ.2) (u (realChart p.cylindricalEndLift ζ))) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift) ζ =
      (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
        ω.floerEnergyDensity (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart p.cylindricalEndLift ζ) := by
  rw [floerEnergyDensity_def,
    perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH _ hζ,
    ← floerEnergyDensity_def]
  exact ω.floerEnergyDensity_perturbationPullback
    (Ks := fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I)
    ((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable one_ne_zero ζ)
    hu (differentiableAt_perturbation_realChart hKH hH hζ hHd _)
    (differentiableAt_perturbation_realChart hKH hH hζ hHd _)

/-- **The energy of a part of the end of a PSS plane.** Let `𝔎` be a perturbation that is
`H(t) dt` on the part `ε s ≥ T₀` of the end of a PSS plane, and let `S` be a measurable set whose
points `ζ = (s, t)` satisfy `ε s ≥ T₀` and `t₀ ≤ t < t₀ + 1`. If `u` is differentiable on the
image of `S` under the end lift `ψ` in real coordinates, and `H(t)` is differentiable at `u(ψ(ζ))`
for every `ζ = (s, t)` in `S`, then the energy of `u ∘ ψ` for the cylindrical datum `H(t) dt` over
`S` is the energy of `u` over `ψ(S)`. -/
theorem setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_eq
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hST : ∀ ζ ∈ S, T₀ ≤ p.endSign * ζ.1) {t₀ : ℝ} (hSt : ∀ ζ ∈ S, ζ.2 ∈ Ico t₀ (t₀ + 1))
    (hu : ∀ ζ ∈ S, DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hHd : ∀ ζ ∈ S, DifferentiableAt ℝ (H ζ.2) (u (realChart p.cylindricalEndLift ζ))) :
    ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart p.cylindricalEndLift) z) =
      ∫⁻ z in realChart p.cylindricalEndLift '' S, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  p.setLIntegral_ofReal_comp_realChart_cylindricalEndLift_eq hS hSt fun ζ hζ ↦
    floerEnergyDensity_comp_realChart_cylindricalEndLift hKH hH (hST ζ hζ) (hu ζ hζ) (hHd ζ hζ)

/-- **The energy of the end of a PSS plane.** Let `𝔎` be a perturbation that is `H(t) dt` on the
part `ε s ≥ T₀` of the end of a PSS plane, and let `P` be a measurable set of longitudinal
coordinates with `ε s ≥ T₀` on `P`. If `u` is differentiable on the image of the band
`P × [0, 1]` under the end lift `ψ` in real coordinates, `H(t)` is differentiable at `u(ψ(ζ))`
for every `ζ = (s, t)` in the band, and `U` contains its image, then the energy of `u ∘ ψ` for the
cylindrical datum `H(t) dt` over `P × [0, 1]` is at most the energy of `u` over `U`. -/
theorem setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_le
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {P : Set ℝ} (hP : MeasurableSet P) (hPT : ∀ s ∈ P, T₀ ≤ p.endSign * s)
    {U : Set (ℝ × ℝ)} (hU : ∀ ζ ∈ P ×ˢ Icc 0 1, realChart p.cylindricalEndLift ζ ∈ U)
    (hu : ∀ ζ ∈ P ×ˢ Icc 0 1, DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hHd : ∀ ζ ∈ P ×ˢ Icc 0 1,
      DifferentiableAt ℝ (H ζ.2) (u (realChart p.cylindricalEndLift ζ))) :
    ∫⁻ z in P ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart p.cylindricalEndLift) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  p.setLIntegral_ofReal_comp_realChart_cylindricalEndLift_le hP hU fun ζ hζ ↦
    have hζ' : ζ ∈ P ×ˢ Icc 0 1 := ⟨hζ.1, Ico_subset_Icc_self hζ.2⟩
    floerEnergyDensity_comp_realChart_cylindricalEndLift hKH hH (hPT ζ.1 hζ.1) (hu ζ hζ')
      (hHd ζ hζ')

end SymplecticForm

end TauCeti
