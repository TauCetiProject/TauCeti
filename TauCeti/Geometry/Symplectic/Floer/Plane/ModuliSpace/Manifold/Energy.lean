/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Basic
import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.CapClass

/-!
# The energy of Floer planes at capped orbits

Let `σ` be a closed nondegenerate two-form on a closed manifold `M`, and let `p` be a PSS plane with
end sign `ε = ±1`. Let `K` and `J` be smooth Floer data on the plane, equal to `H(t) dt` and
`J_e(t)` far out on the end, with `J` tamed by `σ`. A Floer plane `u`
(`TauCeti.SmoothTwoForm.IsFloerPlane`) whose asymptotic loop is a contractible one-periodic orbit
`x` of `H` is itself a disc bounded by `x`, up to a reparametrization, so it determines a cap class
`κ_u` of its orbit (`TauCeti.SmoothTwoForm.IsFloerPlane.capClass`). This file proves

`E(u) = ε A(x, κ_u) - ∫ R_K(u)`,

where `A` is the capped action (`TauCeti.Floer.CappedOrbit.action`) and `R_K` is the curvature of
`K`. At another cap class `κ` of the orbit the action changes by the area of `κ_u - κ`.

The perturbation `K` need not be the one given by `H`
(`TauCeti.Floer.PSSPlane.perturbation`): it can be changed over a compact part of the plane, as is
done to achieve transversality. The form `σ` need not be weakly exact, and the orbit need not be
nondegenerate. That `x` is contractible is no restriction, since the plane caps its asymptotic loop
(`TauCeti.SmoothTwoForm.IsFloerPlane.mem_contractiblePeriodicSolutions`). Finite energy and
`C⁰`-convergence of the loops of `u` suffice, because the loops then converge in `C¹`
(`TauCeti.SmoothTwoForm.IsFloerPlane.hasLoopLimit`).

**Proof.** Off a disc, `K` is the perturbation of `H`, and for such a perturbation this is
`integral_floerEnergyDensity_eq_endSign_mul_action_add_area_of_eqOn`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerPlane.capClass`: the cap class of its orbit swept by a Floer plane.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerPlane`:

* `integral_floerEnergyDensity_eq_endSign_mul_action`: the energy at the cap class of the plane.
* `integral_floerEnergyDensity_eq_endSign_mul_action_add_area`: the energy at any cap class.
* `neg_le_endSign_mul_hamiltonianAction`: the bound `ε A(x, κ_u) ≥ -C` on the action, where `-C`
  is a lower bound of the integrated curvature of `K`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the planes of the PSS maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1, on the energy identity for Hamiltonian
  perturbations.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsFloerPlane

open Floer Floer.PSSPlane

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M} {p : PSSPlane}
  (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {V : ℝ → (x : M) → TangentSpace I x} {x : contractiblePeriodicSolutions V 1} {u : ℝ × ℝ → M}

/-- **The cap class of a Floer plane.** A Floer plane asymptotic to a contractible one-periodic
orbit `x` sweeps out a disc bounded by `x`. This is its class as a cap class of `x`
(`TauCeti.Floer.PSSPlane.orbitCapClass`), for homomorphisms `a` and `c` on `H₂(M; ℤ)`, such as the
area and the first Chern number. -/
def capClass (hu : IsFloerPlane σ p K J x.val u) : OrbitCapClass a c x :=
  p.orbitCapClass a c hu.contMDiff_one.continuous fun t ↦ hu.tendsto t

/-- The defining equation of `TauCeti.SmoothTwoForm.IsFloerPlane.capClass`. -/
theorem capClass_def (hu : IsFloerPlane σ p K J x.val u) :
    hu.capClass a c = p.orbitCapClass a c hu.contMDiff_one.continuous fun t ↦ hu.tendsto t :=
  (rfl)

variable {a} [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {H : ℝ → M → ℝ} {T₀ : ℝ} {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

section Energy

variable (hu : IsFloerPlane σ p K J x.val u) (hσ : σ.IsNondegenerate)
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hσ.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)

include hK hKH hH hJ hJt hJe

/-- **The energy identity of a Floer plane at a capped orbit.** Let `σ` be a closed nondegenerate
two-form on a closed manifold `M`, whose integral over spheres is `a` of their Hurewicz classes. Let
`K` and `J` be smooth Floer data on the PSS plane `p` with end sign `ε`, equal beyond the height
`T₀` of its end to `H(t) dt`, for a smooth one-periodic Hamiltonian `H`, and to `J_e(t)`, with `J`
tamed by `σ`. Let `u` be a Floer plane whose asymptotic loop is a contractible one-periodic orbit
`x` of `H`. Then for every cap class `κ` of `x` the energy of `u` is `ε` times the sum of
`A(x, κ)` and the area of `κ_u - κ`, minus the integrated curvature of `K`, where `κ_u` is the cap
class of `x` swept by `u`. -/
theorem integral_floerEnergyDensity_eq_endSign_mul_action_add_area (κ : OrbitCapClass a c x) :
    ∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      p.endSign * (CappedOrbit.action (hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs) hσ₁
          hdσ ha H ⟨x, κ⟩ + PeriodGroup.area _ _ (hu.capClass a c -ᵥ κ)) -
        ∫ z, σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- Off a disc `K` is the perturbation given by `H`.
  have hKH' (v : ℂ) : EqOn (fun z x ↦ K (equivRealProdCLM.symm z) x v)
      (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x v)
      (equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * Real.pi * max T₀ 2)))ᶜ :=
    fun z hz ↦ by
      have hz' : Real.exp (2 * Real.pi * max T₀ 2) < ‖equivRealProdCLM.symm z‖ := by simpa using hz
      simp only [p.eq_perturbation_of_exp_le_norm hKH le_rfl hz'.le]
  have hcap := hσ.integral_floerEnergyDensity_eq_endSign_mul_action_add_area_of_eqOn
    (γ := orbitLoop x) hH (hHs.of_le (by simp)) ((hK 1).of_le (by simp))
    ((hK Complex.I).of_le (by simp)) (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall _ _)) (hKH' 1) (hKH' Complex.I) (hu.contMDiff hσ hK hJ)
    (fun t ↦ by simpa using hu.tendsto t) (hu.hasLoopLimit hσ hK hKH hH hHs hJ hJt hJe) (ha _)
    (exists_isSmoothBasedCap_orbitLoop
      (hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs) x) hu.integrable
    (OrbitCapClass.toSphericalCapClass κ)
  rw [CappedOrbit.action_def, OrbitCapClass.vsub_def, capClass_def,
    toSphericalCapClass_orbitCapClass, SphericalCapClass.neg_vsub_eq_vsub_rev]
  exact hcap

/-- **The energy of a Floer plane is the action at its own cap class, up to the curvature term.** In
the setting of `integral_floerEnergyDensity_eq_endSign_mul_action_add_area`, the energy of `u` is
`ε A(x, κ_u)` minus the integrated curvature of `K`, where `κ_u` is the cap class of `x` swept by
`u`. -/
theorem integral_floerEnergyDensity_eq_endSign_mul_action :
    ∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      p.endSign * CappedOrbit.action (hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs) hσ₁
          hdσ ha H ⟨x, hu.capClass a c⟩ -
        ∫ z, σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  rw [hu.integral_floerEnergyDensity_eq_endSign_mul_action_add_area c hσ ha hK hKH hH hHs hJ hJt
    hJe (hu.capClass a c), OrbitCapClass.vsub_self, map_zero, add_zero]

end Energy

section Action

variable (hu : IsFloerPlane σ p K J x.val u) {hσ₁ : IsSmoothForm I 1 σ.val}
  {hdσ : mextDeriv σ.val = 0} (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)

include hK hKH hH hJ hJt hJe

/-- **The action bound for a Floer plane.** If the integrated curvature of `K` along the Floer plane
`u` is at least `-C`, then `ε A(x, κ_u) ≥ -C`, where `ε` is the end sign and `κ_u` is the cap class
of the orbit `x` swept by `u`: the energy of `u` is nonnegative. One constant `C` serves for all
maps `u`, by `exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm` in
`TauCeti.SmoothTwoForm.IsNondegenerate`. -/
theorem neg_le_endSign_mul_hamiltonianAction {C : ℝ}
    (hC : -C ≤ ∫ z, σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    -C ≤ p.endSign * CappedOrbit.hamiltonianAction hσ ha hHs ⟨x, hu.capClass a c⟩ := by
  have hE := hu.integral_floerEnergyDensity_eq_endSign_mul_action c hσ.isNondegenerate ha hK hKH hH
    hHs hJ hJt hJe
  have h₀ := integral_nonneg_of_ae (μ := volume)
    (.of_forall fun z ↦ hu.floerEnergyDensity_nonneg hσ.isNondegenerate z (hJt z (u z)))
  rw [hE] at h₀
  exact hC.trans (sub_nonneg.1 h₀)

end Action

end TauCeti.SmoothTwoForm.IsFloerPlane
