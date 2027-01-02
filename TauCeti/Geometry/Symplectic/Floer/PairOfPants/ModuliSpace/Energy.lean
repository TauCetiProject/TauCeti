/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Class
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Velocity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.LoopLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.LoopLimit

/-!
# The energy of Floer pairs of pants at capped orbits

Let `σ` be a closed nondegenerate two-form on a closed manifold `M`, and let `K` and `J` be smooth
Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every
end `q`, with `J` tamed by `σ`. Let `u` be a Floer pair of pants
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) whose asymptotic loops are contractible one-periodic
orbits `x_q` of the `H_q`. For cap classes `κ_q` of the orbits this file proves

`E(u) = A(x_0, κ_0) + A(x_1, κ_1) - A(x_∞, κ_∞) + σ(A_u) - ∫_S R_K(u)`,

where `A(x, κ)` is the capped action (`TauCeti.Floer.CappedOrbit.action`), `R_K` is the curvature of
`K`, and `A_u` is the class of `u` relative to the `κ_q`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`): the class by which the cap class glued
from `κ_0` and `κ_1` along `u` differs from `κ_∞`. It is the class whose first Chern number enters
the index of the linearized operator at `u`
(`IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the
namespace `TauCeti.SmoothTwoForm`).

The form `σ` need not be weakly exact, and the orbits need not be nondegenerate. A Floer pair of
pants is only assumed to have finite energy and `C⁰`-convergent ends. What the identity needs beyond
this is that the loops of `u` converge in `C¹` along the ends
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.hasLoopLimit`), which is a form of
`TauCeti.SmoothTwoForm.IsFloerPairOfPants.tendsto_tangentBundle_mfderiv`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `isFloerPairOfPants_of_forall_tendsto`: a `C¹` solution of the Floer equation whose loops along
  the ends converge in `C⁰` to contractible orbits has finite energy.
* `IsFloerPairOfPants.hasLoopLimit`: the loops along the ends converge in `C¹`.
* `IsFloerPairOfPants.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action`: the energy
  identity.
* `IsFloerPairOfPants.hamiltonianAction_le_add_add_area_productClass_add`: the lower bound for the
  area of the class of a Floer pair of pants, as a bound for the action of its output.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1, on the energy identity for Hamiltonian
  perturbations.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section LoopLimit

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : Puncture → ℝ → M} {u : ℝ × ℝ → M}

/-- **The loops of a Floer pair of pants converge in `C¹`.** Along every end `q` of a Floer pair of
pants `u` in a closed manifold, read in the end chart with the height growing towards the puncture,
the loops of `u` converge together with their velocities to the asymptotic loop. The angular
coordinate is that of the end chart, so on the output end the loop `x_∞`, which is read in the
positive end chart, is run backwards. -/
theorem IsFloerPairOfPants.hasLoopLimit (hu : IsFloerPairOfPants ω K J x u)
    (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) (q : Puncture) :
    HasLoopLimit I (fun z ↦ u (endChart q (q.endSign * z.1, z.2)))
      fun t ↦ x q (q.endSign * t) := by
  have h := hω.hasLoopLimit_endSign_mul (hHs q)
    (hu.mem_periodicSolutions hω hK hKH hH hHs hJ hJt hJe q)
    (hu.contMDiffOn_one.comp (contDiff_positiveEndChart q 1).contMDiff.contMDiffOn
      fun _ hz ↦ positiveEndChart_mem_thricePuncturedSphereReal hz.1)
    fun t ↦ hu.tendsto_tangentBundle_mfderiv hω hK hKH hH hHs hJ hJt hJe q t (0, q.endSign)
  simpa only [endChart_eq_positiveEndChart, comp_apply] using h

end LoopLimit

/-! ### The energy at capped orbits -/

section Capped

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {u : ℝ × ℝ → M}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **Solutions with contractible limit orbits are Floer pairs of pants.** Let `σ` be a closed
nondegenerate two-form on a closed manifold `M`, whose integral over spheres is `a` of their
Hurewicz classes. Let `K` and `J` be smooth Floer data on the pair of pants, equal beyond the height
`T₀` on every end `q` to `H_q(t) dt` for smooth one-periodic Hamiltonians `H_q` and, in the positive
end chart, to `J_q(t)`, with `J` tamed by `σ`. If `u` is a `C¹` solution of the Floer equation on
`S` whose loops along the ends converge in `C⁰` to contractible one-periodic orbits `x_q` of the
`H_q`, then `u` has finite energy, so it is a Floer pair of pants. -/
theorem isFloerPairOfPants_of_forall_tendsto (hσ : σ.IsNondegenerate)
    {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hlim : ∀ q t, Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t)
      (𝓝 ((x q).val (q.endSign * t)))) :
    IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u := by
  have hus := hσ.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv
    isOpen_thricePuncturedSphereReal hJ (fun z hz x ↦ hK z hz x 1)
    (fun z hz x ↦ hK z hz x Complex.I) hu hfl
  -- Along the ends `u` converges in `C¹`, as a Floer half-cylinder with convergent loops.
  have hL (q : Puncture) : HasLoopLimit I (fun z ↦ u (endChart q (q.endSign * z.1, z.2)))
      (x q).val := by
    obtain ⟨hJq, hJqt, -⟩ := hσ.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
    obtain ⟨h₁, h₂, h₃⟩ := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart
      (hKH q) (hH q) ((hHs q).of_le (by simp)) (hJe q) (by norm_num) hus hfl
    obtain ⟨hx, hd⟩ :=
      hσ.mem_periodicSolutions_and_tendsto_tangentBundle_mfderiv_atTop_of_floer_of_forall_tendsto
        (contMDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
        (fun α ↦ (hJq q α).of_le (by norm_num)) (hJqt q) h₁ h₂ (b := max T₀ 2 + 1)
        (fun z hz ↦ h₃ z (by linarith)) (hlim q)
    have h := hσ.hasLoopLimit_endSign_mul (hHs q) hx (h₁.of_le (by simp))
      fun t ↦ hd t (0, q.endSign)
    simpa only [endChart_eq_positiveEndChart, comp_apply, endSign_mul_endSign_mul] using h
  obtain ⟨hin, hout⟩ := tendsto_endChart_of_tendsto_positiveEndChart (y := fun q ↦ (x q).val) hlim
  have hcap (q : Puncture) := exists_isSmoothBasedCap_orbitLoop
    (hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) (x q)
  exact ⟨hu, hfl, hσ.integrableOn_floerEnergyDensity_of_hasLoopLimit
    (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH (fun q ↦ (hHs q).of_le (by simp)) hus
    (fun z hz ↦ σ.floerEnergyDensity_nonneg hσ (hJt z hz _) (hfl z hz))
    (γ₀ := orbitLoop (x .zero)) (γ₁ := orbitLoop (x .one)) (γ := orbitLoop (x .inf))
    (fun t ↦ by simpa using hin .zero (by decide) t) (fun t ↦ by simpa using hin .one (by decide) t)
    (fun t ↦ by simpa using hout t) (by simpa [comp_def] using hL .zero)
    (by simpa [comp_def] using hL .one) (by simpa using hL .inf) (ha _) (ha _) (ha _)
    (hcap _) (hcap _) (hcap _), hlim⟩

/-- **The energy identity of a Floer pair of pants at capped orbits.** Let `σ` be a closed
nondegenerate two-form on a closed manifold `M`, whose integral over spheres is `a` of their
Hurewicz classes. Let `K` and `J` be smooth Floer data on the pair of pants, equal beyond the height
`T₀` on every end `q` to `H_q(t) dt` for smooth one-periodic Hamiltonians `H_q` and, in the positive
end chart, to `J_q(t)`, with `J` tamed by `σ`. Let `u` be a Floer pair of pants whose asymptotic
loops are contractible one-periodic orbits `x_q` of the `H_q`. Then for all cap classes `κ_q` of the
orbits the energy of `u` is `A(x_0, κ_0) + A(x_1, κ_1) - A(x_∞, κ_∞)`, plus the area of the class of
`u` relative to the `κ_q`, minus the integrated curvature of `K`. -/
theorem IsFloerPairOfPants.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    let A (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℝ :=
      CappedOrbit.action (hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ₁ hdσ ha
        (H q) p
    ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      A .zero ⟨x .zero, κ .zero⟩ + A .one ⟨x .one, κ .one⟩ - A .inf ⟨x .inf, κ .inf⟩ +
        PeriodGroup.area _ _ (hu.productClass κ) -
        ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hL (q : Puncture) := hu.hasLoopLimit hσ hK hKH hH hHs hJ hJt hJe q
  simp only [endSign_mul_endSign_mul] at hL
  intro A
  simp only [A, CappedOrbit.action_def, hu.productClass_def]
  exact hσ.integral_floerEnergyDensity_eq_action_add_action_sub_action_of_hasLoopLimit
    (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH (fun q ↦ (hHs q).of_le (by simp))
    (hu.contMDiffOn hσ hK hJ) hu.integrableOn (hu.tendsto_input (by decide))
    (hu.tendsto_input (by decide)) hu.tendsto_output (by simpa [comp_def] using hL .zero)
    (by simpa [comp_def] using hL .one) (by simpa using hL .inf) (ha _) (ha _) (ha _) _ _ _ _ _ _

/-- **The class of a Floer pair of pants bounds the action of its output.** Let `u` be a Floer pair
of pants with contractible orbits `x_q`, whose curvature integral is at least `-C`. For all cap
classes `κ_q` of the orbits,
`A(x_∞, κ_∞) ≤ A(x_0, κ_0) + A(x_1, κ_1) + σ(A_u) + C`, where `A_u` is the class of `u` relative to
the `κ_q`. Read the other way, the area of the class of `u` is bounded below by the actions of the
orbits and `C`. -/
theorem IsFloerPairOfPants.hamiltonianAction_le_add_add_area_productClass_add
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) {C : ℝ}
    (hC : -C ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    CappedOrbit.hamiltonianAction hσ ha (hHs .inf) ⟨x .inf, κ .inf⟩ ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs .zero) ⟨x .zero, κ .zero⟩ +
        CappedOrbit.hamiltonianAction hσ ha (hHs .one) ⟨x .one, κ .one⟩ +
        PeriodGroup.area _ _ (hu.productClass κ) + C := by
  have h := hu.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action hσ.isNondegenerate ha
    hK hKH hH hHs hJ hJt hJe κ
  have h₀ := hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate hJt
  dsimp only at h
  rw [h] at h₀
  linarith

end Capped

end TauCeti.SmoothTwoForm
