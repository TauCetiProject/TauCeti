/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity.Manifold

/-!
# The energy of a pair of pants relative to cap classes of its asymptotic orbits

Let `M` be a closed manifold with a closed nondegenerate two-form `σ`, let `K` be a perturbation
datum on `S = ℂ ∖ {0, 1}` equal to `H_q(t) dt` far out on each end `q`, and let `u` be a smooth map
of `S` into `M`, such as a Floer pair of pants for `K`, whose loops along the input ends `0`, `1`
and the output end `∞` converge in `C¹` to loops `γ₀`, `γ₁` and `γ`, as those of a Floer pair of
pants do at nondegenerate orbits. The generators of the capped
Floer complexes are such orbits with cap classes, and the coefficient of `u` in the pair-of-pants
product is indexed by the class of `u` relative to cap classes `κ₀`, `κ₁`, `κ` of its three
orbits. This file proves the energy identity of `u` in these terms:

`E(u) = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A) - ∫_S R_K(u)`,

where `A_H(γ, κ)` is the capped action `TauCeti.Floer.SphericalCapClass.action`, minus the area of
the cap class plus `∫₀¹ H(t, γ(t)) dt`, and `A = κ₀ ⊔_u κ₁ -ᵥ κ` is the class of `u`: the class of
the period group by which the cap class glued from `κ₀` and `κ₁` along the seamed pair of pants of
`u` (`TauCeti.Floer.pairOfPantsHom`) differs from `κ`, with its area `ω(A)`
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_of_eq_smul_endAngularForm`).
Since the energy of a Floer solution is nonnegative, this is the identity from which the lower
bound on the classes counted with a nonzero coefficient, and the energy cutoff below a given
area, follow, in the form taken as hypothesis by
`TauCeti.Floer.countSeries_mem_periodFiltration_of_energy` and
`TauCeti.Floer.finite_setOf_area_lt_of_energy`.

The identity combines two facts.

* **The area through the caps.** If `u^* σ` is integrable over `S`, the glued cap class has the
  area of `κ₀` and of `κ₁` plus the area of `u`,
  `area (κ₀ ⊔_u κ₁) = area κ₀ + area κ₁ + ∫_S u^* σ`
  (`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral`), the limit
  of `TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom`
  over the truncations of `S`.
* **The energy identity of the pair of pants**,
  `E(u) = ∫_S u^* σ + ∑ q, ±∫₀¹ H_q(t, γ_q(t)) dt - ∫_S R_K(u)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_of_eq_smul_endAngularForm`),
  whose Hamiltonian terms converge to those at the asymptotic orbits by dominated convergence, `M`
  being compact.

## Main results

* `TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral`: the area of
  the cap class glued along a pair of pants is the areas of the input cap classes plus the area of
  the pair of pants.
* `integral_floerEnergyDensity_eq_action_of_eq_smul_endAngularForm`, in
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the energy of a pair of pants is the capped actions of
  its inputs minus that of its output plus the area of its class, minus its integrated
  curvature.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energies of pairs of pants relative to caps of their asymptotic orbits.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1, on the energy identity of perturbed
  pseudoholomorphic curves.
-/

public section

noncomputable section

namespace TauCeti

open Set Filter Function MeasureTheory CategoryTheory AlgebraicTopology HomotopyGroup
  ThricePuncturedSphere
open scoped Topology _root_.Manifold

namespace Floer.SphericalCapClass

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H V V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
  {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
  {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
  {y y₀ y₁ : M} {γ : Path y y} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}

/-- **The area of the cap class glued along a pair of pants.** Under the hypotheses of
`TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom`, if
the pullback `u^* σ` is integrable over the pair of pants `S`, then gluing cap classes `κ₀` of
`γ₀` and `κ₁` of `γ₁` along the seamed pair of pants of `u` gives a cap class of `γ` whose area is
`area κ₀ + area κ₁ + ∫_S u^* σ`. -/
theorem area_pantsGlue_pairOfPantsHom_eq_add_setIntegral
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hA : IntegrableOn (fun z ↦ σ (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    (hω₀ : ∀ a, ω (hurewiczIntHom M y₀ 1 a) = sphereIntegralHom y₀ hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y₁ 1 a) = sphereIntegralHom y₁ hσ hdσ a)
    (hωy : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) :
    area hσ hdσ hωy h (pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
        (transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
        (transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)) =
      area hσ hdσ hω₀ hc₀ κ₀ + area hσ hdσ hω₁ hc₁ κ₁ +
        ∫ z in thricePuncturedSphereReal,
          σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have e := tendsto_nhds_unique (tendsto_setIntegral_truncation hA)
    (tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom hu hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀
      hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv hω₀ hω₁ hωy hc₀ hc₁ h₀₁ h₀ h₁ h
      κ₀ κ₁)
  rw [e]
  abel

end Floer.SphericalCapClass

namespace SmoothTwoForm.IsNondegenerate

open Floer

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E G V V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {σ : SmoothTwoForm I M} {hdσ : mextDeriv σ.val = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {u : ℝ × ℝ → M} {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
  {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
  {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
  {y y₀ y₁ : M} {γ : Path y y} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}

/-- **The energy identity of a pair of pants relative to cap classes of its asymptotic orbits.**
Let `σ` be a closed nondegenerate two-form on a compact manifold `M`, and let `K` be a perturbation
datum on `S` which is `C¹` on `S × M` and equal to `H_q(t) dt` beyond the height `T₀` on each end
`q`, for continuous period-one Hamiltonians `H_q`. Let `u` be a smooth map of the pair of pants
whose Floer energy density, symplectic area density and curvature term are integrable over `S`,
and whose loops along the input ends `0`, `1` and the output end `∞` converge in `C¹`, through
charts, to loops `γ₀`, `γ₁` and `γ`. For cap classes `κ₀`, `κ₁` and `κ` of these loops, let
`κ₀ ⊔_u κ₁` be the cap class of `γ` glued from `κ₀` and `κ₁` along the seamed pair of pants of
`u`. Then the energy of `u` is

`A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(κ₀ ⊔_u κ₁ -ᵥ κ) - ∫_S R_K(u)`,

with the capped actions `TauCeti.Floer.SphericalCapClass.action` and the area `ω(A)` of the class
`A = κ₀ ⊔_u κ₁ -ᵥ κ` of `u` relative to the three cap classes. -/
theorem integral_floerEnergyDensity_eq_action_of_eq_smul_endAngularForm
    (hσ : σ.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hE : IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ σ.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal)
    (hω₀ : ∀ a, ω (hurewiczIntHom M y₀ 1 a) =
      sphereIntegralHom y₀ (σ.isSmoothForm.of_le (by simp)) hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y₁ 1 a) =
      sphereIntegralHom y₁ (σ.isSmoothForm.of_le (by simp)) hdσ a)
    (hωy : ∀ a, ω (hurewiczIntHom M y 1 a) =
      sphereIntegralHom y (σ.isSmoothForm.of_le (by simp)) hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) (κ : SphericalCapClass ω c γ) :
    ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action _ hdσ hω₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action _ hdσ hω₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action _ hdσ hωy (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
            (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
            (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁) -ᵥ
            κ) -
        ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- The complement of `S` is null, so integrals over `S` are integrals over the plane.
  have hS : volume.restrict thricePuncturedSphereReal = volume :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal
  have hA' : IntegrableOn (fun z ↦ σ.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  -- The glued cap class has the area of the input cap classes plus the area of `u`.
  have harea := SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral hu hγ₀ hγ₁ hγ
    hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv hA' hω₀ hω₁ hωy hc₀
    hc₁ h₀₁ h₀ h₁ h κ₀ κ₁
  -- The Hamiltonian terms along the ends converge to those at the asymptotic loops.
  set hγH : Puncture → ℝ := fun q ↦ match q with
    | .zero => ∫ t in (0 : ℝ)..1, H .zero t (γ₀.extend t)
    | .one => ∫ t in (0 : ℝ)..1, H .one t (γ₁.extend t)
    | .inf => ∫ t in (0 : ℝ)..1, H .inf t (γ.extend t) with hγH_def
  have hh (q : Puncture) : Tendsto
      (fun s ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * s, t)))) atTop
      (𝓝 (hγH q)) := by
    cases q
    · refine tendsto_intervalIntegral_endChart_of_isCompact (hHc _) isCompact_univ
        hu.continuousOn (fun _ _ ↦ mem_univ _) fun t ht ↦ ?_
      simpa only [Puncture.endSign_zero, one_mul, comp_def, id, γ₀.extend_extends' ⟨t, ht⟩] using
        (hγ₀ ⟨t, ht⟩).comp (tendsto_id.prodMk tendsto_const_nhds)
    · refine tendsto_intervalIntegral_endChart_of_isCompact (hHc _) isCompact_univ
        hu.continuousOn (fun _ _ ↦ mem_univ _) fun t ht ↦ ?_
      simpa only [Puncture.endSign_one, one_mul, comp_def, id, γ₁.extend_extends' ⟨t, ht⟩] using
        (hγ₁ ⟨t, ht⟩).comp (tendsto_id.prodMk tendsto_const_nhds)
    · refine tendsto_intervalIntegral_endChart_of_isCompact (hHc _) isCompact_univ
        hu.continuousOn (fun _ _ ↦ mem_univ _) fun t ht ↦ ?_
      simpa only [Puncture.endSign_inf, neg_one_mul, comp_def, γ.extend_extends' ⟨t, ht⟩] using
        (hγ ⟨t, ht⟩).comp (tendsto_neg_atTop_atBot.prodMk tendsto_const_nhds)
  -- The energy is the area of `u` plus the Hamiltonian terms minus the curvature.
  rw [IntegrableOn, hS] at hE hA hR
  rw [hS] at harea
  rw [hS, hσ.integral_floerEnergyDensity_of_eq_smul_endAngularForm hK hKH hH (hu.of_le (by simp))
    hE hA hR hh, ← SphericalCapClass.area_sub_area hωy h]
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag,
    SphericalCapClass.action_eq_neg_area_add, Puncture.sum_univ, Puncture.endSign_zero,
    Puncture.endSign_one, Puncture.endSign_inf, hγH_def]
  linarith

end SmoothTwoForm.IsNondegenerate

end TauCeti
