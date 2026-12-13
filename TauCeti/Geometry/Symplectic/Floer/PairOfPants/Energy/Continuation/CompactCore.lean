/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass

/-!
# The energy of core-perturbed pairs of pants with continuation necks at cap classes

Pair-of-pants products for two choices of end Hamiltonians are compared by the family of pairs of
pants with continuation necks, `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L` on
`S = ℂ ∖ {0, 1}`, which interpolates on each end `q` from the inner Hamiltonian `G_q` to the outer
Hamiltonian `H_q` across a neck at the signed longitudinal coordinate `L_q`. Its moduli spaces are
made regular by Hamiltonian one-forms `δ = δ_s ds + δ_t dt` supported in a compact set `Y` of the
core of `S`, on which `K_L` vanishes, so the solutions counted solve
`(du - X_{K_L + δ})^{0,1} = 0`. Their counts are indexed by the class
`A(u) = (κ₀ ⊔_u κ₁) -ᵥ κ` of `u` relative to cap classes `κ₀`, `κ₁`, `κ` of its asymptotic loops
`γ₀`, `γ₁`, `γ`, and are supported when the areas of these classes are bounded below; compactness
below an area level rests on an energy cutoff. This file proves both for the perturbed family, in
a compact manifold `M` with a closed nondegenerate two-form `ω`, with the hypotheses on the ends of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Continuation.CapClass`.

Let `|G_q|, |H_q| ≤ B_q`, `|H_q - G_q| ≤ D_q`, and suppose that the integral of the curvature
`|R_δ(u)|` along `u` is at most `C ≥ 0`. Then for a Floer solution `u` of `K_L + δ` with almost
complex structures tamed by `ω`, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* **the energy cutoff**: the energy of `u` over every region `Ω ⊆ S` is at most
  `A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A(u)) + ∑ q, (B_q + D_q) + C`
  (`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_add_le_action_add`), where
  `A_H` is the capped action `TauCeti.Floer.SphericalCapClass.action`;
* **the action bound**:
  `-(∑ q, (B_q + D_q) + C) ≤ A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A(u))`
  (`neg_sum_add_le_action_add_action_sub_action_of_pairOfPantsContinuationPerturbation_add`).
  Fixing cap classes of the asymptotic orbits, this bounds below the areas of the classes of all
  solutions between them.

The constant does not depend on the neck positions. For a jointly `C¹` family of perturbations
`δ_p` with a common compact support and `p` in a compact parameter set, one `C` bounds the
integrated curvature of every `δ_p` along every map into the compact manifold `M`
(`exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`, in the same namespace), so both
bounds hold with one constant for the whole family of perturbations and all neck positions.

The perturbed datum is `H_q(t) dt` beyond the height `2 + ∑ q, |L_q|` on each end
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_add_eq_smul_endAngularForm`) and smooth on
`S × M` (`TauCeti.Floer.contMDiffAt_pairOfPantsContinuationPerturbation_add`), so the cap-class
bounds of a general Floer pair of pants
(`setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add`) apply to it, with the
curvature allowance of
`abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le`, in the namespace
`TauCeti.SmoothTwoForm`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energies of pairs of pants relative to caps of their asymptotic orbits.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
-/

public section

open Set Filter MeasureTheory Function AlgebraicTopology HomotopyGroup
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E F V V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold I ⊤ M] [CompactSpace M]
  [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {B D L : Puncture → ℝ}
  {δs δt : ℝ × ℝ → M → ℝ} {Y U : Set (ℝ × ℝ)} {C : ℝ}
  {u : ℝ × ℝ → M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}

/-- **The energy cutoff of a core-perturbed pair of pants with continuation necks at cap
classes.** Let `K_L` be the pair-of-pants perturbation with continuation necks at the positions
`L_q` from period-one `C¹` inner Hamiltonians `G_q` to outer Hamiltonians `H_q` on a compact
manifold with a closed nondegenerate two-form `ω`, with `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ D_q`. Let `δ = δ_s ds + δ_t dt` be a `C¹` perturbation vanishing off a compact set
`Y`, which lies in an open set `U` on which the signed longitudinal coordinate of every end is at
most `1`. Let `u` be a smooth map of `S` with integrable symplectic area density, whose loops along
the ends `0`, `1` and `∞` converge, in `C¹` through charts, to loops `γ₀`, `γ₁` and `γ`, and which
solves `(du - X_{K_L + δ})^{0,1} = 0` for almost complex structures tamed by `ω`. If the integral
of `|R_δ(u)|` is at most `C ≥ 0`, then for cap classes `κ₀`, `κ₁`, `κ` of these loops the energy
of `u` over every region `Ω ⊆ S` is at most

`A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) + ∑ q, (B_q + D_q) + C`,

whatever the neck positions. -/
theorem setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_add_le_action_add
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hY : IsCompact Y)
    (hU : IsOpen U) (hYU : Y ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ Y, δs z = 0) (ht : ∀ z ∉ Y, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hC₀ : 0 ≤ C) (hC : ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ ≤ ENNReal.ofReal C)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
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
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1 +
              δs z x)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
              Complex.I + δt z x)
          u z).toLinearMap)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt z x)
        u z ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) + (∑ q, (B q + D q) + C) := by
  -- The perturbed datum `K_L + δ` as a one-form on `ℂ`, and its components.
  set K : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦ pairOfPantsContinuationPerturbation G H L w x +
    (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
      δt (Complex.equivRealProdCLM w) x • Complex.imCLM) with hKdef
  have hKs : (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1) = fun z x ↦
      pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1 + δs z x := by
    funext z x
    simp [hKdef]
  have hKt : (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) = fun z x ↦
      pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x := by
    funext z x
    simp [hKdef]
  -- Its curvature along `u` is integrable, with integral at least `-(∑ q, (B_q + D_q) + C)`.
  have hR := hω.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add hG hH
    hGs hHs L hδs hδt hY hU hYU hcore hs ht hu.continuousOn
  have hRC := (abs_le.1
    (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le hG hH hGs
      hHs hGB hHB hD L hY.isClosed hU hYU hcore hs ht u hC₀ hC thricePuncturedSphereReal)).1
  rw [← hKs, ← hKt] at hfloer hR hRC ⊢
  -- `K` and `H` are given explicitly, so that the hypotheses stated with `K` match.
  exact hω.setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add (K := K) (H := H)
    (fun w x ↦ contMDiffAt_pairOfPantsContinuationPerturbation_add hG hH hGs hHs L hδs hδt w x)
    (fun q w x hw ↦ pairOfPantsContinuationPerturbation_add_eq_smul_endAngularForm
      (fun z hz ↦ hcore z (hYU hz) q) hs ht hw x)
    hH (fun q ↦ (hHs q).continuous) hu hA hR hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁
    hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ hRC hJ hfloer hΩ

/-- **The action bound of a core-perturbed pair of pants with continuation necks at cap
classes.** Under the hypotheses of
`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_add_le_action_add`, the capped
actions of the inputs, for the outer Hamiltonians, minus that of the output, plus the area of the
class of `u` relative to the three cap classes, is at least `-(∑ q, (B_q + D_q) + C)`, whatever the
neck positions:

`-(∑ q, (B_q + D_q) + C) ≤ A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ)`.

For fixed cap classes of the asymptotic orbits this bounds below the area of the class of every
solution between them: the lower support bound of the counts of the perturbed family. -/
theorem neg_sum_add_le_action_add_action_sub_action_of_pairOfPantsContinuationPerturbation_add
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hY : IsCompact Y)
    (hU : IsOpen U) (hYU : Y ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ Y, δs z = 0) (ht : ∀ z ∉ Y, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hC₀ : 0 ≤ C) (hC : ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ ≤ ENNReal.ofReal C)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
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
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1 +
              δs z x)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
              Complex.I + δt z x)
          u z).toLinearMap) :
    -(∑ q, (B q + D q) + C) ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) := by
  -- The perturbed datum `K_L + δ` as a one-form on `ℂ`, as in the energy cutoff.
  set K : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦ pairOfPantsContinuationPerturbation G H L w x +
    (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
      δt (Complex.equivRealProdCLM w) x • Complex.imCLM) with hKdef
  have hKs : (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1) = fun z x ↦
      pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1 + δs z x := by
    funext z x
    simp [hKdef]
  have hKt : (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) = fun z x ↦
      pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x := by
    funext z x
    simp [hKdef]
  have hR := hω.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add hG hH
    hGs hHs L hδs hδt hY hU hYU hcore hs ht hu.continuousOn
  have hRC := (abs_le.1
    (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le hG hH hGs
      hHs hGB hHB hD L hY.isClosed hU hYU hcore hs ht u hC₀ hC thricePuncturedSphereReal)).1
  rw [← hKs, ← hKt] at hfloer hR hRC
  exact hω.neg_le_action_add_action_sub_action_of_isComplexLinearMap (K := K) (H := H)
    (fun w x ↦ contMDiffAt_pairOfPantsContinuationPerturbation_add hG hH hGs hHs L hδs hδt w x)
    (fun q w x hw ↦ pairOfPantsContinuationPerturbation_add_eq_smul_endAngularForm
      (fun z hz ↦ hcore z (hYU hz) q) hs ht hw x)
    hH (fun q ↦ (hHs q).continuous) hu hA hR hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁
    hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ hRC hJ hfloer

end TauCeti.SmoothTwoForm.IsNondegenerate
