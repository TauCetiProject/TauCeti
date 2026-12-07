/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity.Manifold

/-!
# The energy of a pair of pants at cap classes of its asymptotic loops

Let `u` be a smooth map of the pair of pants `S = ℂ ∖ {0, 1}` into a closed manifold `M` with a
closed nondegenerate two-form `σ`, such as a closed symplectic manifold, whose loops along the
input ends `0`, `1` and the output end `∞` converge to loops `γ₀`, `γ₁` and `γ`, in `C¹` through a
chart on each end, as a Floer solution does at nondegenerate orbits. Let `K` be a perturbation
datum on `S` equal to `H_q(t) dt` far out on each end `q`, such as the pair-of-pants perturbation
`TauCeti.Floer.pairOfPantsPerturbation`. The cap classes of the asymptotic loops
(`TauCeti.Floer.SphericalCapClass`, discs bounding a loop modulo spheres of zero area and zero first
Chern number) have capped actions `A_H(γ, κ) = -area κ + ∫₀¹ H(t, γ(t)) dt`
(`TauCeti.Floer.SphericalCapClass.action`). This file proves the energy identity of `u` at cap
classes `κ₀`, `κ₁`, `κ` of `γ₀`, `γ₁`, `γ`
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_area_vsub_pantsGlue`, in
the namespace `TauCeti`):

`E(u) = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) - ω(κ -ᵥ κ₀ ⊔_u κ₁) - ∫_S R_K(u)`,

where `κ₀ ⊔_u κ₁` is the cap class of `γ` glued from `κ₀` and `κ₁` along the seamed pair of pants
of `u` (`TauCeti.Floer.SphericalCapClass.pantsGlue` of `TauCeti.Floer.pairOfPantsHom`), and
`ω(κ -ᵥ κ₀ ⊔_u κ₁)` is the area of the class of the period group by which `κ` differs from it.
The term `ω(…)` and the actions do not depend on any disc chosen to bound the loops: the identity
holds for all cap classes at once. The left side `E(u)` involves no cap class; recapping one of
them changes its capped action and the term `ω(κ -ᵥ κ₀ ⊔_u κ₁)` by amounts that cancel, so the
right side does not depend on the choice.

This is the energy identity `E(u) = A_{H₁}(x₁, D₁) + A_{H₂}(x₂, D₂) - A_{H₀}(x₀, D₀) + ω(A) -
∫ R_K(u)` of a capped pair of pants. The cap classes here are oriented from the loop to the centre
of the disc. The capped orbits generating the Floer complex carry the opposite orientation
(`TauCeti.Floer.OrbitCapClass`), with the same capped actions
(`TauCeti.Floer.CappedOrbit.action_def`), and for them the class `A = D₀ + u - D₁ - D₂` of the pair
of pants is minus `κ -ᵥ κ₀ ⊔_u κ₁` (`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue`), which
turns `- ω(κ -ᵥ κ₀ ⊔_u κ₁)` into `+ ω(A)`.

The identity combines three facts.

* The energy identity on `S`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_of_eq_smul_endAngularForm`):
  `E(u) = ∫_S u^*σ + ∫₀¹ H₀(t, γ₀(t)) dt + ∫₀¹ H₁(t, γ₁(t)) dt - ∫₀¹ H_∞(t, γ(t)) dt - ∫_S R_K(u)`.
* The area of the glued cap class
  (`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral`):
  `area (κ₀ ⊔_u κ₁) = area κ₀ + area κ₁ + ∫_S u^*σ`.
* The actions of two cap classes of `γ` differ by minus the area of the class by which they differ
  (`TauCeti.Floer.SphericalCapClass.area_sub_area`).

## Main results

* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_area_vsub_pantsGlue`
  (in the namespace `TauCeti`): the energy identity of a pair of pants at cap classes of its
  asymptotic loops.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product and the energy of its solutions.
-/

public section

noncomputable section

namespace TauCeti.SmoothTwoForm

open Set Filter Function MeasureTheory CategoryTheory AlgebraicTopology HomotopyGroup Floer
  ThricePuncturedSphere
open scoped Topology _root_.Manifold

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E G V₀ V₁ V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SmoothTwoForm I M} {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ} {u : ℝ × ℝ → M}

/-- **The energy identity of a pair of pants at cap classes of its asymptotic loops.** Let `σ` be
a closed nondegenerate two-form on a closed manifold `M`, and `ω` a homomorphism on `H₂(M; ℤ)`
which is the integral of `σ` on spherical classes. Let `K` be a perturbation datum on the pair of
pants `S` which is `C¹` on `S × M` and equal to `H_q(t) dt` beyond the height `T₀` on each end `q`,
for period-one Hamiltonians `H_q`. Let `u` be a smooth map of `S` whose Floer energy density, area
density and curvature term are integrable, and whose loops along the ends `0`, `1`, `∞` converge to
loops `γ₀`, `γ₁`, `γ`, in `C¹` through a chart on each end, with the Hamiltonian terms
`∫₀¹ H_q(t, u(φ_q(±s, t))) dt` converging to those at the limit loops, by dominated convergence
for bounded continuous `H_q` (compare `TauCeti.Floer.tendsto_intervalIntegral_endChart`). Then for
all cap classes `κ₀`, `κ₁`, `κ` of `γ₀`, `γ₁`, `γ`, the energy of `u` is

`A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) - ω(κ -ᵥ κ₀ ⊔_u κ₁) - ∫_S R_K(u)`,

where `A_H` is the capped action `TauCeti.Floer.SphericalCapClass.action` and `κ₀ ⊔_u κ₁` is the
cap class of `γ` glued from `κ₀` and `κ₁` along the seamed pair of pants of `u`. The remaining
hypotheses are those of the area of the glued cap class,
`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_area_vsub_pantsGlue
    (hσ : σ.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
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
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hH₀ : Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H .zero t (u (endChart .zero (s, t)))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, H .zero t (γ₀.extend t))))
    (hH₁ : Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H .one t (u (endChart .one (s, t)))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, H .one t (γ₁.extend t))))
    (hHinf : Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H .inf t (u (endChart .inf (-s, t)))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, H .inf t (γ.extend t))))
    (hE : Integrable (σ.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (hR : Integrable fun z ↦ σ.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    (hω₀ : ∀ a, ω (hurewiczIntHom M y₀ 1 a) = sphereIntegralHom y₀ hσ₁ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y₁ 1 a) = sphereIntegralHom y₁ hσ₁ hdσ a)
    (hωx : ∀ a, ω (hurewiczIntHom M (u (1 / 2, 0)) 1 a) =
      sphereIntegralHom (u (1 / 2, 0)) hσ₁ hdσ a)
    (hωy : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ₁ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (hc : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) (κ : SphericalCapClass ω c γ) :
    ∫ z, σ.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ₁ hdσ hω₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ₁ hdσ hω₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ₁ hdσ hωy (H .inf) hc κ -
        PeriodGroup.area _ _ (κ -ᵥ SphericalCapClass.pantsGlue
          (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)) -
        ∫ z, σ.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- The energy is the area plus the Hamiltonian terms at the asymptotic loops minus the
  -- curvature.
  have hh : ∀ q, Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * s, t))))
      atTop (𝓝 (match q with
        | .zero => ∫ t in (0 : ℝ)..1, H .zero t (γ₀.extend t)
        | .one => ∫ t in (0 : ℝ)..1, H .one t (γ₁.extend t)
        | .inf => ∫ t in (0 : ℝ)..1, H .inf t (γ.extend t))) := by
    rintro (_ | _ | _)
    · simpa using hH₀
    · simpa using hH₁
    · simpa using hHinf
  have hA' : IntegrableOn (fun z ↦ σ.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using
      hA.integrableOn
  -- The area is that of the glued cap class minus those of the input cap classes, and the actions
  -- of cap classes differ by the areas of the classes by which they differ.
  rw [hσ.integral_floerEnergyDensity_of_eq_smul_endAngularForm hK hKH hH (hu.of_le (by simp)) hE hA
      hR hh, ← Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag,
    Puncture.sum_univ, Puncture.endSign_zero, Puncture.endSign_one, Puncture.endSign_inf]
  rw [SphericalCapClass.action_eq_neg_area_add, SphericalCapClass.action_eq_neg_area_add,
    SphericalCapClass.action_eq_neg_area_add, ← SphericalCapClass.area_sub_area hωy hc,
    SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral hu hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀
      hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv hA' hω₀ hω₁ hωx hωy hc₀ hc₁ h₀₁
      h₀ h₁ hc κ₀ κ₁]
  ring

end TauCeti.SmoothTwoForm
