/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback

/-!
# The energy of the input-exchange family capped at `0` at cap classes of its asymptotic orbits

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts compare
with continuation maps. The comparison runs along the input-exchange family capped at `0`,
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for `0 ≤ c ≤ 1`: the capping datum at `0`
along a neck of length `L`, with the output end recentred at `c`. The rigid members of the family
are counted by their classes relative to cap classes of their asymptotic orbits, and the
coefficients of the left unit homotopy are supported when the classes contributing between given
capped orbits have area bounded below. This file proves the energy identity of a member of the
family at cap classes, and the action bound and the energy cutoff it gives, uniformly in `c` and in
the neck length `L`. They are the cap-class forms of the identity and bounds of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping.CappedOrbit`, which cap the
output by the disc glued from discs of the input loops at height `0`, and the capped counterparts
of those of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CapClass` for the
uncapped input-exchange family.

Let `u` be a member of the family, a smooth map of `S` into a closed manifold `M` with a closed
nondegenerate two-form `ω`, whose loops along the input ends `0`, `1` and the recentred output end
converge, in `C¹` through charts, to loops `γ₀`, `γ₁` and `γ`. For a map of the capped surface
`ℂ ∖ {1}` which is `C¹` across the capped puncture, `γ₀` is the constant loop at the value of `u` at
`0`. The member `c` of the family is the pullback of its start, the capping datum `K_0` at `0`,
along the diffeomorphism `Φ_c` of the plane
(`TauCeti.Floer.perturbationPullback_exchangeMap_cappedExchangePerturbation`), which is the
identity on the input ends beyond the height `0` (`TauCeti.Floer.exchangeMap_endChart`) and the
translation by `c` on the output end beyond the height `1`
(`TauCeti.Floer.exchangeMap_endChart_inf`). So `u ∘ Φ_c` is a map of `S` with the same asymptotic
loops along the unrecentred ends, and the class of `u` relative to cap classes `κ₀`, `κ₁`, `κ` of
the three loops is the class of `u ∘ Φ_c`: the difference between `κ` and the cap class
`κ₀ ⊔_u κ₁` glued from `κ₀` and `κ₁` along the seamed pair of pants of `u ∘ Φ_c`
(`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom`). The datum `K_0` is `H_1(t) dt` and
`H_∞(t) dt` far out on the ends at `1` and `∞`, and it vanishes beyond the height `L` of the end at
`0` (`TauCeti.Floer.cappedExchangePerturbation_zero_eq_smul_endAngularForm`). So the capped end
carries the zero Hamiltonian, and its capped action `A_0(γ₀, κ₀)` is minus the area of `κ₀`
(`TauCeti.Floer.SphericalCapClass.action_eq_neg_area_add`).

* **The energy identity.** If the energy density of `u` for `K_c` and its symplectic area density
  are integrable over `S`, then
  `E(u) = A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A) - ∫_S R_{K_c}(u)`
  for the class `A = (κ₀ ⊔_u κ₁) -ᵥ κ` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `integral_floerEnergyDensity_cappedExchangePerturbation_eq_action_add_action_sub_action`). It is
  the cap-class identity of the pair of pants
  (`integral_floerEnergyDensity_eq_action_add_action_sub_action`) for `u ∘ Φ_c` and `K_0`, whose
  energy and integrated curvature are those of `u` for `K_c` by the change of variables along
  `Φ_c`.
* **The action bound and the energy cutoff.** Let `u` solve the Floer equation for `K_c` with
  almost complex structures tamed by `ω`, with `|H_q| ≤ B_q`. Its energy is then integrable and
  nonnegative, and its integrated curvature is at most `B_0 + (B_0 + B_1 + B_∞)` in absolute value
  (`TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le`),
  so:
  - `-(B_0 + (B_0 + B_1 + B_∞)) ≤ A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A)`, by
    `neg_add_sum_le_action_add_action_sub_action_of_isComplexLinearMap_cappedExchangePerturbation`,
    the lower bound on the area of the classes counted by the left unit homotopy between given
    capped orbits behind the support of its coefficients;
  - `E(u) ≤ A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A) + B_0 + (B_0 + B_1 + B_∞)`
    (`integral_floerEnergyDensity_cappedExchangePerturbation_le_action_add_action_sub_action_add`),
    the energy cutoff behind the compactness of the moduli spaces of the family contributing to a
    class of bounded area.

  Both constants are those of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping`
  and depend neither on `c` nor on `L`.

The Floer equation for `K_c` is not the Floer equation of `K_0` along `u ∘ Φ_c`, since `Φ_c` is
not holomorphic, so the bounds do not come from the solutions of `K_0`: they come from the
nonnegativity of the energy density of `u` itself.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product and on the classes and energies of pairs of pants relative to
  caps of their asymptotic orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants and its energy estimates.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G V V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M]
  [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {u : ℝ × ℝ → M} {L c : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M] [T2Space M] in
/-- The capping datum `K_0` at `0`, the start of the family, is `C¹` on `S × M`. -/
private theorem contMDiffAt_cappedExchangePerturbation_zero (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hL : 4 < L)
    (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ cappedExchangePerturbation H L 0 p.1 p.2) ((w : ℂ), x) := by
  have hw : Complex.equivRealProdCLM (w : ℂ) ∈ thricePuncturedSphereReal := by
    rw [mem_thricePuncturedSphereReal_iff, ContinuousLinearEquiv.symm_apply_apply]
    exact w.property
  have h := contMDiffAt_cappedExchangePerturbation_apply hH hHs hL 0 _ hw x
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The symplectic area density of `u ∘ Φ_c` is integrable over `S` when that of `u` is, by the
change of variables along `Φ_c`, which maps `S` onto itself. -/
private theorem integrableOn_area_comp_exchangeMap (hc : |c| ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.val ((u ∘ exchangeMap c) z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (0, 1)]) thricePuncturedSphereReal := by
  have hA' : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      (exchangeMap c '' thricePuncturedSphereReal) := by
    simpa only [eval₂_mfderiv_stdComplexLine ω, image_exchangeMap_thricePuncturedSphereReal hc]
      using hA
  have hAv := integrableOn_of_integrableOn_image_exchangeMap hc
    isOpen_thricePuncturedSphereReal.measurableSet hA'
    fun w hw ↦ ω.eval₂_mfderiv_comp_stdComplexLine
      ((contDiff_exchangeMap c).differentiable two_ne_zero w)
      (mdifferentiableAt_exchangeMap hc hu hw)
  simpa only [eval₂_mfderiv_stdComplexLine ω] using hAv

omit [I.Boundaryless] [T2Space M] in
/-- **Finite energy along the input-exchange family capped at `0` from converging end loops at cap
classes.** A Floer solution `u` of the member `c` of the input-exchange family capped at `0`, for
almost complex structures tamed by `ω`, with integrable symplectic area density and whose loops
converge along the input end at `1` and the recentred output end, jointly in the height and the
angle, has integrable energy density: the Hamiltonian terms along the circles of these ends
converge, by those of `u ∘ Φ_c` along the unrecentred ends. -/
private theorem integrableOn_floerEnergyDensity_cappedExchangePerturbation_of_tendsto
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hL : 4 < L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) thricePuncturedSphereReal := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  -- The Hamiltonian terms along the circles of the ends of `u ∘ Φ_c` converge, and they are
  -- eventually those of `u` along the circles of the input end at `1` and of the recentred output
  -- end.
  have hh := tendsto_intervalIntegral_endChart_puncture_rec
    (continuousOn_comp_exchangeMap hc hu.continuousOn) (fun q ↦ (hHs q).continuous)
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))
  refine hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation hH hHs hL hc₀ hc₁ hu
    ((hh one).congr' ?_) ((hh inf).congr' ?_)
    (fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)) ?_
  · exact (eventually_exchangeMap_endChart c (by decide : one ≠ inf)).mono fun R hR ↦ by
      simp only [comp_apply, hR]
  · exact (eventually_exchangeMap_endChart_inf c).mono fun R hR ↦ by simp only [comp_apply, hR]
  · simpa only [eval₂_mfderiv_stdComplexLine ω] using hA

variable {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}

/-- **The energy identity of the input-exchange family capped at `0` at cap classes of its
asymptotic orbits.** Let `ω` be a closed nondegenerate two-form on a compact manifold `M`, and `a`
a homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes based at the base
points of the loops `γ₀`, `γ₁` and `γ` below. Let `K_c` be the member `c ∈ [0, 1]` of the
input-exchange family capped at `0` along a neck of length `L > 4`, for `C¹` period-one
Hamiltonians `H_q`, and let `u` be a smooth map of `S` whose energy density for `K_c` and
symplectic area density are integrable over `S`, and whose loops along the input ends `0`, `1` and
along the output end recentred at `c` converge, in `C¹` through charts as for a Floer solution at
nondegenerate orbits, to loops `γ₀`, `γ₁` and `γ`. Then for cap classes `κ₀`, `κ₁`, `κ` of these
loops

`∫_S E = A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) - ∫_S R_{K_c}(u)`,

where `κ₀ ⊔_u κ₁` is the cap class of `γ` glued from `κ₀` and `κ₁` along the seamed pair of pants
of `u ∘ Φ_c`, whose loops along the unrecentred ends are those of `u`. The capped end carries the
zero Hamiltonian, so `A_0(γ₀, κ₀)` is minus the area of `κ₀`. The smooth based caps `h₀₁`, `h₀`,
`h₁` of the loops of `u ∘ Φ_c` at height `0`, which are the loops of `u` there, enter the gluing,
and `hc₀'`, `hc₁'`, `hc'` those of the asymptotic loops define their actions. -/
theorem integral_floerEnergyDensity_cappedExchangePerturbation_eq_action_add_action_sub_action
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hL : 4 < L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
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
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      SphericalCapClass.action hσ hdσ ha₀ 0 hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  have hK := contMDiffAt_cappedExchangePerturbation_apply hH hHs hL c
  have hp := perturbationPullback_exchangeMap_cappedExchangePerturbation (H := H) (L := L)
    (by linarith) hc₀ hc₁
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by simp)
  -- Transport everything along `Φ_c`, which maps `S` onto itself, to the map `u ∘ Φ_c` and the
  -- capping datum `K_0` at `0`.
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ exchangeMap c)
      thricePuncturedSphereReal :=
    hu.comp (contDiff_exchangeMap c).contMDiff.contMDiffOn
      fun w hw ↦ (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw
  have hs := isOpen_thricePuncturedSphereReal.measurableSet
  have himage := image_exchangeMap_thricePuncturedSphereReal hc
  rw [← himage] at hE
  have hEv := integrableOn_of_integrableOn_image_exchangeMap hc hs hE
    fun w hw ↦ ω.floerEnergyDensity_comp_exchangeMap hK hp hc hu₁ hw
  -- The datum `K_0` is `C¹` on `S × M` and cylindrical on all three ends, with the Hamiltonian `0`
  -- on the capped end, and its curvature along `u ∘ Φ_c` is integrable.
  have hH' : ∀ q, Periodic (update H zero 0 q) 1 :=
    forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH zero
  have hHc' : ∀ q, Continuous (uncurry (update H zero 0 q)) :=
    forall_update_zero (P := fun f ↦ Continuous (uncurry f)) continuous_const
      (fun q ↦ (hHs q).continuous) zero
  have hRv := (hω.integrable_hamiltonianCurvature_cappedExchangePerturbation hH hHs hL le_rfl
    zero_le_one hv.continuousOn).integrableOn (s := thricePuncturedSphereReal)
  have key := hω.integral_floerEnergyDensity_eq_action_add_action_sub_action
    (K := cappedExchangePerturbation H L 0) (T₀ := L) (H := update H zero 0)
    (contMDiffAt_cappedExchangePerturbation_zero hH hHs hL)
    (fun q w x hw ↦ cappedExchangePerturbation_zero_eq_smul_endAngularForm (by linarith) q w x hw)
    hH' hHc' hv hEv (integrableOn_area_comp_exchangeMap hc hu₁ hA) hRv
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))
    hξ₀ hξp₀ hξΦ₀
    (eventually_forall_comp_exchangeMap_endChart_mem (by decide) hsrc₀)
    (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_le (by decide) Φ₀ (hconv₀ ε hε))
    hξ₁ hξp₁ hξΦ₁ (eventually_forall_comp_exchangeMap_endChart_mem (by decide) hsrc₁)
    (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_le (by decide) Φ₁ (hconv₁ ε hε))
    hξ hξp hξΦ (eventually_forall_comp_exchangeMap_endChart_inf_mem hsrc)
    (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_inf_le Φ (hconv ε hε))
    ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  rw [update_self, update_of_ne (by decide : one ≠ zero), update_of_ne (by decide : inf ≠ zero)]
    at key
  have hEeq := ω.integral_floerEnergyDensity_image_exchangeMap hK hp hc hu₁ hs subset_rfl
  have hReq := ω.integral_hamiltonianCurvature_image_exchangeMap hK hp hc u hs subset_rfl
  rw [himage] at hEeq hReq
  rw [hEeq, hReq]
  exact key

/-- **The capped actions along the input-exchange family capped at `0` are bounded below.** Under
the hypotheses of
`integral_floerEnergyDensity_cappedExchangePerturbation_eq_action_add_action_sub_action`, without
integrability of the energy density, let `u` solve the Floer equation `(du - X_{K_c})^{0,1} = 0` on
`S` for almost complex structures `J z` on the tangent spaces `T_{u(z)} M` tamed by `ω`, with
`|H_q| ≤ B_q`. Since the energy is nonnegative and the integrated curvature is at most
`B_0 + (B_0 + B_1 + B_∞)` in absolute value,

`-(B_0 + (B_0 + B_1 + B_∞)) ≤ A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ)`,

uniformly in `c` and in the neck length `L`. This is the lower bound on the area of the classes of
the members of the family between given capped orbits behind the support of the coefficients of
the left unit homotopy. -/
theorem neg_add_sum_le_action_add_action_sub_action_of_isComplexLinearMap_cappedExchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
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
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    -(B zero + ∑ q, B q) ≤ SphericalCapClass.action hσ hdσ ha₀ 0 hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) := by
  have hE := integrableOn_floerEnergyDensity_cappedExchangePerturbation_of_tendsto hω hH hHs hL
    hc₀ hc₁ (hu.of_le (by simp)) hA hγ₀ hγ₁ hγ hJ hfloer
  have hid :=
    integral_floerEnergyDensity_cappedExchangePerturbation_eq_action_add_action_sub_action hω hH
      hHs hL hc₀ hc₁ hu hE hA hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ
      hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  have hR := (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le hH
    hHs hB hL hc₀ hc₁ u thricePuncturedSphereReal)).1
  have hpos := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  linarith

/-- **The energy cutoff along the input-exchange family capped at `0` at cap classes.** Under the
hypotheses of
`neg_add_sum_le_action_add_action_sub_action_of_isComplexLinearMap_cappedExchangePerturbation`, the
energy of the Floer solution `u` is at most

`A_0(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) + (B_0 + (B_0 + B_1 + B_∞))`,

uniformly in `c` and in the neck length `L`: bounding the actions and the area of the class of `u`
bounds its energy. -/
theorem integral_floerEnergyDensity_cappedExchangePerturbation_le_action_add_action_sub_action_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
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
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤
      SphericalCapClass.action hσ hdσ ha₀ 0 hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) + (B zero + ∑ q, B q) := by
  have hE := integrableOn_floerEnergyDensity_cappedExchangePerturbation_of_tendsto hω hH hHs hL
    hc₀ hc₁ (hu.of_le (by simp)) hA hγ₀ hγ₁ hγ hJ hfloer
  have hid :=
    integral_floerEnergyDensity_cappedExchangePerturbation_eq_action_add_action_sub_action hω hH
      hHs hL hc₀ hc₁ hu hE hA hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ
      hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  have hR := (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le hH
    hHs hB hL hc₀ hc₁ u thricePuncturedSphereReal)).1
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
