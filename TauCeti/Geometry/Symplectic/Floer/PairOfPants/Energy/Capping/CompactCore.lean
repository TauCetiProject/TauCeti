/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass

/-!
# The energy of the core-perturbed capping families at cap classes

The capping families plumb the negative plane with Hamiltonian `H_q` into the input end `q ≠ ∞` of
the pair of pants `S = ℂ ∖ {0, 1}` with Hamiltonians `H`, along a neck of length `L`, giving the
datum `K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L`. Making their moduli
spaces regular calls for perturbing `K_L` on the core of `S` by Hamiltonian one-forms
`δ = δ_s ds + δ_t dt`, and their counts are indexed by cap classes of the asymptotic orbits. This
file writes the energy identity, the energy cutoff and the action bound of the perturbed data
`K_L + δ` at cap classes `κ₀`, `κ₁`, `κ` of the loops `γ₀`, `γ₁`, `γ` of a map `u` along the
ends `0`, `1` and `∞`, as `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping.CapClass`
does for `K_L` itself.

Let `δ` vanish off a compact set `D` contained in an open set `U` on which the signed longitudinal
coordinate of every end is at most `1`. Then `K_L + δ` is still `(update H q 0)_r(t) dt` beyond the
height `L` of each end and smooth on `S × M`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.CompactCore`), so on a compact manifold
with a closed nondegenerate two-form, for maps whose loops along the three ends converge in `C¹`
through charts:

* **The energy identity.** `E(u) = A₀(γ₀, κ₀) + A₁(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) -
  ∫_S R_{K_L + δ}(u)`, where `A_r` is the capped action `TauCeti.Floer.SphericalCapClass.action`
  for the Hamiltonian `update H q 0 r`
  (`integral_floerEnergyDensity_plumbedPerturbation_single_inf_add_eq_action_add_action_sub_action`,
  in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).

For a Floer solution `u` of `K_L + δ` with almost complex structures tamed by the form, with
`|H_r| ≤ B_r` and `∫ |R_δ(u)| ≤ C`:

* **The energy cutoff.** The energy of `u` over every region `Ω ⊆ S` is at most
  `A₀(γ₀, κ₀) + A₁(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) + B_q + B₀ + B₁ + B_∞ + C`
  (`setIntegral_le_action_add_action_sub_action_add_of_plumbedPerturbation_single_inf_add`).
* **The action bound.** `-(B_q + B₀ + B₁ + B_∞ + C) ≤ A₀(γ₀, κ₀) + A₁(γ₁, κ₁) - A_{H_∞}(γ, κ) +
  a((κ₀ ⊔_u κ₁) -ᵥ κ)`
  (`neg_add_sum_add_le_action_add_action_sub_action_of_plumbedPerturbation_single_inf_add`).

The constant `B_q + B₀ + B₁ + B_∞` does not depend on the neck length `L > 4`. For a jointly `C¹`
family of perturbations `δ_p` with a common compact support, over a compact set of parameters, one
constant `C ≥ 0` bounds `∫ |R_{δ_p}(u)|` for every parameter and every map into the compact target
(`IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`, in the namespace
`TauCeti.SmoothTwoForm`), so both bounds hold uniformly over the family of perturbations and over
the neck lengths: they are the support and compactness bounds that the counts of the perturbed
capping families need.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product and the classes of capped orbits.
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
variable {E G V V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {q : Puncture} {L : ℝ}
  {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)}
  {u : ℝ × ℝ → M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The core-perturbed capping datum `K_L + δ`, as a one-form on `ℂ` with components `K_s + δ_s`
and `K_t + δ_t`, satisfies the hypotheses of the cap-class energy theorems for data cylindrical
beyond the height `L` on the ends: it is `C¹` on `S × M` and `(update H q 0)_r(t) dt` beyond the
height `L` on each end `r`, the end Hamiltonians `update H q 0` are periodic and continuous, and
the curvature of `K_L + δ` along `u` is integrable over `S`. -/
private theorem plumbedPerturbation_single_inf_add_aux (hω : ω.IsNondegenerate) (hq : q ≠ inf)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContinuousOn u thricePuncturedSphereReal) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    (hKdef : K = fun w x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L w x +
      (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
        δt (Complex.equivRealProdCLM w) x • Complex.imCLM)) :
    ((fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1) =
      fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1 + δs z x) ∧
    ((fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) =
      fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) ∧
    (∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x)) ∧
    (∀ r w x, L ≤ r.endSign * (r.endCoord w).re →
      K w x = update H q 0 r (r.endCoord w).im x • r.endAngularForm w) ∧
    (∀ r, Periodic (update H q 0 r) 1) ∧ (∀ r, Continuous (uncurry (update H q 0 r))) ∧
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal := by
  have hKs : (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1) =
      fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1 + δs z x := by
    funext z x
    simp [hKdef]
  have hKt : (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) =
      fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x := by
    funext z x
    simp [hKdef]
  refine ⟨hKs, hKt, fun w x ↦ ?_, fun r w x hw ↦ ?_,
    forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q,
    forall_update_zero (P := fun f ↦ Continuous (uncurry f)) continuous_const
      (fun r ↦ (hHs r).continuous) q, ?_⟩
  · subst hKdef
    exact contMDiffAt_plumbedPerturbation_single_inf_add hq hH hHs hL hδs hδt w x
  · subst hKdef
    exact plumbedPerturbation_single_inf_add_eq_smul_endAngularForm hq (by linarith)
      (fun z hz ↦ hcore z (hDU hz) r) hs ht hw x
  · rw [hKs, hKt]
    exact hω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf_add hq hH hHs hL hδs
      hδt hD hU hDU hcore hs ht hu

/-- **The energy identity of a core-perturbed capping datum at cap classes.** Plumb the negative
plane with Hamiltonian `H_q` into the input end `q ≠ ∞` of the pair of pants with period-one `C¹`
Hamiltonians `H`, on a compact manifold with a closed nondegenerate two-form `ω`, along a neck of
length `L > 4`, and add a `C¹` perturbation `δ` whose components vanish off a compact set `D`
contained in an open set `U` on which the signed longitudinal coordinate of every end is at most
`1`. Let `u` be a smooth map of `S` whose energy density for `K_L + δ` and symplectic area density
are integrable over `S`, and whose loops along the ends `0`, `1` and `∞` converge, in `C¹` through
charts, to loops `γ₀`, `γ₁` and `γ`. Then for cap classes `κ₀`, `κ₁`, `κ` of these loops the
energy of `u` is the capped actions of the inputs, for the end Hamiltonians `update H q 0`, minus
that of the output, plus the area of the class of `u` relative to the three cap classes, minus the
integrated curvature of `K_L + δ`. -/
theorem
    integral_floerEnergyDensity_plumbedPerturbation_single_inf_add_eq_action_add_action_sub_action
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) u) thricePuncturedSphereReal)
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
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) u z =
      SphericalCapClass.action hσ hdσ ha₀ (update H q 0 .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (update H q 0 .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z (u z) := by
  -- The perturbed datum `K_L + δ` as a one-form on `ℂ`, and its components.
  set K : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L w x +
    (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
      δt (Complex.equivRealProdCLM w) x • Complex.imCLM) with hKdef
  obtain ⟨hKs, hKt, hK, hKH, hHp, hHc, hR⟩ := hω.plumbedPerturbation_single_inf_add_aux hq hH hHs
    hL hδs hδt hD hU hDU hcore hs ht hu.continuousOn hKdef
  rw [← hKs, ← hKt] at hE ⊢
  -- `K_L + δ` is `C¹` on `S × M` and equal to `(update H q 0)_r(t) dt` beyond the height `L` of
  -- each end, and the output Hamiltonian is `H_∞`.
  have e := hω.integral_floerEnergyDensity_eq_action_add_action_sub_action hK hKH hHp hHc hu hE hA
    hR hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀
    ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ
  rwa [update_of_ne hq.symm] at e

/-- **The energy cutoff of a core-perturbed capping datum at cap classes.** Under the hypotheses
of
`integral_floerEnergyDensity_plumbedPerturbation_single_inf_add_eq_action_add_action_sub_action`,
without integrability of the energy density, let `u` solve the Floer equation
`(du - X_{K_L + δ})^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent spaces
`T_{u(z)} M` tamed by `ω`, let `|H_r| ≤ B_r`, and let the integral of `|R_δ(u)|` be at most
`C ≥ 0`. Then the energy of `u` over every region `Ω ⊆ S` is at most the capped actions of the
inputs, for the end Hamiltonians `update H q 0`, minus that of the output, plus the area of the
class of `u` relative to the three cap classes, plus `B_q + B₀ + B₁ + B_∞ + C`, whatever the neck
length `L > 4`. -/
theorem setIntegral_le_action_add_action_sub_action_add_of_plumbedPerturbation_single_inf_add
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ ≤ ENNReal.ofReal C)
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
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) u z).toLinearMap)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) u z ≤
      SphericalCapClass.action hσ hdσ ha₀ (update H q 0 .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (update H q 0 .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) + (B q + ∑ r, B r + C) := by
  -- The integrated curvature of `K_L + δ` along `u` is at least `-(B_q + B₀ + B₁ + B_∞ + C)`.
  have hRC :=
    ω.neg_add_sum_add_le_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_add hq hH
      hHs hB hL hD.isClosed hU hDU hcore hs ht hC₀ hC thricePuncturedSphereReal
  -- The perturbed datum `K_L + δ` as a one-form on `ℂ`, and its components.
  set K : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L w x +
    (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
      δt (Complex.equivRealProdCLM w) x • Complex.imCLM) with hKdef
  obtain ⟨hKs, hKt, hK, hKH, hHp, hHc, hR⟩ := hω.plumbedPerturbation_single_inf_add_aux hq hH hHs
    hL hδs hδt hD hU hDU hcore hs ht hu.continuousOn hKdef
  rw [← hKs, ← hKt] at hfloer hRC ⊢
  have e := hω.setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add hK hKH hHp hHc hu
    hA hR hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀
    ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ hRC hJ hfloer hΩ
  rwa [update_of_ne hq.symm] at e

/-- **The action bound of a core-perturbed capping datum at cap classes.** Under the hypotheses of
`setIntegral_le_action_add_action_sub_action_add_of_plumbedPerturbation_single_inf_add`, the capped
actions of the inputs, for the end Hamiltonians `update H q 0`, minus that of the output, plus the
area of the class of `u` relative to the three cap classes, is at least
`-(B_q + B₀ + B₁ + B_∞ + C)`, whatever the neck length `L > 4`. This is the lower bound on the area
of the classes of the perturbed capping family between given capped orbits behind the support of
its counts. -/
theorem neg_add_sum_add_le_action_add_action_sub_action_of_plumbedPerturbation_single_inf_add
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ ≤ ENNReal.ofReal C)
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
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) u z).toLinearMap) :
    -(B q + ∑ r, B r + C) ≤
      SphericalCapClass.action hσ hdσ ha₀ (update H q 0 .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (update H q 0 .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) := by
  -- The energy over the empty set vanishes.
  have hcut := setIntegral_le_action_add_action_sub_action_add_of_plumbedPerturbation_single_inf_add
    hω hq hH hHs hB hL hδs hδt hD hU hDU hcore hs ht hu hA hC₀ hC hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀
    hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ
    hJ hfloer (empty_subset _)
  rw [Measure.restrict_empty, integral_zero_measure] at hcut
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
