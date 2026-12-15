/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Center
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic

/-!
# The energy of the capping family at cap classes of its asymptotic orbits

The unit of the pair-of-pants product is the count of negative PSS planes, and its unit property is
proved with the *capping families*: the negative plane with Hamiltonian `H_q` is plumbed into the
input end `q ≠ ∞` of the pair of pants `S = ℂ ∖ {0, 1}` with Hamiltonians `H`, along a neck of
length `L`, giving the perturbation
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L`. For `L > 2` this datum is
cylindrical on all three ends of `S`, with the end Hamiltonians `update H q 0`
(`TauCeti.Floer.plumbedPerturbation_single_inf_eq_smul_endAngularForm`), and for `L > 4` it is
smooth across the capped puncture `q`, the centre of the pole disc of the plane
(`TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_inf`).

The counts of this family are indexed by cap classes of the asymptotic orbits, as for the
pair-of-pants product. This file writes the energy identity of the capping family, its action bound
and its energy cutoff, at cap classes `κ₀`, `κ₁`, `κ` of the asymptotic loops `γ₀`, `γ₁`, `γ` of a
map `u` of `S` along the ends `0`, `1` and `∞`:

`E(u) = A₀(γ₀, κ₀) + A₁(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) - ∫_S R_{K_L}(u)`,

where `A_r` is the capped action `TauCeti.Floer.SphericalCapClass.action` for the Hamiltonian
`update H q 0 r` and `a((κ₀ ⊔_u κ₁) -ᵥ κ)` is the area of the class of `u` relative to the three
cap classes
(`integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_action_add_action_sub_action`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). The Hamiltonian of the capped end is `0`,
so its capped action is minus the area of its cap class. For a Floer solution `u` of the capping
family with almost complex structures tamed by the form, and `|H_r| ≤ B_r`:

* **The action bound.** `-(B_q + B₀ + B₁ + B_∞) ≤ A₀(γ₀, κ₀) + A₁(γ₁, κ₁) - A_{H_∞}(γ, κ) +
  a((κ₀ ⊔_u κ₁) -ᵥ κ)` (`neg_add_sum_le_action_add_action_sub_action_of_isComplexLinearMap_`
  `plumbedPerturbation_single_inf`).
* **The energy cutoff.** The energy of `u` over every region `Ω ⊆ S` is at most
  `A₀(γ₀, κ₀) + A₁(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) + B_q + B₀ + B₁ + B_∞`
  (`setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le_action_add_action_sub_`
  `action_add`).

The energy cutoff needs no integrability of the energy density: for almost complex structures
tamed by the form, the energy density of a Floer solution of the capping family whose symplectic
area density is integrable over `S` and whose loops along the three ends converge is integrable
over `S`
(`integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf_of_tendsto`).

The constant `B_q + B₀ + B₁ + B_∞` does not depend on the neck length `L > 4`
(`TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_le`),
so both bounds are uniform along the family: they are the support and compactness bounds that the
counts of the capping families need, at the cap classes indexing those counts.

**Across the capped puncture.** The capped puncture `q` is the centre of the pole disc of the
plane, where `K_L` vanishes, and the maps counted by the capping family extend across it. If `u`
extends across `q`, `C¹` there, its loops along the capped end converge to the constant loop at the
value of `u` at the puncture, in `C¹` through a chart there
(`TauCeti.Floer.tendsto_comp_endChart_of_continuousAt`,
`TauCeti.Floer.exists_partialDiffeomorph_eventually_forall_mem_and_norm_le`), so the hypotheses on
the capped end hold for this constant loop. Capping it by the constant cap, whose class has action
`0` for the zero Hamiltonian of the capped end
(`TauCeti.Floer.SphericalCapClass.action_zero_mk_refl`), the capped end drops out of the identity:
for the capping family at `0`,

`E(u) = A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ_c ⊔_u κ₁) -ᵥ κ) - ∫_S R_{K_L}(u)`,

with `κ_c` the constant cap class at `u(0)`
(`integral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_eq_action_sub_action`), and
symmetrically for the capping family at `1`
(`integral_floerEnergyDensity_plumbedPerturbation_single_inf_one_eq_action_sub_action`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product and the classes of capped orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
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
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M]
  [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {q : Puncture} {L : ℝ}
  {u : ℝ × ℝ → M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}

omit [I.Boundaryless] [T2Space M] in
/-- **The energy density of the capping family is integrable.** Plumb the negative plane with
Hamiltonian `H_q` into the input end `q ≠ ∞` of the pair of pants with period-one `C¹` Hamiltonians
`H`, on a compact manifold with a nondegenerate two-form `ω`, along a neck of length `L > 4`. Let
`u` be a smooth solution of the Floer equation `(du - X_{K_L})^{0,1} = 0` on `S`, for almost complex
structures tamed by `ω`, whose symplectic area density is integrable over `S` and whose loops along
the three ends converge. Then its energy density is integrable over `S`
(`integrableOn_floerEnergyDensity_of_isComplexLinearMap`): the capped datum is `C¹` on `S × M` and
`(update H q 0)_r(t) dt` beyond the height `L` of each end `r`. -/
theorem integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf_of_tendsto
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal :=
  hω.integrableOn_floerEnergyDensity_of_isComplexLinearMap (H := update H q 0) (T₀ := L)
    (fun w x ↦ contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x)
    (fun r w x hw ↦
      plumbedPerturbation_single_inf_eq_smul_endAngularForm hq (by linarith) r hw x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q) (hu.of_le (by simp))
    (by simp_rw [eval₂_mfderiv_stdComplexLine ω]; exact hA)
    (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL
      hu.continuousOn)
    (tendsto_intervalIntegral_endChart_puncture_rec hu.continuousOn
      (forall_update_zero (P := fun f ↦ Continuous (uncurry f)) continuous_const
        (fun r ↦ (hHs r).continuous) q) hγ₀ hγ₁ hγ) hJ hfloer

/-- **The energy identity of the capping family at cap classes of its asymptotic orbits.** Plumb
the negative plane with Hamiltonian `H_q` into the input end `q ≠ ∞` of the pair of pants with
period-one `C¹` Hamiltonians `H`, on a compact manifold with a closed nondegenerate two-form `ω`,
along a neck of length `L > 4`. Let `u` be a smooth map of `S` whose energy density for the capped
datum and symplectic area density are integrable over `S`, and whose loops along the ends `0`, `1`
and `∞` converge, in `C¹` through charts, to loops `γ₀`, `γ₁` and `γ`. Then for cap classes `κ₀`,
`κ₁`, `κ` of these loops the energy of `u` is the capped actions of the inputs, for the end
Hamiltonians `update H q 0`, minus that of the output, plus the area of the class of `u` relative to
the three cap classes, minus the integrated curvature. -/
theorem integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_action_add_action_sub_action
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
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
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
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
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- The capped datum is `C¹` on `S × M` and equal to `(update H q 0)_r(t) dt` beyond the height
  -- `L` of each end, and the output Hamiltonian is `H_∞`.
  have e := hω.integral_floerEnergyDensity_eq_action_add_action_sub_action (H := update H q 0)
    (T₀ := L)
    (fun w x ↦ contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x)
    (fun r w x hw ↦ plumbedPerturbation_single_inf_eq_smul_endAngularForm hq (by linarith) r hw x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q)
    (forall_update_zero (P := fun f ↦ Continuous (uncurry f)) continuous_const
      (fun r ↦ (hHs r).continuous) q) hu hE hA
    (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL
      hu.continuousOn)
    hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁
    ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ
  rwa [update_of_ne hq.symm] at e

/-- **The action bound of the capping family at cap classes of its asymptotic orbits.** Under the
hypotheses of
`integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_action_add_action_sub_action`,
without integrability of the energy density, let `u` solve the Floer equation
`(du - X_{K_L})^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent spaces
`T_{u(z)} M` tamed by `ω`, and let `|H_r| ≤ B_r`. Then the capped actions of the inputs, for the end
Hamiltonians `update H q 0`, minus that of the output, plus the area of the class of `u` relative to
the three cap classes, is at least `-(B_q + B₀ + B₁ + B_∞)`, whatever the neck length `L > 4`. This
is the lower bound on the area of the classes of the capping family between given capped orbits
behind the support of its counts. -/
theorem
    neg_add_sum_le_action_add_action_sub_action_of_isComplexLinearMap_plumbedPerturbation_single_inf
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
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
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    -(B q + ∑ r, B r) ≤
      SphericalCapClass.action hσ hdσ ha₀ (update H q 0 .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (update H q 0 .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) := by
  have e := hω.neg_le_action_add_action_sub_action_of_isComplexLinearMap (H := update H q 0)
    (T₀ := L)
    (fun w x ↦ contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x)
    (fun r w x hw ↦ plumbedPerturbation_single_inf_eq_smul_endAngularForm hq (by linarith) r hw x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q)
    (forall_update_zero (P := fun f ↦ Continuous (uncurry f)) continuous_const
      (fun r ↦ (hHs r).continuous) q) hu hA
    (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL
      hu.continuousOn)
    hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁
    ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ
    (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_le hq hH hHs
      hB hL u _)).1 hJ hfloer
  rwa [update_of_ne hq.symm] at e

/-- **The energy cutoff of the capping family at cap classes of its asymptotic orbits.** Under the
hypotheses of
`neg_add_sum_le_action_add_action_sub_action_of_isComplexLinearMap_plumbedPerturbation_single_inf`,
the energy of the Floer solution `u` over every region `Ω ⊆ S` is at most the capped actions of the
inputs, for the end Hamiltonians `update H q 0`, minus that of the output, plus the area of the
class of `u` relative to the three cap classes, plus `B_q + B₀ + B₁ + B_∞`, whatever the neck
length `L > 4`. So bounding the actions and the area of the class bounds the energy uniformly over
the family. -/
theorem
  setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le_action_add_action_sub_action_add
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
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
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      SphericalCapClass.action hσ hdσ ha₀ (update H q 0 .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (update H q 0 .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) + (B q + ∑ r, B r) := by
  have e := hω.setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add
    (H := update H q 0) (T₀ := L)
    (fun w x ↦ contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x)
    (fun r w x hw ↦ plumbedPerturbation_single_inf_eq_smul_endAngularForm hq (by linarith) r hw x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q)
    (forall_update_zero (P := fun f ↦ Continuous (uncurry f)) continuous_const
      (fun r ↦ (hHs r).continuous) q) hu hA
    (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL
      hu.continuousOn)
    hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁
    ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ
    (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_le hq hH hHs
      hB hL u _)).1 hJ hfloer hΩ
  rwa [update_of_ne hq.symm] at e

/-- **The energy identity of the capping family at `0` across the capped puncture.** Plumb the
negative plane with Hamiltonian `H_0` into the input end `0` of the pair of pants, along a neck of
length `L > 4`, and let `u` be a map as in
`integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_action_add_action_sub_action` which
is moreover `C¹` at the capped puncture `0`, but without hypotheses on the loops of `u` along the
capped end. Those loops converge to the constant loop at the value of `u` at the puncture, which
the constant cap caps, and the energy of `u` is the capped action of the input `1` minus that of
the output, plus the area of the class of `u` relative to `κ₁`, `κ` and the constant cap class,
minus the integrated curvature: the capped end contributes no action. -/
theorem integral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_eq_action_sub_action
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hu₀ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM Puncture.zero.endCenter))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₁ y : M} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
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
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM Puncture.zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM Puncture.zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₁ : SphericalCapClass a c γ₁)
    (κ : SphericalCapClass a c γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn
            (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ)
            (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I)
              (u (Complex.equivRealProdCLM Puncture.zero.endCenter))).homotopyClass))
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- Along the capped end the loops of `u` converge in `C¹`, through a chart at `u(c_q)`, to the
  -- constant loop at `u(c_q)`.
  obtain ⟨Φ₀, hΦ₀, hsrc₀, hconv₀⟩ :=
    exists_partialDiffeomorph_eventually_forall_mem_and_norm_le (I := I) hu₀
  have e :=
    hω.integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_action_add_action_sub_action
    (q := .zero) (by decide) hH hHs hL hu hE hA
    (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ₁ hγ
    (Φ₀ := Φ₀) (ξ₀ := fun _ ↦ Φ₀ (u (Complex.equivRealProdCLM Puncture.zero.endCenter)))
    contDiff_const
    (fun _ ↦ rfl) (fun _ ↦ Φ₀.map_source hΦ₀) hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁
    hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha ⟨_, isSmoothBasedCap_refl _⟩ hc₁ h₀₁ h₀ h₁ h
    (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I) _).homotopyClass) κ₁ κ
  -- The constant cap of the capped end has area `0` and its Hamiltonian is `0`.
  rw [e, update_self, update_of_ne (show Puncture.one ≠ Puncture.zero by decide),
    SphericalCapClass.action_zero_mk_refl]
  ring

/-- **The energy identity of the capping family at `1` across the capped puncture.** Plumb the
negative plane with Hamiltonian `H_1` into the input end `1` of the pair of pants, along a neck of
length `L > 4`, and let `u` be a map as in
`integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_action_add_action_sub_action` which
is moreover `C¹` at the capped puncture `1`, but without hypotheses on the loops of `u` along the
capped end. Those loops converge to the constant loop at the value of `u` at the puncture, which
the constant cap caps, and the energy of `u` is the capped action of the input `0` minus that of
the output, plus the area of the class of `u` relative to `κ₀`, `κ` and the constant cap class,
minus the integrated curvature: the capped end contributes no action. -/
theorem integral_floerEnergyDensity_plumbedPerturbation_single_inf_one_eq_action_sub_action
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hu₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM Puncture.one.endCenter))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y : M} {γ₀ : Path y₀ y₀} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM Puncture.one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM Puncture.one.endCenter)) hσ hdσ b)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ : SphericalCapClass a c γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀
            (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ)
            (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I)
              (u (Complex.equivRealProdCLM Puncture.one.endCenter))).homotopyClass))
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- Along the capped end the loops of `u` converge in `C¹`, through a chart at `u(c_q)`, to the
  -- constant loop at `u(c_q)`.
  obtain ⟨Φ₁, hΦ₁, hsrc₁, hconv₁⟩ :=
    exists_partialDiffeomorph_eventually_forall_mem_and_norm_le (I := I) hu₁
  have e :=
    hω.integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_action_add_action_sub_action
    (q := .one) (by decide) hH hHs hL hu hE hA hγ₀
    (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀
    (Φ₁ := Φ₁) (ξ₁ := fun _ ↦ Φ₁ (u (Complex.equivRealProdCLM Puncture.one.endCenter)))
    contDiff_const
    (fun _ ↦ rfl) (fun _ ↦ Φ₁.map_source hΦ₁) hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₀
    ⟨_, isSmoothBasedCap_refl _⟩ h₀₁ h₀ h₁ h κ₀
    (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I) _).homotopyClass) κ
  -- The constant cap of the capped end has area `0` and its Hamiltonian is `0`.
  rw [e, update_self, update_of_ne (show Puncture.zero ≠ Puncture.one by decide),
    SphericalCapClass.action_zero_mk_refl]
  ring

end TauCeti.SmoothTwoForm.IsNondegenerate
