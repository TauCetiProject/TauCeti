/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.Nondegenerate

/-!
# The energy of pairs of pants with core perturbations at cap classes, uniformly over families

Transversality for the pair-of-pants product perturbs the canonical datum
`K = TauCeti.Floer.pairOfPantsPerturbation H` on `S = ℂ ∖ {0, 1}` by Hamiltonian one-forms
`δ_p = δ_{s,p} ds + δ_{t,p} dt`, for parameters `p` in a compact set `A`, supported in a common
compact set `D` of the core on which `K` vanishes. The product counts the solutions of
`(du - X_{K + δ_p})^{0,1} = 0` class by class, with the class `A(u) = (κ₀ ⊔_u κ₁) -ᵥ κ` of `u`
relative to cap classes `κ₀`, `κ₁`, `κ` of its asymptotic orbits (the cap class `κ₀ ⊔_u κ₁` is
glued from `κ₀` and `κ₁` along the seamed pair of pants of `u`,
`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom`). Its coefficients are supported by a
lower bound on the area of these classes, and the compactness of its moduli spaces below an area
level rests on an energy cutoff; both have to hold uniformly over the family, so that one support
bound serves every perturbation used.

This file proves both, for Floer solutions in a closed symplectic manifold `(M, ω)` whose ends are
cylindrical and nondegenerate in symplectic charts, as in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.Nondegenerate`. With `|H_q| ≤ B_q`,
there is a constant `C ≥ 0`, depending on the Hamiltonians, the family and its support but on no
solution and no cap class, such that for every `p ∈ A`, every such solution `u` for `K + δ_p` with
almost complex structures tamed by `ω`, and all cap classes:

* **the energy cutoff**: the energy of `u` over every region `Ω ⊆ S` is at most
  `A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A(u)) + B₀ + B₁ + B_∞ + C`
  (`exists_setIntegral_le_action_add_action_sub_action_add_of_pairOfPantsPerturbation_add`, in
  the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), where `A_H` is the capped action
  `TauCeti.Floer.SphericalCapClass.action`;
* **the action bound**: `-(B₀ + B₁ + B_∞ + C) ≤ A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) +
  ω(A(u))`
  (`exists_neg_sum_add_le_action_add_action_sub_action_of_pairOfPantsPerturbation_add`, in the same
  namespace). Fixing reference cap classes, this bounds below the areas of the classes of all
  solutions between given capped orbits, uniformly over the family.

The perturbed datum `K + δ_p` is equal to `H_q(t) dt` beyond the height `2` on each end
(`TauCeti.Floer.pairOfPantsPerturbation_add_eq_smul_endAngularForm`) and smooth on `S × M`
(`TauCeti.Floer.contMDiffAt_pairOfPantsPerturbation_add`), so the energy cutoff at cap classes for
data cylindrical on the ends
(`setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add_of_cylindrical`) applies to
it. In the namespace `TauCeti.SmoothTwoForm`, its curvature is integrable
(`IsNondegenerate.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation_add`), and its
integrated curvature is bounded by `B₀ + B₁ + B_∞ + C` uniformly over the family, since `M` is
compact
(`IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere CategoryTheory
  AlgebraicTopology HomotopyGroup
open scoped Topology NNReal _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω₀ : SymplecticForm V}
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {B : Puncture → ℝ} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {IN : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold IN 1 N]

/-- **The energy cutoff at cap classes for core perturbations, uniform over a compact family.** Let
`ω` be a closed nondegenerate two-form on a compact manifold `M`, and `a` a homomorphism on
`H₂(M; ℤ)` which is the integral of `ω` on spherical classes. Let `K` be the pair-of-pants
perturbation of period-one `C¹` Hamiltonians `H_q` with `|H_q| ≤ B_q`, and let `δ_p` be a jointly
`C¹` family of perturbations, for parameters `p` in a compact set `A`, supported in a common
compact set `D` of the core: `D` lies in an open set `U` on which the signed longitudinal
coordinate of every end is at most `1`. Then there is a constant `C ≥ 0` with the following
property.

Let `p ∈ A` and let `u` be a smooth finite-energy solution of `(du - X_{K + δ_p})^{0,1} = 0` on `S`
for almost complex structures `J z` tamed by `ω`, with integrable symplectic area density, whose
loops along the input ends `0`, `1` and the output end converge to loops `γ₀`, `γ₁` and `γ`, and
whose ends are cylindrical and nondegenerate in symplectic charts beyond a height `s₀ ≥ 2`, as in
`setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add_of_cylindrical`. Then for all
cap classes `κ₀`, `κ₁`, `κ` of these loops and every region `Ω ⊆ S`, the energy of `u` over `Ω` is
at most
`A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) + B₀ + B₁ + B_∞ + C`. -/
theorem exists_setIntegral_le_action_add_action_sub_action_add_of_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ (u : ℝ × ℝ → M)
      (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
      (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))),
      (∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z)) →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 +
              δs p z x)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
              δt p z x) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt p z x) u z) ≠ ⊤ →
      IntegrableOn (fun z ↦ ω.val (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
        thricePuncturedSphereReal →
      ∀ s₀ : ℝ, 2 ≤ s₀ → ∀ Y : Puncture → Set M, (∀ q, IsCompact (Y q)) →
      (∀ q, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ Y q) →
      ∀ Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y),
      (∀ q s t, s₀ < s →
        J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t)))) →
      (∀ q t, ∀ y ∈ Y q, (hω.symplecticFormAt y).Tames (Jq q t y)) →
      ∀ φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞), (∀ q, Y q ⊆ (φ q).source) →
      (∀ q, ∀ y ∈ Y q, ∀ v w : TangentSpace I y,
        ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w)) →
      ∀ H' : Puncture → ℝ → V → ℝ, (∀ q t, ∀ y ∈ Y q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q) →
      (∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q))) → (∀ q, Periodic (H' q) 1) →
      ∀ J' : Puncture → ℝ → V → AlmostComplexStructure V,
      (∀ q t, ∀ y ∈ Y q,
        IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap) →
      ∀ W : Puncture → Set (ℝ × V), (∀ q, IsOpen (W q)) →
      (∀ q, ContDiffOn ℝ 2
        (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q)) →
      (∀ q, Periodic (J' q) 1) → (∀ q, univ ×ˢ (φ q '' Y q) ⊆ W q) →
      ∀ (L : Puncture → ℝ≥0)
        (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q))),
      (∀ q (x : ℝ → V), Periodic x 1 →
        (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
        (∀ t, x t ∈ φ q '' Y q) →
        IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1)
          (x 0)) →
      ∀ (y₀ y₁ y : M) (γ₀ : Path y₀ y₀) (γ₁ : Path y₁ y₁) (γ : Path y y)
        (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
        (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
        (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
        (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
        (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
        (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
        (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v),
      (∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
        (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)))
          v) →
      (∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v) →
      (∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v) →
      ∀ (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
        (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ),
      ∀ Ω ⊆ thricePuncturedSphereReal, ∫ z in Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
            δt p z x) u z ≤
        SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
          SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
          SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
          PeriodGroup.area _ _
            (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
            (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
            (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
            -ᵥ κ) + ((∑ q, B q) + C) := by
  -- The curvature allowance of the family, on the compact target window `M`.
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le hH hHs hB hδs hδt
      hA hD isCompact_univ hU hDU hcore hs ht
  refine ⟨C, hC, fun p hp u hu J hJ hfloer hE harea s₀ hs₀ Y hY huY Jq hJq hJt φ hYφ hφ H' hHH' hH'
    hH'per J' hJJ' W hW hJ' hJ'per hYW L hL hnd y₀ y₁ y γ₀ γ₁ γ hγ₀ hγ₁ hγ ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀
    h₁ h κ₀ κ₁ κ Ω hΩ ↦ ?_⟩
  have hι : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 1
      (fun r : (ℝ × ℝ) × M ↦ ((p, r.1), r.2)) :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd
  -- The perturbed datum `K + δ_p` as a one-form on `ℂ`, and its components.
  set K : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦ pairOfPantsPerturbation H w x +
    (δs p (Complex.equivRealProdCLM w) x • Complex.reCLM +
      δt p (Complex.equivRealProdCLM w) x • Complex.imCLM) with hKdef
  have hKs : (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1) =
      fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x := by
    funext z x
    simp [hKdef]
  have hKt : (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) =
      fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt p z x := by
    funext z x
    simp [hKdef]
  -- The integrated curvature of `K + δ_p` along `u` is at least `-(B₀ + B₁ + B_∞ + C)`.
  have hR := hω.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation_add (δs := δs p)
    (δt := δt p) hH hHs (hδs.comp hι) (hδt.comp hι) hD hU hDU hcore (hs p hp) (ht p hp)
    hu.continuousOn
  have hRC : -((∑ q, B q) + C) ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt p z x) z (u z) := by
    refine neg_le_of_abs_le ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun q _ ↦
      (abs_nonneg _).trans (hB q 0 (u 0))) hC), ← Real.eNorm_eq_ofReal_abs]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      ((setLIntegral_le_lintegral _ _).trans (hbound p hp u fun _ _ ↦ mem_univ _))
  rw [← hKs, ← hKt] at hfloer hE hR hRC ⊢
  -- `K` and `H` are given explicitly: otherwise they are unified with the unfolded datum through
  -- its smoothness, before `hH` fixes `H`, and the hypotheses stated with `K` no longer match.
  exact hω.setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add_of_cylindrical
    (K := K) (H := H)
    (fun w x ↦ contMDiffAt_pairOfPantsPerturbation_add (δs := δs p) (δt := δt p) hH hHs
      (hδs.comp hι) (hδt.comp hι) w x)
    (fun q w x hw ↦ pairOfPantsPerturbation_add_eq_smul_endAngularForm
      (fun z hz ↦ hcore z (hDU hz) q) (hs p hp) (ht p hp) hw x)
    hH hHs hu hfloer hE harea hR hs₀ hY huY hJq hJt φ hYφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hYW
    hL hnd hγ₀ hγ₁ hγ ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ hRC hJ hΩ

/-- **The action bound at cap classes for core perturbations, uniform over a compact family.**
Under the hypotheses of
`exists_setIntegral_le_action_add_action_sub_action_add_of_pairOfPantsPerturbation_add` there is a
constant `C ≥ 0` such that, for every `p ∈ A`, every solution `u` of the Floer equation
`(du - X_{K + δ_p})^{0,1} = 0` on `S` as there, and all cap classes `κ₀`, `κ₁`, `κ` of its
asymptotic loops,

`-(B₀ + B₁ + B_∞ + C) ≤ A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ)`.

For fixed cap classes of the asymptotic orbits this bounds below the area of the class of every
solution between them, by a constant that serves every perturbation of the family: the lower
support bound of the coefficients of the perturbed pair-of-pants product. -/
theorem exists_neg_sum_add_le_action_add_action_sub_action_of_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ (u : ℝ × ℝ → M)
      (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
      (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))),
      (∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z)) →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 +
              δs p z x)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
              δt p z x) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt p z x) u z) ≠ ⊤ →
      IntegrableOn (fun z ↦ ω.val (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
        thricePuncturedSphereReal →
      ∀ s₀ : ℝ, 2 ≤ s₀ → ∀ Y : Puncture → Set M, (∀ q, IsCompact (Y q)) →
      (∀ q, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ Y q) →
      ∀ Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y),
      (∀ q s t, s₀ < s →
        J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t)))) →
      (∀ q t, ∀ y ∈ Y q, (hω.symplecticFormAt y).Tames (Jq q t y)) →
      ∀ φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞), (∀ q, Y q ⊆ (φ q).source) →
      (∀ q, ∀ y ∈ Y q, ∀ v w : TangentSpace I y,
        ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w)) →
      ∀ H' : Puncture → ℝ → V → ℝ, (∀ q t, ∀ y ∈ Y q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q) →
      (∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q))) → (∀ q, Periodic (H' q) 1) →
      ∀ J' : Puncture → ℝ → V → AlmostComplexStructure V,
      (∀ q t, ∀ y ∈ Y q,
        IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap) →
      ∀ W : Puncture → Set (ℝ × V), (∀ q, IsOpen (W q)) →
      (∀ q, ContDiffOn ℝ 2
        (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q)) →
      (∀ q, Periodic (J' q) 1) → (∀ q, univ ×ˢ (φ q '' Y q) ⊆ W q) →
      ∀ (L : Puncture → ℝ≥0)
        (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q))),
      (∀ q (x : ℝ → V), Periodic x 1 →
        (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
        (∀ t, x t ∈ φ q '' Y q) →
        IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1)
          (x 0)) →
      ∀ (y₀ y₁ y : M) (γ₀ : Path y₀ y₀) (γ₁ : Path y₁ y₁) (γ : Path y y)
        (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
        (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
        (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
        (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
        (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
        (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
        (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v),
      (∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
        (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)))
          v) →
      (∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v) →
      (∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v) →
      ∀ (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
        (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ),
      -((∑ q, B q) + C) ≤
        SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
          SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
          SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
          PeriodGroup.area _ _
            (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
            (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
            (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
            -ᵥ κ) := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_setIntegral_le_action_add_action_sub_action_add_of_pairOfPantsPerturbation_add
      (ω₀ := ω₀) (hσ := hσ) (hdσ := hdσ) (a := a) (c := c) hH hHs hB hδs hδt hA hD hU hDU hcore hs
      ht
  refine ⟨C, hC, fun p hp u hu J hJ hfloer hE harea s₀ hs₀ Y hY huY Jq hJq hJt φ hYφ hφ H' hHH' hH'
    hH'per J' hJJ' W hW hJ' hJ'per hYW L hL hnd y₀ y₁ y γ₀ γ₁ γ hγ₀ hγ₁ hγ ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀
    h₁ h κ₀ κ₁ κ ↦ ?_⟩
  -- The energy over the empty set vanishes.
  have hcut := hbound p hp u hu J hJ hfloer hE harea s₀ hs₀ Y hY huY Jq hJq hJt φ hYφ hφ H' hHH' hH'
    hH'per J' hJJ' W hW hJ' hJ'per hYW L hL hnd y₀ y₁ y γ₀ γ₁ γ hγ₀ hγ₁ hγ ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀
    h₁ h κ₀ κ₁ κ ∅ (empty_subset _)
  rw [Measure.restrict_empty, integral_zero_measure] at hcut
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
