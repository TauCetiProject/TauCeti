/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Truncation

/-!
# The energy identity of pairs of pants whose ends converge in `C¹`

Let `u` be a smooth map of the pair of pants `S = ℂ ∖ {0, 1}` into a closed manifold `M` with a
closed nondegenerate two-form `σ`, and let `K` be a `C¹` perturbation which is `H_q(t) dt` far out
on every end `q`. Suppose that the loops of `u` converge in `C¹` along every end to smooth loops
`γ_q` (`TauCeti.Floer.HasLoopLimit`) with smooth caps, and that the energy of `u` is finite. Then
for all cap classes `κ_q` of the loops

`E(u) = A(κ_0) + A(κ_1) - A(κ_∞) + σ(B) - ∫_S R_K(u)`,

where `B` is the class of the period group by which the cap class glued from `κ_0` and `κ_1` along
`u` (`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ_∞`, and `R_K` is the
curvature of `K`.

The identities of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass` read the limit
loops in charts of `M` and assume that the area density `u^*σ` is integrable over `S`. Neither is
part of the definition of a Floer pair of pants (`TauCeti.SmoothTwoForm.IsFloerPairOfPants`). Here
the ends need no chart, and `u^*σ` need not be integrable: the areas are taken over the truncations
`S_R` and the limit `R → ∞` is taken in the energy identity over `S_R`
(`integral_floerEnergyDensity_truncation_of_eq_smul_endAngularForm`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `tendsto_setIntegral_truncation_floerEnergyDensity_of_hasLoopLimit`: the energies over the
  truncations `S_R` converge to the right-hand side, for a map of any energy.
* `integrableOn_floerEnergyDensity_of_hasLoopLimit`: the energy is finite if its density is
  nonnegative.
* `integral_floerEnergyDensity_eq_action_add_action_sub_action_of_hasLoopLimit`: the energy
  identity.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1, on the energy identity for Hamiltonian
  perturbations.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy of solutions on surfaces with cylindrical ends.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere CategoryTheory
  AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {u : ℝ × ℝ → M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **The energies over the truncations of a pair of pants whose ends converge in `C¹`.** Let `σ`
be a closed nondegenerate two-form on a closed manifold `M`, let `K` be a `C¹` perturbation which is
`H_q(t) dt` beyond the height `T₀` on every end `q`, for `C¹` Hamiltonians `H_q` of period one, and
let `u` be smooth on `S`. If the loops of `u` along the ends converge in `C¹` to the loops `γ₀`,
`γ₁` and `γ` with smooth caps, then the energies of `u` over the truncations `S_R` converge as
`R → ∞`. For all cap classes `κ₀`, `κ₁` and `κ` of the loops the limit is `A(κ₀) + A(κ₁) - A(κ)`,
plus the area of the class by which the cap class glued from `κ₀` and `κ₁` along `u` differs from
`κ`, minus the integrated curvature of `K`. The map `u` need not solve the Floer equation or have
finite energy. The output end is read with its height reversed. -/
theorem tendsto_setIntegral_truncation_floerEnergyDensity_of_hasLoopLimit
    (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {g₀ g₁ g : ℝ → M} (hg₀ : HasLoopLimit I (u ∘ endChart .zero) g₀)
    (hg₁ : HasLoopLimit I (u ∘ endChart .one) g₁)
    (hg : HasLoopLimit I (fun z ↦ u (endChart .inf (-z.1, z.2))) g)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ) :
    Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) atTop (𝓝 (
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pairOfPantsGlue hu.continuousOn hγ₀ hγ₁ hγ κ₀ κ₁ -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))) := by
  have h₀ := exists_isSmoothBasedCap_pairOfPantsInputLoop hu (q := .zero) (by decide) hγ₀
    (exists_isSmoothBasedCap_iff.1 hc₀).1
  have h₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop hu (q := .one) (by decide) hγ₁
    (exists_isSmoothBasedCap_iff.1 hc₁).1
  -- The symplectic areas over the truncations converge to that of the glued cap class minus those
  -- of `κ₀` and `κ₁`, and the Hamiltonian terms and the curvature terms converge.
  have hA := SphericalCapClass.tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom hu hγ₀
    hγ₁ hγ hg₀ hg₁ hg ha₀ ha₁ ha hc₀ hc₁ (IsSmoothBasedCap.exists_collaredTrans h₀ h₁) h₀ h₁ h κ₀ κ₁
  have hh := tendsto_finsetSum Finset.univ fun q _ ↦ (tendsto_intervalIntegral_endChart_puncture_rec
    hu.continuousOn (fun q ↦ (hHs q).continuous) hγ₀ hγ₁ hγ q).const_mul q.endSign
  have hR := tendsto_setIntegral_truncation
    (hω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm hK hKH hH hHs hu.continuousOn)
  convert ((hA.add hh).sub hR).congr' ((eventually_ge_atTop (max T₀ 2)).mono fun R hR ↦
    (hω.integral_floerEnergyDensity_truncation_of_eq_smul_endAngularForm hK hKH hH hHs
      (hu.of_le (by simp)) hR).symm) using 2
  rw [SphericalCapClass.pairOfPantsGlue_def, ← SphericalCapClass.area_sub_area ha h,
    SphericalCapClass.action_eq_neg_area_add, SphericalCapClass.action_eq_neg_area_add,
    SphericalCapClass.action_eq_neg_area_add, Puncture.sum_univ]
  simp only [Puncture.endSign_zero, Puncture.endSign_one, Puncture.endSign_inf]
  ring

/-- **A pair of pants whose ends converge in `C¹` to contractible loops has finite energy**, if its
energy density is nonnegative, as for a solution of the Floer equation of an almost complex
structure tamed by `σ` (`TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`). The hypotheses are those
of `tendsto_setIntegral_truncation_floerEnergyDensity_of_hasLoopLimit`. -/
theorem integrableOn_floerEnergyDensity_of_hasLoopLimit
    (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hnn : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {g₀ g₁ g : ℝ → M} (hg₀ : HasLoopLimit I (u ∘ endChart .zero) g₀)
    (hg₁ : HasLoopLimit I (u ∘ endChart .one) g₁)
    (hg : HasLoopLimit I (fun z ↦ u (endChart .inf (-z.1, z.2))) g)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) :
    IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal := by
  have hcov : AECover (volume.restrict thricePuncturedSphereReal) atTop
      fun R : ℝ ↦ Complex.equivRealProdCLM.symm ⁻¹' truncation R := by
    refine aecover_restrict_of_ae_imp isOpen_thricePuncturedSphereReal.measurableSet
      (ae_of_all _ fun z hz ↦ ?_) fun R ↦ (isCompact_preimage_truncation R).measurableSet
    rw [← iUnion_preimage_exchangeTruncation 0] at hz
    obtain ⟨R₀, hR₀⟩ := mem_iUnion.1 hz
    rw [exchangeTruncation_zero] at hR₀
    exact (eventually_ge_atTop R₀).mono fun R hR ↦ truncation_mono hR hR₀
  have hX (v : ℂ) : ContinuousOn (fun p : (ℝ × ℝ) × M ↦ (⟨p.2, ω.hamiltonianVectorField
      (fun x ↦ K (Complex.equivRealProdCLM.symm p.1) x v) p.2⟩ : TangentBundle I M))
      (thricePuncturedSphereReal ×ˢ univ) := fun p hp ↦
    (hω.contMDiffAt_hamiltonianVectorField_uncurry (n := 0) (by simp)
      (by simpa using hK p.1 hp.1 p.2 v)).continuousAt.continuousWithinAt
  have hc := ω.continuousOn_floerEnergyDensity
    (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    isOpen_thricePuncturedSphereReal (hu.of_le (by simp)) (hX 1) (hX Complex.I)
  obtain ⟨D₀⟩ := RawCap.nonempty_iff.2 (exists_isSmoothBasedCap_iff.1 hc₀).1
  obtain ⟨D₁⟩ := RawCap.nonempty_iff.2 (exists_isSmoothBasedCap_iff.1 hc₁).1
  obtain ⟨D⟩ := RawCap.nonempty_iff.2 (exists_isSmoothBasedCap_iff.1 h).1
  have hlim := hω.tendsto_setIntegral_truncation_floerEnergyDensity_of_hasLoopLimit hK hKH hH hHs hu
    hγ₀ hγ₁ hγ hg₀ hg₁ hg ha₀ ha₁ ha hc₀ hc₁ h (c := 0) (.mk a 0 D₀) (.mk a 0 D₁)
    (.mk a 0 D)
  have hres (R : ℝ) := Measure.restrict_restrict_of_subset (μ := (volume : Measure (ℝ × ℝ)))
    (preimage_truncation_subset_thricePuncturedSphereReal R)
  refine hcov.integrable_of_integral_tendsto_of_nonneg_ae _ (fun R ↦ ?_)
    ((ae_restrict_iff' isOpen_thricePuncturedSphereReal.measurableSet).2 (ae_of_all _ hnn))
    (by simpa only [hres] using hlim)
  rw [IntegrableOn, hres]
  exact (hc.mono (preimage_truncation_subset_thricePuncturedSphereReal R)).integrableOn_compact
    (isCompact_preimage_truncation R)

/-- **The energy identity of a pair of pants whose ends converge in `C¹`.** Let `σ` be a closed
nondegenerate two-form on a closed manifold `M`, let `K` be a `C¹` perturbation which is
`H_q(t) dt` beyond the height `T₀` on every end `q`, for `C¹` Hamiltonians `H_q` of period one, and
let `u` be smooth on `S` with finite energy. If the loops of `u` along the ends converge in `C¹` to
the loops `γ₀`, `γ₁` and `γ` with smooth caps, then for all cap classes `κ₀`, `κ₁` and `κ` of these
loops the energy of `u` is `A(κ₀) + A(κ₁) - A(κ)`, plus the area of the class by which the cap
class glued from `κ₀` and `κ₁` along `u` differs from `κ`, minus the integrated curvature of `K`.
The output end is read with its height reversed. -/
theorem integral_floerEnergyDensity_eq_action_add_action_sub_action_of_hasLoopLimit
    (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {g₀ g₁ g : ℝ → M} (hg₀ : HasLoopLimit I (u ∘ endChart .zero) g₀)
    (hg₁ : HasLoopLimit I (u ∘ endChart .one) g₁)
    (hg : HasLoopLimit I (fun z ↦ u (endChart .inf (-z.1, z.2))) g)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pairOfPantsGlue hu.continuousOn hγ₀ hγ₁ hγ κ₀ κ₁ -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  exact tendsto_nhds_unique (tendsto_setIntegral_truncation hE)
    (hω.tendsto_setIntegral_truncation_floerEnergyDensity_of_hasLoopLimit hK hKH hH hHs hu hγ₀ hγ₁
      hγ hg₀ hg₁ hg ha₀ ha₁ ha hc₀ hc₁ h κ₀ κ₁ κ)

end TauCeti.SmoothTwoForm.IsNondegenerate
