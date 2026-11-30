/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedAction.Area
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Manifold

/-!
# Asymptotic energy identity and capped-action limits for a Floer pair of pants in a manifold

This module combines the finite-height capped-action convergence from
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedAction.Area` with the asymptotic
energy identity from `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Manifold` when `u` is
`C²` on `S = ℂ ∖ {0, 1}` and input caps `D₀`, `D₁` (`TauCeti.IsLoopCylinder` from a common
centre with shared seam) of the height-`0` input loops are given:

* The caps `D₀`, `D₁` induce null-homotopic end loops on all three ends
  (`TauCeti.Floer.forall_exists_nullhomotopic_endChart_of_isLoopCylinder`), which allows relaxing
  the isolation or nondegeneracy hypothesis from all `1`-periodic orbits to
  `TauCeti.contractiblePeriodicSolutions` (isolation or nondegeneracy within that contractible
  sector is still needed for end convergence).
* Along the asymptotic contractible orbits `y_q`, the energy identity holds and the **signed sum of
  truncated capped actions at height `R`**,
  `A_{H_0}(ℓ_{0,R}, D₀^R) + A_{H_1}(ℓ_{1,R}, D₁^R) - A_{H_∞}(ℓ_{∞,R}, D_∞^R)`
  (where `D_∞^R` is the output cap glued from `D₀`, `D₁`, and `u` over `S_R`), converges as `R → ∞`
  to `∫_S u^*ω + ∑ q, ±∫₀¹ H_q(t, y_q(t)) dt` rather than describing individual end actions or
  caps of the limiting orbits `y_q`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995).
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

open Set Filter Topology MeasureTheory Function TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ⊤ M]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Set M} {u : ℝ × ℝ → M} {e : M → F}

section Compact

variable (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
  (he : ContMDiff I 𝓘(ℝ, F) 1 e) (hB : IsCompact B) (he_inj : InjOn e B)
  (hde : ∀ p ∈ B, Injective (mvfderiv I e p))
  (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u thricePuncturedSphereReal)
  (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B)
  (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
  (hJc : ∀ q, ∃ b c, 0 < c ∧ ∀ z ∈ Ioi b ×ˢ Icc 0 1, ∀ v,
    c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
      hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z) v))
  (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
  (hC : ∀ q, ∃ b C, ∀ z ∈ Ioi b ×ˢ Icc 0 1,
    ‖fderiv ℝ (e ∘ u ∘ positiveEndChart q) z‖ ≤ C)
  (hfloer : ∀ z ∈ thricePuncturedSphereReal,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
  (he₀ : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z)

include hω hH he hB he_inj hde hu huB J hJc hA hC hfloer he₀

/-- **Energy identity and signed-sum capped-action convergence at isolated contractible orbits.**
Input caps `D₀`, `D₁` (`IsLoopCylinder` from a common centre with shared seam) make all three end
loops null-homotopic, so isolation is needed only in `contractiblePeriodicSolutions`; convergence
concerns the signed sum of truncated capped actions at height `R` with the glued output cap
`D_∞^R`. -/
theorem
    exists_integral_and_tendsto_signedSum_cappedLoopAction_pairOfPants_of_isolated_clusterPt
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hiso : ∀ q,
      ∃ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) ∧
      (∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop) ∧
      ∀ᶠ p in 𝓝 (y 0),
        ∀ y' ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          (∀ t, y' t ∈ B) →
          (∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (u (endChart q (q.endSign * τ n, t))))
              (e ∘ y') atTop) → y' 0 = p → y' = y)
    {D₀ D₁ : ℝ × ℝ → M} {x : M}
    (hD₀ : IsLoopCylinder I D₀ (fun _ ↦ x) fun t ↦ u (endChart Puncture.zero (0, t)))
    (hD₁ : IsLoopCylinder I D₁ (fun _ ↦ x) fun t ↦ u (endChart Puncture.one (0, t)))
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0)) :
    ∃ y : Puncture → ℝ → M,
      (∀ q, y q ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 ∧
        (∀ t, y q t ∈ B) ∧
        TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y q) atTop ∧
        (∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y q t))) ∧
        Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * s, t))))
          atTop (𝓝 (∫ t in (0 : ℝ)..1, H q t (y q t)))) ∧
      (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
        (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          (∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (y q t)) -
          ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z)) ∧
      Tendsto (fun R : ℝ ↦
          cappedLoopAction ω.val (H Puncture.zero) (fun t ↦ u (endChart Puncture.zero (R, t)))
              (rectangleTrans D₀ (u ∘ endAnnulusChart Puncture.zero 0 R)) +
            cappedLoopAction ω.val (H Puncture.one) (fun t ↦ u (endChart Puncture.one (R, t)))
              (rectangleTrans D₁ (u ∘ endAnnulusChart Puncture.one 0 R)) -
            cappedLoopAction ω.val (H Puncture.inf) (fun t ↦ u (endChart Puncture.inf (-R, t)))
              (rectangleTrans (pairOfPantsGluedDisc D₀ D₁ u)
                (u ∘ endAnnulusChart Puncture.inf 0 R))) atTop
        (𝓝 ((∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u z)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
            ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (y q t))) := by
  have hnull := forall_exists_nullhomotopic_endChart_of_isLoopCylinder hu hD₀ hD₁ h₀₁ h₁₀
  obtain ⟨y, hy, _, hid⟩ :=
    exists_integral_floerEnergyDensity_pairOfPants_of_nullhomotopic_of_isolated_clusterPt
      hω hH he hB he_inj hde (hu.of_le one_le_two) huB J hJc hA hC hfloer he₀ hHs hiso hnull
  exact ⟨y, hy, hid,
    ω.tendsto_signedSum_cappedLoopAction_endChart_of_tendsto H
      (hu.of_le one_le_two) (hD₀.contMDiff.of_le one_le_two) (hD₁.contMDiff.of_le one_le_two)
      h₀₁ h₁₀ hD₀.apply_one hD₁.apply_one hA fun q ↦ (hy q).2.2.2.2⟩

/-- **Energy identity and signed-sum capped-action convergence at nondegenerate contractible
orbits.** Corollary for `C²` `H_q` on a Hausdorff boundaryless manifold: input caps `D₀`, `D₁`
supply null-homotopy so nondegeneracy is needed only in `contractiblePeriodicSolutions` to get
convergence, and the limit concerns the signed sum of truncated capped actions at height `R` (two
input actions minus the glued output action `D_∞^R`) rather than individual limiting-orbit
actions. -/
theorem exists_integral_and_tendsto_signedSum_cappedLoopAction_pairOfPantsPerturbation_of_isCompact
    [T2Space M] [BoundarylessManifold I M]
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (H q)))
    (hnd : ∀ q,
      ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {D₀ D₁ : ℝ × ℝ → M} {x : M}
    (hD₀ : IsLoopCylinder I D₀ (fun _ ↦ x) fun t ↦ u (endChart Puncture.zero (0, t)))
    (hD₁ : IsLoopCylinder I D₁ (fun _ ↦ x) fun t ↦ u (endChart Puncture.one (0, t)))
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0)) :
    ∃ y : Puncture → ℝ → M,
      (∀ q, y q ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 ∧
        (∀ t, y q t ∈ B) ∧
        TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y q) atTop ∧
        (∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y q t))) ∧
        Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * s, t))))
          atTop (𝓝 (∫ t in (0 : ℝ)..1, H q t (y q t)))) ∧
      (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
        (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          (∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (y q t)) -
          ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z)) ∧
      Tendsto (fun R : ℝ ↦
          cappedLoopAction ω.val (H Puncture.zero) (fun t ↦ u (endChart Puncture.zero (R, t)))
              (rectangleTrans D₀ (u ∘ endAnnulusChart Puncture.zero 0 R)) +
            cappedLoopAction ω.val (H Puncture.one) (fun t ↦ u (endChart Puncture.one (R, t)))
              (rectangleTrans D₁ (u ∘ endAnnulusChart Puncture.one 0 R)) -
            cappedLoopAction ω.val (H Puncture.inf) (fun t ↦ u (endChart Puncture.inf (-R, t)))
              (rectangleTrans (pairOfPantsGluedDisc D₀ D₁ u)
                (u ∘ endAnnulusChart Puncture.inf 0 R))) atTop
        (𝓝 ((∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u z)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
            ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (y q t))) := by
  have hnull := forall_exists_nullhomotopic_endChart_of_isLoopCylinder hu hD₀ hD₁ h₀₁ h₁₀
  obtain ⟨y, hy, _, hid⟩ :=
    exists_integral_floerEnergyDensity_pairOfPantsPerturbation_of_isCompact_of_nullhomotopic
      hω hH he hB he_inj hde (hu.of_le one_le_two) huB J hJc hA hC hfloer he₀ hHs hnd hnull
  exact ⟨y, hy, hid,
    ω.tendsto_signedSum_cappedLoopAction_endChart_of_tendsto H
      (hu.of_le one_le_two) (hD₀.contMDiff.of_le one_le_two) (hD₁.contMDiff.of_le one_le_two)
      h₀₁ h₁₀ hD₀.apply_one hD₁.apply_one hA fun q ↦ (hy q).2.2.2.2⟩

end Compact

/-- Closed-manifold specialization of
`exists_integral_and_tendsto_signedSum_cappedLoopAction_pairOfPantsPerturbation_of_isCompact`:
input caps `D₀`, `D₁` supply null-homotopy, nondegeneracy in `contractiblePeriodicSolutions` gives
convergence, and the signed sum of truncated capped actions at height `R` (two input actions minus
the glued output action `D_∞^R`) converges as `R → ∞` to
`∫_S u^*ω + ∑ q, ±∫₀¹ H_q(t, y_q(t)) dt`. -/
theorem exists_integral_and_tendsto_signedSum_cappedLoopAction_pairOfPantsPerturbation
    [CompactSpace M] [T2Space M] [BoundarylessManifold I M] (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u thricePuncturedSphereReal)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJc : ∀ q, ∃ b c, 0 < c ∧ ∀ z ∈ Ioi b ×ˢ Icc 0 1, ∀ v,
      c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
        hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z) v))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (he₀ : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hC : ∀ q, ∃ b C, ∀ z ∈ Ioi b ×ˢ Icc 0 1, ‖fderiv ℝ (e ∘ u ∘ positiveEndChart q) z‖ ≤ C)
    (hnd : ∀ q,
      ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {D₀ D₁ : ℝ × ℝ → M} {x : M}
    (hD₀ : IsLoopCylinder I D₀ (fun _ ↦ x) fun t ↦ u (endChart Puncture.zero (0, t)))
    (hD₁ : IsLoopCylinder I D₁ (fun _ ↦ x) fun t ↦ u (endChart Puncture.one (0, t)))
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0)) :
    ∃ y : Puncture → ℝ → M,
      (∀ q, y q ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 ∧
        TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y q) atTop ∧
        (∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y q t))) ∧
        Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * s, t))))
          atTop (𝓝 (∫ t in (0 : ℝ)..1, H q t (y q t)))) ∧
      (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z =
        (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          (∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (y q t)) -
          ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            z (u z)) ∧
      Tendsto (fun R : ℝ ↦
          cappedLoopAction ω.val (H Puncture.zero) (fun t ↦ u (endChart Puncture.zero (R, t)))
              (rectangleTrans D₀ (u ∘ endAnnulusChart Puncture.zero 0 R)) +
            cappedLoopAction ω.val (H Puncture.one) (fun t ↦ u (endChart Puncture.one (R, t)))
              (rectangleTrans D₁ (u ∘ endAnnulusChart Puncture.one 0 R)) -
            cappedLoopAction ω.val (H Puncture.inf) (fun t ↦ u (endChart Puncture.inf (-R, t)))
              (rectangleTrans (pairOfPantsGluedDisc D₀ D₁ u)
                (u ∘ endAnnulusChart Puncture.inf 0 R))) atTop
        (𝓝 ((∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u z)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
            ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (y q t))) :=
  let ⟨y, hy, hid, hcap⟩ :=
    exists_integral_and_tendsto_signedSum_cappedLoopAction_pairOfPantsPerturbation_of_isCompact
      hω hH he isCompact_univ he_inj.injOn (fun p _ ↦ hde p) hu (fun _ _ ↦ mem_univ _) J hJc hA
      hC hfloer he₀ hHs (fun q y hy _ ↦ hnd q y hy) hD₀ hD₁ h₀₁ h₁₀
  ⟨y, fun q ↦ ⟨(hy q).1, (hy q).2.2⟩, hid, hcap⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
