/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds.Truncation
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Separation.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Energy bounds and asymptotic loops on spheres with moving input ends

Uniform energy bounds over the family of four-punctured spheres with moving inputs are needed to
count the curves comparing the two products in the associativity proof.

Assume the input and output Hamiltonians are jointly `C¹` in time and the target point and are
period one in time. The finite-truncation identity in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds.Truncation` expresses the
energy on `Σ_R` as the area plus the boundary Hamiltonian terms minus the integrated curvature.
Assume the input scales are nonzero and the discs of radii `‖a i‖ / 2` about the centers `c i`
are pairwise disjoint and contained in the disc of radius `2 exp (2π)` about zero. If the
absolute values of the period-one Hamiltonians are bounded by `B i` and `Bout`, the integrated
curvature has absolute value at most `∑ i, B i + Bout`, uniformly in the radius and configuration.

Over the whole sphere minus its punctures, the plane minus the centers `c i`, the identity holds at
the asymptotic loops. If `u` is `C¹` there with integrable energy and area densities, and its loops
along the circles of the input end `i` and of the output end converge pointwise to loops `x i` and
`xout` as `R → ∞`, then

`∫ E = ∫ u^*ω + (∑ i, ∫₀¹ H_i(t, x_i(t)) dt - ∫₀¹ Hout(t, xout(t)) dt) - ∫ R_K(u)`.

The truncations exhaust the sphere minus its punctures
(`TauCeti.ThricePuncturedSphere.iUnion_puncturedSphereTruncation`), so the three integrals over
`Σ_R` converge to the integrals over the whole sphere, the curvature being integrable there by its
bound on the plane, and the Hamiltonian terms converge by dominated convergence. The resulting
energy bound and lower bound on the topological energy of a Floer solution are again uniform in the
configuration of the input ends.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le`:
  the resulting energy bound, uniform in `R` and in the configuration.
* `IsNondegenerate.neg_sum_add_le_integral_add_of_puncturedSpherePerturbation_truncation`: for a
  solution of the Floer equation with tame almost complex structures, the area plus the Hamiltonian
  boundary terms is at least `-(∑ i, B i + Bout)`.
* `IsNondegenerate.setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le`: for such a
  solution, the energy over any part of `Σ_R` is at most the topological energy on `Σ_R` plus
  `∑ i, B i + Bout`; this is the energy bound that compactness of the family consumes.
* `IsNondegenerate.integrableOn_and_setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le`:
  the form used by compactness, for a solution `C¹` off the centers with topological energy on
  `Σ_R` at most `A`: over any part of `Σ_R` the density is integrable with energy at most
  `A + (∑ i, B i + Bout)`.
* `integrableOn_hamiltonianCurvature_puncturedSpherePerturbation`: for bounded Hamiltonians, the
  curvature is integrable over the whole sphere minus its punctures along any map continuous there.
* `IsNondegenerate.integral_floerEnergyDensity_puncturedSpherePerturbation`: the energy identity on
  the whole sphere minus its punctures, with the Hamiltonian terms at the asymptotic loops.
* `IsNondegenerate.integrableOn_floerEnergyDensity_puncturedSpherePerturbation`: a nonnegative
  energy density, such as that of a Floer solution for tame structures, is integrable over the
  sphere minus its punctures as soon as the area density is, with no assumption on the ends.
* `IsNondegenerate.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_sub_le` and
  `IsNondegenerate.neg_sum_add_le_integral_add_of_puncturedSpherePerturbation`: the resulting
  energy bound, and the lower bound on the topological energy of a Floer solution, which needs no
  finite-energy hypothesis.

In the namespace `TauCeti.SymplecticForm`, for a symplectic vector space target:

* `abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le`: the energy
  bound on `Σ_R`, uniform in `R` and in the configuration.
* `setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le`: for a solution of the Floer
  equation with tame almost complex structures, the energy over any part of `Σ_R` is at most the
  area plus the Hamiltonian boundary terms plus `∑ i, B i + Bout`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy estimate for operations on punctured spheres.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), Sections 8–10, on
  families of punctured surfaces with cylindrical ends and consistent perturbation data over them.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity for Hamiltonian perturbations on punctured surfaces.
-/

public section

open Set Real Function MeasureTheory Filter Manifold TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti.ThricePuncturedSphere

variable {ι : Type*} {c a : ι → ℂ}

/-- Scaling the radii `‖a i‖ / 2` by `exp (-2π)` preserves the upper bounds on the sum of two
radii and on the distance of each center from zero plus its radius. -/
private theorem separation_norm_mul_exp_neg_two_pi_div_two
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) :
    (Pairwise fun i j =>
      ‖a i‖ * Real.exp (-(2 * π)) / 2 + ‖a j‖ * Real.exp (-(2 * π)) / 2 ≤ ‖c i - c j‖) ∧
      ∀ i, ‖c i‖ + ‖a i‖ * Real.exp (-(2 * π)) / 2 ≤ 2 * Real.exp (2 * π) := by
  have hr (i : ι) : ‖a i‖ * Real.exp (-(2 * π)) ≤ ‖a i‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [pi_pos]))
  exact ⟨fun i j hij ↦ by linarith [hr i, hr j, hsep hij], fun i ↦ by linarith [hr i, hout i]⟩

/-- The truncations `Σ_R` of a sphere with moving input ends, read in real coordinates, exhaust the
sphere minus its punctures: the points of the plane other than the centers of the input ends. -/
private theorem iUnion_preimage_puncturedSphereTruncation [Finite ι] (ha : ∀ i, a i ≠ 0) :
    ⋃ R : ℝ, Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R =
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  rw [← preimage_iUnion, iUnion_puncturedSphereTruncation ha, preimage_ofPred_eq]

end TauCeti.ThricePuncturedSphere

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}

/-- **The energy bound on the truncated sphere with moving input ends, for a manifold target.**
Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_puncturedSpherePerturbation_truncation`,
if the Hamiltonians are bounded, `|H i| ≤ B i` and `|Hout| ≤ Bout`, then the Floer energy over the
truncation `Σ_R` differs from the symplectic area plus the Hamiltonian boundary terms by at most
`∑ i, B i + Bout`, uniformly in `R` and in the configuration of the input ends. -/
theorem
    IsNondegenerate.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M} {R : ℝ}
    {V : Set (ℝ × ℝ)} (hVo : IsOpen V)
    (hTV : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ V)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u V) (hR : 1 ≤ R) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
        ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        smoothTransition (R - 1) * ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u (Complex.equivRealProdCLM
            (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u (Complex.equivRealProdCLM
            (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))))| ≤ ∑ i, B i + Bout := by
  have hsub (x y z : ℝ) : x + y - z - x - y = -z := by ring
  rw [hω.integral_floerEnergyDensity_puncturedSpherePerturbation_truncation hH hHs hHout hHouts ha
    hsep hout hVo hTV hu hR, hsub, abs_neg]
  -- The supports of the input end data lie in the discs `‖w - c i‖ < ‖a i‖ / 2`.
  obtain ⟨hsep', hout'⟩ := separation_norm_mul_exp_neg_two_pi_div_two hsep hout
  exact ω.abs_setIntegral_hamiltonianCurvature_puncturedSpherePerturbation_le hH hHs hHout hHouts ha
    hsep' hout' hB hBout u _


/-- **The topological energy of a solution on a sphere with moving input ends is bounded below,
for a manifold target.** Let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on the truncation
`Σ_R` for almost complex structures `J z` on the tangent spaces `T_{u(z)} M` tamed by the two-form,
under the hypotheses of
`IsNondegenerate.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le`.
Since its energy is nonnegative, its symplectic area over `Σ_R` plus the Hamiltonian terms of the
boundary circles is at least `-(∑ i, B i + Bout)`, whatever the configuration of the input ends. -/
theorem IsNondegenerate.neg_sum_add_le_integral_add_of_puncturedSpherePerturbation_truncation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M} {R : ℝ}
    {V : Set (ℝ × ℝ)} (hVo : IsOpen V)
    (hTV : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ V)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u V) (hR : 1 ≤ R)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    -(∑ i, B i + Bout) ≤
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        smoothTransition (R - 1) * ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u (Complex.equivRealProdCLM
            (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u (Complex.equivRealProdCLM
            (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) := by
  have hT : IsCompact (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :=
    isCompact_preimage_puncturedSphereTruncation c a R
  have hE := setIntegral_nonneg (μ := volume) hT.isClosed.measurableSet fun z hz ↦
    floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have h := (abs_le.1
    (hω.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le hH hHs hHout
      hHouts ha hsep hout hB hBout hVo hTV hu hR)).2
  linarith

/-- **The energy of a solution over part of the truncated sphere with moving input ends is
bounded by its topological energy, for a manifold target.** Let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` on the truncation `Σ_R` for almost complex structures `J z` on the tangent
spaces `T_{u(z)} M` tamed by the two-form, under the hypotheses of
`IsNondegenerate.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le`.
Then the Floer energy of `u` over every subset `S ⊆ Σ_R` is at most its symplectic area over
`Σ_R` plus the Hamiltonian terms of the boundary circles, plus `∑ i, B i + Bout`, whatever the
configuration of the input ends. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M} {R : ℝ}
    {V : Set (ℝ × ℝ)} (hVo : IsOpen V)
    (hTV : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ V)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u V) (hR : 1 ≤ R)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap)
    {S : Set (ℝ × ℝ)}
    (hST : S ⊆ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :
    ∫ z in S, ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        smoothTransition (R - 1) * ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u (Complex.equivRealProdCLM
            (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u (Complex.equivRealProdCLM
            (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) + (∑ i, B i + Bout) := by
  have hT : IsCompact (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :=
    isCompact_preimage_puncturedSphereTruncation c a R
  -- The energy density is nonnegative on `Σ_R`, so the energy over `S` is at most that over `Σ_R`.
  have hmono := setIntegral_mono_set
    (hω.integrableOn_floerEnergyDensity_puncturedSpherePerturbation_truncation hH hHs hHout hHouts
      hVo hTV hu)
    (ae_restrict_of_forall_mem hT.isClosed.measurableSet fun z hz ↦
      floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz))
    (Eventually.of_forall hST)
  have h := (abs_le.1
    (hω.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le hH hHs hHout
      hHouts ha hsep hout hB hBout hVo hTV hu hR)).2
  linarith

/-- **A solution of bounded topological energy has bounded energy over every part of the truncated
sphere with moving input ends, for a manifold target.** Let `u` be `C¹` off the centers of the
input ends and solve the Floer equation on the truncation `Σ_R`, `R ≥ 1`, for almost complex
structures tamed by the two-form, under the hypotheses of
`IsNondegenerate.setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le`, with symplectic
area over `Σ_R` plus the Hamiltonian terms of the boundary circles at most `A`. Then over every
subset `S ⊆ Σ_R` the energy density is integrable and the energy is at most
`A + (∑ i, B i + Bout)`. -/
theorem
    IsNondegenerate.integrableOn_and_setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M} {R : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hR : 1 ≤ R) {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap)
    {A : ℝ}
    (hA : (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        smoothTransition (R - 1) * ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u (Complex.equivRealProdCLM
            (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u (Complex.equivRealProdCLM
            (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) ≤ A)
    {S : Set (ℝ × ℝ)}
    (hST : S ⊆ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :
    IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u) S ∧
    ∫ z in S, ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤ A + (∑ i, B i + Bout) := by
  -- The sphere minus the centers is an open set containing `Σ_R`.
  have hVo := isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous (c := c)
  have hTV : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := fun z hz i ↦
    ne_of_mem_puncturedSphereTruncation (ha i) hz
  exact ⟨(hω.integrableOn_floerEnergyDensity_puncturedSpherePerturbation_truncation hH hHs hHout
      hHouts hVo hTV hu).mono_set hST,
    (hω.setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le hH hHs hHout hHouts ha hsep
      hout hB hBout hVo hTV hu hR hJ hfloer hST).trans (add_le_add hA le_rfl)⟩

omit [FiniteDimensional ℝ E] in
/-- **The curvature is integrable over the whole sphere with moving input ends.** For bounded
period-one `C¹` Hamiltonians `H i` and `Hout` on a manifold, nonzero scales, and discs
`‖w - c i‖ < ‖a i‖ / 2` pairwise disjoint and in the disc `‖w‖ ≤ 2 exp (2π)`, the curvature of the
datum `puncturedSpherePerturbation c a H Hout` is integrable over the sphere minus its punctures,
the points of the plane other than the centers `c i`, along every map `u` continuous there. -/
theorem integrableOn_hamiltonianCurvature_puncturedSpherePerturbation (ω : SmoothTwoForm I M)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M}
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) z (u z))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  set T : ℝ → Set (ℝ × ℝ) :=
    fun R ↦ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R
  have hmono : Monotone T := fun _ _ h ↦ preimage_mono (puncturedSphereTruncation_mono h)
  -- The truncations at integer cutoffs already exhaust the sphere minus its punctures.
  have hTn : ⋃ n : ℕ, T n = {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
    rw [← iUnion_preimage_puncturedSphereTruncation ha]
    exact hmono.iUnion_comp_tendsto_atTop tendsto_natCast_atTop_atTop
  refine ⟨hTn ▸ aestronglyMeasurable_iUnion_iff.2 fun n ↦
    (ω.integrableOn_hamiltonianCurvature_puncturedSpherePerturbation_truncation hH hHs hHout
      hHouts ha hsep hout (hu.mono fun _ hz i ↦
        ne_of_mem_puncturedSphereTruncation (ha i) hz)).aestronglyMeasurable, ?_⟩
  obtain ⟨hsep', hout'⟩ := separation_norm_mul_exp_neg_two_pi_div_two hsep hout
  refine ((setLIntegral_le_lintegral _ _).trans
    (ω.lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_le hH hHs hHout hHouts ha
      hsep' hout' hB hBout u)).trans_lt ?_
  simp [ENNReal.sum_lt_top]

omit [IsManifold I ⊤ M] [FiniteDimensional ℝ E] in
/-- The Hamiltonian terms of the energy identity on the truncation `Σ_R`, along the boundary
circles of the ends, converge to the Hamiltonian terms at the asymptotic loops as `R → ∞`, by
dominated convergence. -/
private theorem tendsto_smoothTransition_mul_sum_sub_intervalIntegral
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i)))
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M}
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {x : ι → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) :
    Tendsto (fun R : ℝ ↦ smoothTransition (R - 1) *
      ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u (Complex.equivRealProdCLM
        (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
        ∫ t in (0 : ℝ)..1, Hout t (u (Complex.equivRealProdCLM
          (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))))) atTop
      (𝓝 ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t))) := by
  -- For `R ≥ 1` the boundary circles lie in `Σ_R`, where `u` is continuous.
  have hTsub {R : ℝ} {w : ℂ} (hw : w ∈ puncturedSphereTruncation c a R) :
      Complex.equivRealProdCLM w ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
    fun i ↦ by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact ne_of_mem_puncturedSphereTruncation (ha i) hw
  have hin (i : ι) : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H i t (u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, H i t (x i t))) := by
    refine tendsto_intervalIntegral_comp_of_tendsto_of_norm_le (Φ := fun p ↦ H i p.1 p.2)
      (hHs i).continuous ?_ (.of_forall fun R t _ ↦ (Real.norm_eq_abs _).trans_le (hB i _ _))
      fun t _ ↦ hx i t
    filter_upwards [eventually_ge_atTop 1] with R hR
    refine hu.comp (Complex.equivRealProdCLM.continuous.comp (continuous_const.add
      (continuous_const.mul ((zero.contDiff_cylindricalEndLift 0).continuous.comp
        (by fun_prop))))).continuousOn fun t _ ↦ hTsub (R := R) ?_
    exact add_mul_cylindricalEndLift_mem_puncturedSphereTruncation hsep hout (by simpa using hR)
      (by simp)
  have hinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, Hout t (u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, Hout t (xout t))) := by
    refine tendsto_intervalIntegral_comp_of_tendsto_of_norm_le (Φ := fun p ↦ Hout p.1 p.2)
      hHouts.continuous ?_ (.of_forall fun R t _ ↦ (Real.norm_eq_abs _).trans_le (hBout _ _))
      fun t _ ↦ hxout t
    filter_upwards [eventually_ge_atTop 1] with R hR
    refine hu.comp (Complex.equivRealProdCLM.continuous.comp
      ((inf.contDiff_cylindricalEndLift 0).continuous.comp (by fun_prop))).continuousOn
      fun t _ ↦ hTsub (R := R) ?_
    exact cylindricalEndLift_inf_mem_puncturedSphereTruncation hout (by simp) (by simpa using hR)
  -- The cutoff `β(R - 1)` is `1` for `R ≥ 2`.
  have hβ : Tendsto (fun R : ℝ ↦ smoothTransition (R - 1)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 2).mono fun R hR ↦
      (smoothTransition.one_of_one_le (by linarith)).symm
  simpa only [one_mul] using hβ.mul ((tendsto_finsetSum _ fun i _ ↦ hin i).sub hinf)

/-- **The energy identity on the whole sphere with moving input ends, for a manifold target.**
Let `K` be the datum `puncturedSpherePerturbation c a H Hout` of input ends with centers `c i`,
nonzero scales `a i` and bounded period-one `C¹` Hamiltonians `H i` on a finite-dimensional
manifold with a nondegenerate two-form, and of the output end at `∞` with the bounded period-one
`C¹` Hamiltonian `Hout`, with components `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the global
coordinate `z = s + i t` of `ℂ`. Suppose the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint
and lie in the disc `‖w‖ ≤ 2 exp (2π)`. Let `u` be `C¹` on the sphere minus its punctures, the
points `z` of the plane other than the centers, with Floer energy density and symplectic area
density integrable there. Suppose the loops `t ↦ u(c i + a i φ₀(R + i t))` along the circles of the
input end `i` converge pointwise to loops `x i`, and the loops `t ↦ u(φ_∞(-R + i t))` along the
circles of the output end converge pointwise to a loop `xout`, as `R → ∞`. Then

`∫ E = ∫ u^*ω + (∑ i, ∫₀¹ H_i(t, x_i(t)) dt - ∫₀¹ Hout(t, xout(t)) dt) - ∫ R_K(u)`,

the integrals over the sphere minus its punctures, the curvature term being integrable. -/
theorem IsNondegenerate.integral_floerEnergyDensity_puncturedSpherePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {x : ι → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) -
        ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
          ω.hamiltonianCurvature
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
              Complex.I) z (u z) := by
  set S := {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
  set T : ℝ → Set (ℝ × ℝ) :=
    fun R ↦ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R
  have hTm (R : ℝ) : MeasurableSet (T R) :=
    (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet
  have hmono : Monotone T := fun _ _ h ↦ preimage_mono (puncturedSphereTruncation_mono h)
  have hTS : ⋃ R, T R = S := iUnion_preimage_puncturedSphereTruncation ha
  have hTsub (R : ℝ) : T R ⊆ S := fun _ hz i ↦ ne_of_mem_puncturedSphereTruncation (ha i) hz
  -- Integrals over the truncations converge to integrals over `S`.
  have hlim {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f S) :
      Tendsto (fun R ↦ ∫ z in T R, f z) atTop (𝓝 (∫ z in S, f z)) := by
    simpa only [hTS] using tendsto_setIntegral_of_monotone hTm hmono (hTS ▸ hf)
  -- Both sides of the identity on the truncations converge as `R → ∞`.
  refine tendsto_nhds_unique ((hlim hE).congr' ?_) (((hlim hA).add
    (tendsto_smoothTransition_mul_sum_sub_intervalIntegral hHs hHouts ha hsep hout hB hBout
      hu.continuousOn hx hxout)).sub
    (hlim (ω.integrableOn_hamiltonianCurvature_puncturedSpherePerturbation hH hHs hHout hHouts ha
      hsep hout hB hBout hu.continuousOn)))
  filter_upwards [eventually_ge_atTop 1] with R hR
  exact hω.integral_floerEnergyDensity_puncturedSpherePerturbation_truncation hH hHs hHout hHouts ha
    hsep hout (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous) (hTsub R) hu hR

/-- **The energy bound on the whole sphere with moving input ends, for a manifold target.** Under
the hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_puncturedSpherePerturbation`, the Floer
energy differs from the symplectic area plus the Hamiltonian terms at the asymptotic loops by at
most `∑ i, B i + Bout`, uniformly in the configuration of the input ends. -/
theorem IsNondegenerate.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_sub_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {x : ι → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) :
    |(∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z) -
      (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t))| ≤
      ∑ i, B i + Bout := by
  have hsub (x y z : ℝ) : x + y - z - x - y = -z := by ring
  rw [hω.integral_floerEnergyDensity_puncturedSpherePerturbation hH hHs hHout hHouts ha hsep hout
    hB hBout hu hx hxout hE hA, hsub, abs_neg]
  obtain ⟨hsep', hout'⟩ := separation_norm_mul_exp_neg_two_pi_div_two hsep hout
  exact ω.abs_setIntegral_hamiltonianCurvature_puncturedSpherePerturbation_le hH hHs hHout hHouts ha
    hsep' hout' hB hBout u _

/-- **A nonnegative energy density on a sphere with moving input ends is integrable, for a
manifold target.** Let the input ends have nonzero scales `a i`, with the discs
`‖w - c i‖ < ‖a i‖ / 2` pairwise disjoint and in the disc `‖w‖ ≤ 2 exp (2π)`, and let the
period-one `C¹` Hamiltonians be bounded, `|H i| ≤ B i` and `|Hout| ≤ Bout`. Let `u` be `C¹` on the
sphere minus its punctures, the points of the plane other than the centers `c i`, with integrable
area density and nonnegative Floer energy density there, as for a solution of the Floer equation
with tame almost complex structures. Then the energy density is integrable there: by the energy
bound on the truncations `Σ_R`
(`IsNondegenerate.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le`),
its integrals over them are at most `∫ |u^*ω| + 2 (∑ i, B i + Bout)`. No convergence of the loops
along the ends is assumed. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_puncturedSpherePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (he : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      0 ≤ ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) :
    IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  set P := {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
  set T : ℕ → Set (ℝ × ℝ) :=
    fun n ↦ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (n + 1)
  have hPo : IsOpen P := isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous
  have hTP (n : ℕ) : T n ⊆ P := fun z hz i ↦ ne_of_mem_puncturedSphereTruncation (ha i) hz
  have hTm (n : ℕ) : MeasurableSet (T n) :=
    (isCompact_preimage_puncturedSphereTruncation c a _).isClosed.measurableSet
  refine And.left (integrableOn_and_setIntegral_le_of_tendsto (l := atTop) (F := fun _ ↦ _)
    (D := (∫ z in P,
      |(SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)|) + (∑ i, B i + Bout) +
      (∑ i, B i + Bout)) (.of_forall hTm) (.of_forall fun n ↦ ?_)
    (.of_forall fun n ↦ ae_restrict_of_forall_mem (hTm n) fun z hz ↦ he z (hTP n hz))
    (Eventually.of_forall fun n ↦ ?_).frequently
    (ae_restrict_of_forall_mem hPo.measurableSet fun z hz ↦ ⟨?_, tendsto_const_nhds⟩))
  · exact hω.integrableOn_floerEnergyDensity_puncturedSpherePerturbation_truncation hH hHs hHout
      hHouts hPo (hTP n) hu
  · -- The energy over `Σ_R` is at most its area plus the Hamiltonian terms of the boundary
    -- circles, up to the bound on the curvature.
    have hR : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    have h := (abs_le.1
      (hω.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le hH hHs
        hHout hHouts ha hsep hout hB hBout hPo (hTP n) hu hR)).2
    rw [sub_sub, sub_le_iff_le_add] at h
    refine h.trans ((add_le_add le_rfl (add_le_add ?_ ?_)).trans_eq (add_comm _ _))
    · exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans (setIntegral_mono_set
        hA.abs (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall (hTP n))))
    · -- The cutoff `smoothTransition (R - 1)` lies in `[0, 1]`.
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans
        ((abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦
            (intervalIntegral.abs_integral_le_of_abs_le_const fun t _ ↦ hB i t _).trans_eq
              (by simp)))
          ((intervalIntegral.abs_integral_le_of_abs_le_const fun t _ ↦ hBout t _).trans_eq
            (by simp))))
  · -- The truncations `Σ_R`, `R ≥ 1`, exhaust the sphere minus its punctures.
    obtain ⟨R, hR⟩ := mem_iUnion.1 ((iUnion_preimage_puncturedSphereTruncation ha).superset hz)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with n hn
    exact preimage_mono (puncturedSphereTruncation_mono (by linarith)) hR

/-- **The topological energy of a solution on the whole sphere with moving input ends is bounded
below, for a manifold target.** Let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on the
sphere minus its punctures for almost complex structures `J z` on the tangent spaces `T_{u(z)} M`
tamed by the two-form, under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_puncturedSpherePerturbation` other than
the integrability of the energy density, which follows
(`IsNondegenerate.integrableOn_floerEnergyDensity_puncturedSpherePerturbation`). Since its energy
is nonnegative, its symplectic area plus the Hamiltonian terms at the asymptotic loops is at least
`-(∑ i, B i + Bout)`, whatever the configuration of the input ends. -/
theorem IsNondegenerate.neg_sum_add_le_integral_add_of_puncturedSpherePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {x : ι → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    -(∑ i, B i + Bout) ≤
      (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) := by
  have he (z) (hz) := floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have hE₀ := setIntegral_nonneg (μ := volume)
    (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).measurableSet he
  -- The energy density is nonnegative, so it is integrable.
  have hE := hω.integrableOn_floerEnergyDensity_puncturedSpherePerturbation hH hHs hHout hHouts
    ha hsep hout hB hBout hu he hA
  have h := (abs_le.1
    (hω.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_sub_le hH hHs hHout hHouts ha
      hsep hout hB hBout hu hx hxout hE hA)).2
  linarith

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}

/-- **The energy bound on the truncated sphere with moving input ends, for a symplectic vector
space target.** Let the input ends have centers `c i`, nonzero scales `a i` and period-one `C¹`
Hamiltonians `H i` with `|H i| ≤ B i`, such that the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise
disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, and let the output end have a period-one `C¹`
Hamiltonian `Hout` with `|Hout| ≤ Bout`. For a map `u` which is `C¹` on an open set containing the
truncation `Σ_R`, `R ≥ 1`, the Floer energy over `Σ_R` differs from the symplectic area
`∫ ω(∂ₛu, ∂ₜu)` plus `β(R - 1)` times the Hamiltonian terms of the boundary circles by at most
`∑ i, B i + Bout`, uniformly in `R` and in the configuration of the input ends. -/
theorem abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hR : 1 ≤ R) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
        ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z) -
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) -
        smoothTransition (R - 1) * ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u (Complex.equivRealProdCLM
            (c i + a i * Puncture.zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u (Complex.equivRealProdCLM
            (Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))))| ≤ ∑ i, B i + Bout := by
  have hω := isNondegenerate_constSmooth ω
  have h := hω.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le
    hH (fun i ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs i).contMDiff) hHout
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHouts.contMDiff) ha hsep hout hB hBout hUo hTU
    (contMDiffOn_iff_contDiffOn.2 hu) hR
  simp only [floerEnergyDensity_constSmooth, eval₂_constSmooth_mfderiv_stdComplexLine] at h
  exact h

/-- **The energy of a solution on part of the truncated sphere with moving input ends.** Under the
hypotheses of
`SymplecticForm.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le`, let
`u` solve the Floer equation `(du - X_K)^{0,1} = 0` on the truncation `Σ_R` for almost complex
structures `J z` tamed by `ω`. Then the Floer energy of `u` over any measurable `Ω ⊆ Σ_R` is at
most its topological energy on `Σ_R`, the symplectic area plus `β(R - 1)` times the Hamiltonian
terms of the boundary circles, plus `∑ i, B i + Bout`. -/
theorem setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le (ω : SymplecticForm V)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hR : 1 ≤ R) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      ω.Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        smoothTransition (R - 1) * ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u (Complex.equivRealProdCLM
            (c i + a i * Puncture.zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u (Complex.equivRealProdCLM
            (Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) +
        (∑ i, B i + Bout) := by
  have hT : MeasurableSet (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :=
    (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet
  have habs := ω.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le hH
    hHs hHout hHouts ha hsep hout hB hBout hUo hTU hu hR
  refine (setIntegral_mono_set
    (ω.integrableOn_floerEnergyDensity_puncturedSpherePerturbation_truncation hH hHs hHout hHouts
      hUo hTU hu)
    ((ae_restrict_iff' hT).2 (Eventually.of_forall fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz)))
    hΩ.eventuallySubset).trans ?_
  linarith [(abs_sub_le_iff.1 habs).1]

end TauCeti.SymplecticForm
