/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical

/-!
# The energy identity on truncated pairs of pants for perturbations with cylindrical ends

Let `K` be a `C¹` perturbation on the pair of pants `S = ℂ ∖ {0, 1}`, with values in the functions
on a manifold `M` with a nondegenerate two-form `ω`, which is `H_q(t) dt` beyond the height `T₀` on
every end `q`. It differs from the pair-of-pants perturbation of the `H_q` only over the truncation
`S_R`, `R ≥ max T₀ 2`, and changing a perturbation over a compact part of `S` does not change the
energy plus the integrated curvature. So the energy identity over `S_R` for the pair-of-pants
perturbation (`IsNondegenerate.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation`)
holds for `K`:

`∫_{S_R} E = ∫_{S_R} u^*ω + ∑_q ±∫₀¹ H_q(t, u(φ_q(±R, t))) dt - ∫_{S_R} R_K(u)`.

The densities are integrable over `S_R` automatically. Passing to the limit `R → ∞` in this
identity, unlike in the identity over `S`, does not need the symplectic area density `u^*ω` to be
integrable over `S`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_pairOfPantsPerturbation`: over
  `S_R`, the energy plus the integrated curvature is the same for `K` and for the pair-of-pants
  perturbation.
* `integral_floerEnergyDensity_truncation_of_eq_smul_endAngularForm`: the energy identity over
  `S_R`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity for Hamiltonian perturbations on punctured surfaces.
-/

public section

open Set Real Function MeasureTheory Manifold TauCeti.ThricePuncturedSphere

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ R : ℝ} {u : ℝ × ℝ → M}

/-- **The energy plus the integrated curvature over a truncation only depends on the end
Hamiltonians.** Let `K` be a `C¹` perturbation which is `H_q(t) dt` beyond the height `T₀` on every
end `q`, and `u` a map which is `C¹` on `S`. For `R ≥ max T₀ 2` the energy of `u` over the
truncation `S_R` plus the integrated curvature of `K` is that for the pair-of-pants perturbation of
the `H_q`. -/
theorem setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_pairOfPantsPerturbation
    (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (hR : max T₀ 2 ≤ R) :
    (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) +
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) =
    (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z) +
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z) := by
  have hT := isCompact_preimage_truncation R
  have hTS := preimage_truncation_subset_thricePuncturedSphereReal R
  have hKv (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) :=
    fun p hp ↦ (hK p.1 hp.1 p.2 v).contMDiffWithinAt
  have hPv (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) :=
    fun p hp ↦ (contMDiffAt_uncurry_pairOfPantsPerturbation (n := 1) hH hHs hp.1 p.2
      v).contMDiffWithinAt
  have hRK := (hω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm hK hKH hH hHs
    hu.continuousOn).mono_set hTS
  have hRP := (ω.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation hH hHs
    hu.continuousOn).mono_set hTS
  -- Off `S_R`, `K` is the pair-of-pants perturbation.
  have heq (v : ℂ) : EqOn (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal \ Complex.equivRealProdCLM.symm ⁻¹' truncation R) :=
    fun z hz ↦ funext fun x ↦ by
      simp only [eq_pairOfPantsPerturbation_of_notMem_truncation hKH hR hz.1 hz.2]
  exact hω.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn
    isOpen_thricePuncturedSphereReal hu (hKv 1) (hKv Complex.I) (hPv 1) (hPv Complex.I) hT hTS
    (heq 1) (heq Complex.I)
    (hω.integrableOn_floerEnergyDensity isOpen_thricePuncturedSphereReal hu (hKv 1)
      (hKv Complex.I) hT hTS hRK) hRK
    (hω.integrableOn_floerEnergyDensity isOpen_thricePuncturedSphereReal hu (hPv 1)
      (hPv Complex.I) hT hTS hRP) hRP

/-- **The energy identity on a truncated pair of pants, for perturbations with cylindrical ends.**
Let `K` be a `C¹` perturbation which is `H_q(t) dt` beyond the height `T₀` on every end `q`, for
period-one `C¹` Hamiltonians `H_q`, and `u` a map which is `C¹` on `S`. For `R ≥ max T₀ 2` the Floer
energy of `u` over the truncation `S_R` is its symplectic area, plus the signed sum over the three
ends of the integrals of `H_q(t)` along the circles at height `R`, minus the integrated
curvature. -/
theorem integral_floerEnergyDensity_truncation_of_eq_smul_endAngularForm (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (hR : max T₀ 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.val (u z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) +
        (∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * R, t)))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hR₂ : 2 ≤ R := (le_max_right _ _).trans hR
  have hcmp := hω.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_pairOfPantsPerturbation
    hK hKH hH hHs hu hR
  rw [hω.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation hH hHs
      isOpen_thricePuncturedSphereReal (preimage_truncation_subset_thricePuncturedSphereReal R) hu
      (by linarith), smoothTransition.one_of_one_le (by linarith), one_mul] at hcmp
  simp only [eval₂_mfderiv_stdComplexLine ω] at hcmp
  simp only [endChart_mk]
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
