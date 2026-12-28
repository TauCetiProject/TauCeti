/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Contractible
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedAction
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Reversal

/-!
# The energy of a pair of pants in a weakly exact manifold

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, weakly exact in the sense
that its integral over every sphere vanishes (`TauCeti.IsWeaklyExact`), as for the symplectic form
of a symplectically aspherical manifold. Every contractible loop then has a well-defined action
`TauCeti.contractibleLoopAction`. Let `K` be a `C¹` perturbation on `S = ℂ ∖ {0, 1}` which is
`H_q(t) dt` beyond some height `T₀` on each end `q`, for period-one `C¹` Hamiltonians `H_q`: the
pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation` built from the `H_q`, or a
perturbation of it over a compact part of `S`. Let `u` be a smooth map of `S` into `M` whose loops
along the two input ends are contractible. Then the loops along the output end are contractible too
(`TauCeti.Floer.exists_isCap_comp_positiveEndChart`).

All three ends are read in the positive end charts `φ'_q` (`TauCeti.Floer.positiveEndChart`), in
which the end `q` carries the Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`): this is
`H_q` on the inputs and `(t, x) ↦ -H_∞(-t, x)` on the output.

**The energy identity.** Weak exactness makes the choice of discs bounding the end loops irrelevant,
so the energy of `u` over the truncation `S_R`, `R ≥ max T₀ 2`, is
`∫_{S_R} E = -∑_q A_{H'_q}(u(φ'_q(R, ·))) - ∫_{S_R} R_K(u)`
where `R_K` is the curvature of `K`. If the actions of the end loops converge to `a_q` and the
energy density is integrable, then `∫_S E = -∑_q a_q - ∫_S R_K(u)`, and if `∫_S R_K(u) ≥ -C` then
the energy is at most `-∑_q a_q + C`. For the pair-of-pants perturbation of Hamiltonians with
`|H_q| ≤ B_q` one can take `C = ∑_q B_q`. For a Floer solution with asymptotic orbits `x_q` this is
a bound on the energy by the actions of the `x_q`, uniform over all solutions with these
asymptotics.

The identity for the pair-of-pants perturbation follows from the one in terms of capped actions.
The general case reduces to it: `K` differs from the pair-of-pants perturbation of the `H_q` only
over a compact part of `S`, and such a change preserves the energy plus the integrated curvature.

## Main results

* `integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub`: the energy
  identity on a truncated pair of pants.
* `integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction`: the energy
  identity on the whole pair of pants.
* `integral_floerEnergyDensity_le_neg_sum_add_of_tendsto_contractibleLoopAction`: the energy bound
  in terms of a lower bound on the integrated curvature.
* `integral_floerEnergyDensity_pairOfPantsPerturbation_le_of_tendsto_contractibleLoopAction`:
  the uniform energy bound for the pair-of-pants perturbation.

These are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy of the solutions of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  curvature of Hamiltonian perturbations and the resulting energy bounds.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {u : ℝ × ℝ → M}

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}

/-- The case of the pair-of-pants perturbation built from the `H_q` in
`integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub`. -/
private theorem integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_aux
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)))
    {R : ℝ} (hR : 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      -(∑ q, contractibleLoopAction ω.val (positiveEndHamiltonian H q)
          fun t ↦ u (positiveEndChart q (R, t))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  have hu₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u thricePuncturedSphereReal := hu.of_le (by simp)
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  have hR₀ : 0 ≤ R := by linarith
  obtain ⟨D₀, D₁, x, hD₀, hD₁, h₀₁⟩ := exists_isLoopCylinder_input hu hcap
  have hann (q : Puncture) := isLoopCylinder_comp_endAnnulusChart hu₂ q le_rfl hR₀
  simp only [mul_zero] at hann
  rw [hω.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_cappedLoopAction hH hHs
      (hu.of_le (by simp)) (hD₀.contMDiff.of_le one_le_two) (hD₁.contMDiff.of_le one_le_two) h₀₁
      (apply_seam_symm_of_periodic_snd hD₀.apply_add_one hD₁.apply_add_one h₀₁)
      hD₀.apply_one hD₁.apply_one hR,
    hωe.cappedLoopAction_eq_neg_contractibleLoopAction hω₀ _
      (by simpa using hD₀.trans (hann .zero)),
    hωe.cappedLoopAction_eq_neg_contractibleLoopAction hω₀ _
      (by simpa using hD₁.trans (hann .one)),
    hωe.cappedLoopAction_eq_neg_contractibleLoopAction hω₀ _
      (by simpa using (isLoopCylinder_pairOfPantsGluedDisc hu₂ hD₀ hD₁ h₀₁).trans (hann .inf))]
  -- On the output end the positive end chart reverses the loop and the Hamiltonian.
  have hinf : contractibleLoopAction ω.val (positiveEndHamiltonian H .inf)
      (fun t ↦ u (positiveEndChart .inf (R, t))) =
      -contractibleLoopAction ω.val (H .inf) fun t ↦ u (endChart .inf (-R, t)) := by
    rw [positiveEndHamiltonian_of_endSign_eq_neg_one H Puncture.endSign_inf,
      ← hωe.contractibleLoopAction_comp_neg hω₀ (hH .inf)
        fun t ↦ by simp only [endChart_add_one]]
    simp only [positiveEndChart_inf]
  rw [Puncture.sum_univ, hinf,
    positiveEndHamiltonian_of_endSign_eq_one H Puncture.endSign_zero,
    positiveEndHamiltonian_of_endSign_eq_one H Puncture.endSign_one,
    positiveEndChart_of_endSign_eq_one Puncture.endSign_zero,
    positiveEndChart_of_endSign_eq_one Puncture.endSign_one]
  ring

/-- **The energy identity on a truncated pair of pants in a weakly exact manifold.** Let `K` be a
`C¹` perturbation which is `H_q(t) dt` beyond the height `T₀` on every end `q`, for period-one `C¹`
Hamiltonians `H_q`, and let `u` be a map of the pair of pants, smooth on `S`, whose input ends carry
a loop with a cap. For `R ≥ max T₀ 2` the Floer energy of `u` over the truncation `S_R` is minus the
sum of the actions of the three end loops of `u` at height `R`, read in the positive end charts,
minus the integrated curvature. -/
theorem integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)))
    {R : ℝ} (hR : max T₀ 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      -(∑ q, contractibleLoopAction ω.val (positiveEndHamiltonian H q)
          fun t ↦ u (positiveEndChart q (R, t))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by simp)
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
  -- Off `S_R`, `K` is the pair-of-pants perturbation, and changing `K` over `S_R` does not change
  -- the energy plus the integrated curvature.
  have heq (v : ℂ) : EqOn (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal \ Complex.equivRealProdCLM.symm ⁻¹' truncation R) :=
    fun z hz ↦ funext fun x ↦ by
      simp only [eq_pairOfPantsPerturbation_of_notMem_truncation hKH hR hz.1 hz.2]
  have hcmp := hω.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn
    isOpen_thricePuncturedSphereReal hu₁ (hKv 1) (hKv Complex.I) (hPv 1) (hPv Complex.I) hT hTS
    (heq 1) (heq Complex.I)
    (hω.integrableOn_floerEnergyDensity isOpen_thricePuncturedSphereReal hu₁ (hKv 1)
      (hKv Complex.I) hT hTS hRK) hRK
    (hω.integrableOn_floerEnergyDensity isOpen_thricePuncturedSphereReal hu₁ (hPv 1)
      (hPv Complex.I) hT hTS hRP) hRP
  rw [hω.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_aux hωe hH hHs hu hcap
    ((le_max_right _ _).trans hR)] at hcmp
  linarith

/-- **The energy identity on the pair of pants in a weakly exact manifold.** Under the hypotheses
of `integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub`, suppose that the
energy density of `u` is integrable over `S` and that the actions of the loops of `u` along the
circles of each end `q`, read in the positive end charts, converge to `a q`. Then the Floer energy
of `u` is `-∑_q a q` minus the integrated curvature. -/
theorem integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)))
    (hint : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    {a : Puncture → ℝ} (ha : ∀ q, Tendsto (fun R : ℝ ↦ contractibleLoopAction ω.val
      (positiveEndHamiltonian H q) fun t ↦ u (positiveEndChart q (R, t))) atTop (𝓝 (a q))) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      -(∑ q, a q) - ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  refine tendsto_nhds_unique (tendsto_setIntegral_truncation hint) <|
    ((tendsto_finsetSum _ fun q _ ↦ ha q).neg.sub (tendsto_setIntegral_truncation
      (hω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm hK hKH hH hHs
        hu.continuousOn))).congr' ?_
  filter_upwards [eventually_ge_atTop (max T₀ 2)] with R hR
  exact (hω.integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub hωe hK hKH
    hH hHs hu hcap hR).symm

/-- **The energy bound on the pair of pants in a weakly exact manifold.** Under the hypotheses of
`integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction`, if the integrated
curvature of `K` along `u` is at least `-C`, then the Floer energy of `u` is at most
`-∑_q a q + C`. On a compact manifold there is such a `C` which does not depend on `u`
(`exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm`). -/
theorem integral_floerEnergyDensity_le_neg_sum_add_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)))
    (hint : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    {a : Puncture → ℝ} (ha : ∀ q, Tendsto (fun R : ℝ ↦ contractibleLoopAction ω.val
      (positiveEndHamiltonian H q) fun t ↦ u (positiveEndChart q (R, t))) atTop (𝓝 (a q)))
    {C : ℝ} (hC : -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤ -(∑ q, a q) + C := by
  rw [hω.integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction hωe hK hKH hH
    hHs hu hcap hint ha]
  linarith

/-- **The energy bound for the pair-of-pants perturbation.** If `K` is the pair-of-pants
perturbation built from Hamiltonians with `|H_q| ≤ B q`, then the Floer energy of `u` is at most
`-∑_q a q + ∑_q B q`: it is bounded by the asymptotic actions and the Hamiltonians, uniformly in
`u`. -/
theorem integral_floerEnergyDensity_pairOfPantsPerturbation_le_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)))
    (hint : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    {a : Puncture → ℝ} (ha : ∀ q, Tendsto (fun R : ℝ ↦ contractibleLoopAction ω.val
      (positiveEndHamiltonian H q) fun t ↦ u (positiveEndChart q (R, t))) atTop (𝓝 (a q))) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤ -(∑ q, a q) + ∑ q, B q :=
  hω.integral_floerEnergyDensity_le_neg_sum_add_of_tendsto_contractibleLoopAction hωe
    (fun _ hz x v ↦ contMDiffAt_uncurry_pairOfPantsPerturbation (n := 1) hH hHs hz x v)
    (fun _ _ x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH hHs hu hcap hint ha
    (neg_le_of_abs_le (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_le hH hHs hB
      u thricePuncturedSphereReal))

end SmoothTwoForm.IsNondegenerate

end TauCeti
