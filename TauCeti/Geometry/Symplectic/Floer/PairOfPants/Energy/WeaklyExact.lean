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
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Contractible
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedAction
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Reversal

/-!
# The energy of a pair of pants in a weakly exact manifold

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, weakly exact in the sense
that its integral over every sphere vanishes (`TauCeti.IsWeaklyExact`), as for the symplectic form
of a symplectically aspherical manifold. Every contractible loop then has a well-defined action
`TauCeti.contractibleLoopAction`. Let `K` be the pair-of-pants perturbation
`TauCeti.Floer.pairOfPantsPerturbation` built from period-one `C¹` Hamiltonians `H_q` on the three
ends of `S = ℂ ∖ {0, 1}`, and let `u` be a smooth map of `S` into `M` whose loops along the two
input ends are contractible. Then the loops along the output end are contractible too
(`TauCeti.Floer.exists_isCap_comp_positiveEndChart`).

All three ends are read in the positive end charts `φ'_q` (`TauCeti.Floer.positiveEndChart`), in
which the end `q` carries the Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`): this is
`H_q` on the inputs and `(t, x) ↦ -H_∞(-t, x)` on the output.

**The energy identity.** Weak exactness makes the choice of discs bounding the end loops irrelevant,
so the energy of `u` over the truncation `S_R`, `R ≥ 2`, is
`∫_{S_R} E = -∑_q A_{H'_q}(u(φ'_q(R, ·))) - ∫_{S_R} R_K(u)`
where `R_K` is the curvature of `K`. If the actions of the end loops converge to `a_q` and the
energy density is integrable, then `∫_S E = -∑_q a_q - ∫_S R_K(u)`, and if `|H_q| ≤ B_q` then the
energy is at most `-∑_q a_q + ∑_q B_q`. For a Floer solution with asymptotic orbits `x_q` this is
a bound on the energy by the actions of the `x_q`, uniform over all solutions with these
asymptotics.

## Main results

* `integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub`: the energy
  identity on a truncated pair of pants.
* `integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction`: the energy
  identity on the whole pair of pants.
* `integral_floerEnergyDensity_le_neg_sum_add_sum_of_tendsto_contractibleLoopAction`: the uniform
  energy bound.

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
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}

/-- **The energy identity on a truncated pair of pants in a weakly exact manifold.** Let `K` be the
pair-of-pants perturbation built from period-one `C¹` Hamiltonians `H_q`, and let `u` be a map of
the pair of pants, smooth on `S`, whose input ends carry a loop with a cap. For `R ≥ 2` the Floer
energy of `u` over the truncation `S_R` is minus the sum of the actions of the three end loops of
`u` at height `R`, read in the positive end charts, minus the integrated curvature. -/
theorem integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub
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

/-- **The energy identity on the pair of pants in a weakly exact manifold.** Under the hypotheses
of `integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub`, suppose that the
energy density of `u` is integrable over `S` and that the actions of the loops of `u` along the
circles of each end `q`, read in the positive end charts, converge to `a q`. Then the Floer energy
of `u` is `-∑_q a q` minus the integrated curvature. -/
theorem integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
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
        u z =
      -(∑ q, a q) - ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  refine tendsto_nhds_unique (tendsto_setIntegral_truncation hint) <|
    ((tendsto_finsetSum _ fun q _ ↦ ha q).neg.sub (tendsto_setIntegral_truncation
      (ω.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation hH hHs
        hu.continuousOn))).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  exact (hω.integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub hωe hH hHs
    hu hcap hR).symm

/-- **The energy bound on the pair of pants in a weakly exact manifold.** Under the hypotheses of
`integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction`, if `|H_q| ≤ B q`
then the Floer energy of `u` is at most `-∑_q a q + ∑_q B q`: it is bounded by the asymptotic
actions and the Hamiltonians, uniformly in `u`. -/
theorem integral_floerEnergyDensity_le_neg_sum_add_sum_of_tendsto_contractibleLoopAction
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
        u z ≤ -(∑ q, a q) + ∑ q, B q := by
  rw [hω.integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction hωe hH hHs hu
    hcap hint ha]
  linarith [neg_le_of_abs_le (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_le hH
    hHs hB u thricePuncturedSphereReal)]

end SmoothTwoForm.IsNondegenerate

end TauCeti
