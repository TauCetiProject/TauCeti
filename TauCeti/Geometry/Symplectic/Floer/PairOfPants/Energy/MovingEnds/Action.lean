/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds
import TauCeti.Geometry.Symplectic.Area.ThricePuncturedSphere
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Topology.Separation.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The energy of a sphere with moving input ends in terms of the actions of its ends

The associativity of the pair-of-pants product compares the two products `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through a family of four-punctured spheres whose input ends sit at moving punctures of
`ℂ`. An input end `i` has a center `c i`, a nonzero scale `a i` and the end lift
`φ_i(z) = c i + a i φ₀(z)`, and the output end at `∞` keeps the end lift `φ_∞`; the sphere carries
the datum `K = TauCeti.Floer.puncturedSpherePerturbation c a H Hout`, which is `H_i(t) dt` far out
on the input end `i` and `Hout(t) dt` far out on the output end. Suppose the discs
`‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`.

For a map `u` into a symplectic vector space `(V, ω)`, write `ℓ_i(R)(t) = u(φ_i(R + i t))` and
`ℓ_∞(R)(t) = u(φ_∞(-R + i t))` for its loops along the boundary circles of the truncation `Σ_R`
(`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`). This file rewrites the energy identity
of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds.Truncation` with the
Hamiltonian actions `A_H(x) = a(x) + ∫₀¹ H(t, x(t)) dt`
(`TauCeti.SymplecticForm.hamiltonianAction`):

`∫_{Σ_R} E = ∑ i, A_{H_i}(ℓ_i(R)) - A_{Hout}(ℓ_∞(R)) - ∫_{Σ_R} R_K(u)`

for `R ≥ 2` and `u` of class `C²` near `Σ_R`
(`integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_eq_sum_hamiltonianAction`, in
the namespace `TauCeti.SymplecticForm`).
The symplectic area over `Σ_R`, a disc with holes, is the sum of the loop areas of the input loops
minus that of the output loop by Stokes' formula
(`SymplecticForm.integral_fderiv_apply_closedBall_sdiff_iUnion_ball_eq_sum_loopArea_sub`), and the
cutoff `β(R - 1)` of the Hamiltonian terms is `1` for `R ≥ 2`.

If `|H_i| ≤ B_i` and `|Hout| ≤ Bout`, the energy over `Σ_R` therefore differs from
`∑ i, A_{H_i}(ℓ_i(R)) - A_{Hout}(ℓ_∞(R))` by at most `∑ i, B_i + Bout`, uniformly in `R` and in the
configuration of the input ends
(`abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le`, in the same
namespace).
For a solution of the Floer equation with tame almost complex structures the energy density is
nonnegative, which gives the action bound

`A_{Hout}(ℓ_∞(R)) ≤ ∑ i, A_{H_i}(ℓ_i(R)) + (∑ i, B_i + Bout)`

on every truncation
(`SymplecticForm.hamiltonianAction_le_sum_add_sum_add_of_puncturedSpherePerturbation`), and its
limit `a_∞ ≤ ∑ i, a_i + (∑ i, B_i + Bout)` when the actions of the end loops converge to `a_i` and
`a_∞` (`SymplecticForm.le_sum_add_sum_add_of_tendsto_hamiltonianAction_puncturedSphere`). This is
the potential bound that the counts of such solutions need as the coefficients of a kernel of
completed Novikov combinations, as for the pair of pants
(`SymplecticForm.le_add_add_sum_of_tendsto_hamiltonianAction`).

For a solution on the whole sphere minus its punctures, the points of the plane other than the
centers `c i`, the energy is then

`E(u) = ∑ i, a_i - a_∞ - ∫ R_K(u)`

(`SymplecticForm.lintegral_floerEnergyDensity_puncturedSpherePerturbation_eq`): the truncations
exhaust the sphere minus its punctures, the energy over them converges to the energy by monotone
convergence, and the curvature is integrable. In particular `E(u) ≤ ∑ i, a_i - a_∞ + (∑ i, B_i +
Bout)` (`SymplecticForm.lintegral_floerEnergyDensity_puncturedSpherePerturbation_le`). These are the
energy identity and energy bound `E = A₁ + A₂ + A₃ - A₀ - ∫ R_K` of the associativity family on its
part `0 ≤ τ ≤ 1`, where its datum is that of the moving input ends
(`TauCeti.Floer.associativityPerturbation_of_mem_Icc`), for a vector space target, on which every
sphere has zero area.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy estimate for operations on punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity for Hamiltonian perturbations on punctured surfaces.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι] in
/-- The truncation `Σ_R` of a sphere with moving input ends is the disc `‖w‖ ≤ 2 exp (2πR)` with
the holes `‖w - c i‖ < ‖a i‖ exp (-2πR) / 2` removed. -/
private theorem closedBall_sdiff_iUnion_ball_eq_puncturedSphereTruncation (R : ℝ) :
    Metric.closedBall (0 : ℂ) (2 * Real.exp (2 * π * R)) \
        ⋃ i, Metric.ball (c i) (‖a i‖ * Real.exp (-(2 * π * R)) / 2) =
      puncturedSphereTruncation c a R := by
  ext w
  simp [mem_puncturedSphereTruncation, dist_eq_norm, and_comm]

/-- **Stokes' formula on the truncated sphere with moving input ends, in real coordinates.** For a
map `u` which is `C²` on an open set containing the truncation `Σ_R`, `R ≥ 1`, the symplectic area
of `u` over `Σ_R` is the sum of the loop areas of the input end loops minus the loop area of the
output end loop. -/
private theorem integral_symplecticForm_fderiv_puncturedSphereTruncation (ω : SymplecticForm V)
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
        ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) =
      ∑ i, ω.loopArea (fun t ↦ u (Complex.equivRealProdCLM
          (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) -
        ω.loopArea (fun t ↦ u (Complex.equivRealProdCLM
          (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) := by
  have h := ω.integral_fderiv_apply_closedBall_sdiff_iUnion_ball_eq_sum_loopArea_sub ha hsep hout
    (u := u ∘ Complex.equivRealProdCLM) hR fun w hw ↦ by
      rw [closedBall_sdiff_iUnion_ball_eq_puncturedSphereTruncation] at hw
      have hwU : Complex.equivRealProdCLM w ∈ U :=
        hTU (by rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply])
      exact (hu.contDiffAt (hUo.mem_nhds hwU)).comp w
        Complex.equivRealProdCLM.contDiff.contDiffAt
  rw [closedBall_sdiff_iUnion_ball_eq_puncturedSphereTruncation] at h
  simp only [Function.comp_apply] at h
  simp only [Complex.ofReal_neg]
  rw [← h]
  simp only [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, equivRealProdCLM_one, equivRealProdCLM_I]
  have hpre : Complex.measurableEquivRealProd ⁻¹'
      (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) =
        puncturedSphereTruncation c a R := by
    ext w
    simp [Complex.measurableEquivRealProd]
  rw [← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding _ _, hpre]
  -- `Complex.measurableEquivRealProd` is `Complex.equivRealProdCLM` as a measurable equivalence.
  rfl

/-- **The energy identity on the truncated sphere with moving input ends, in terms of actions.**
Let `K` be the datum `puncturedSpherePerturbation c a H Hout` of input ends with centers `c i`,
nonzero scales `a i` and period-one `C¹` Hamiltonians `H i`, and of the output end at `∞` with the
period-one `C¹` Hamiltonian `Hout`, with components `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the
global coordinate `z = s + i t` of `ℂ`. Suppose the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise
disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`. For a map `u` which is `C²` on an open set
containing the truncation `Σ_R`, `R ≥ 2`, the Floer energy over `Σ_R` is the sum of the
Hamiltonian actions of the input loops `ℓ_i(t) = u(c i + a i φ₀(R + i t))`, minus the action of the
output loop `ℓ_∞(t) = u(φ_∞(-R + i t))`, minus the integrated curvature:

`∫_{Σ_R} E = ∑ i, A_{H_i}(ℓ_i) - A_{Hout}(ℓ_∞) - ∫_{Σ_R} R_K(u)`. -/
theorem integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_eq_sum_hamiltonianAction
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hR : 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R, ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      (∑ i, ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
          (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
        ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
          (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          ω.hamiltonianCurvature
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
              Complex.I) z (u z) := by
  rw [integral_floerEnergyDensity_puncturedSpherePerturbation_truncation ω hH hHs hHout hHouts ha
      hsep hout hUo hTU (hu.of_le one_le_two) (by linarith),
    integral_symplecticForm_fderiv_puncturedSphereTruncation ω ha hsep hout hUo hTU hu
      (by linarith), smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ R - 1), one_mul]
  simp only [hamiltonianAction_def, Finset.sum_add_distrib]
  ring

/-- **The energy and the actions on a truncated sphere with moving input ends.** Under the
hypotheses of
`integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_eq_sum_hamiltonianAction`,
if the Hamiltonians are bounded, `|H i| ≤ B i` and `|Hout| ≤ Bout`, then the Floer energy over the
truncation `Σ_R`, `R ≥ 2`, differs from `∑ i, A_{H_i}(ℓ_i) - A_{Hout}(ℓ_∞)` by at most
`∑ i, B i + Bout`, uniformly in `R` and in the configuration of the input ends. -/
theorem abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hR : 2 ≤ R) :
    |(∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
        ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z) -
      ((∑ i, ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
          (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
        ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
          (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))))| ≤ ∑ i, B i + Bout := by
  have h := ω.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_le hH hHs
    hHout hHouts ha hsep hout hB hBout hUo hTU (hu.of_le one_le_two) (by linarith)
  rw [integral_symplecticForm_fderiv_puncturedSphereTruncation ω ha hsep hout hUo hTU hu
      (by linarith), smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ R - 1), one_mul] at h
  convert h using 2
  simp only [hamiltonianAction_def, Finset.sum_add_distrib]
  ring

/-- **The action bound on a truncated sphere with moving input ends.** Under the hypotheses of
`SymplecticForm.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le`,
let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on the truncation `Σ_R`, `R ≥ 2`, for
almost complex structures `J(z)` tamed by `ω`. Then the action of the output loop
`ℓ_∞(t) = u(φ_∞(-R + i t))` is at most the sum of the actions of the input loops
`ℓ_i(t) = u(c i + a i φ₀(R + i t))` plus `∑ i, B i + Bout`:

`A_{Hout}(ℓ_∞) ≤ ∑ i, A_{H_i}(ℓ_i) + (∑ i, B i + Bout)`.

The bound does not depend on `R` or on the configuration of the input ends, and no convergence of
the actions as `R → ∞` is assumed. -/
theorem hamiltonianAction_le_sum_add_sum_add_of_puncturedSpherePerturbation
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V} {R : ℝ}
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hR : 2 ≤ R) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      ω.Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) ≤
      (∑ i, ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
          (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) +
        (∑ i, B i + Bout) := by
  -- The energy over `Σ_R` is nonnegative.
  have hE := setIntegral_nonneg (μ := volume)
    (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz)
  have h := (abs_le.1
    (abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le ω hH hHs
      hHout hHouts ha hsep hout hB hBout hUo hTU hu hR)).2
  linarith

/-- **The action bound for a sphere with moving input ends.** Let `u` be a map which is `C²` on the
sphere minus its punctures, the points of the plane other than the centers `c i`, and solves the
Floer equation `(du - X_K)^{0,1} = 0` there for almost complex structures `J(z)` tamed by `ω`, under
the hypotheses of
`SymplecticForm.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le`
on the Hamiltonians and the configuration. If the actions of the input loops
`ℓ_i(R)(t) = u(c i + a i φ₀(R + i t))` converge to `a' i` and the actions of the output loops
`ℓ_∞(R)(t) = u(φ_∞(-R + i t))` converge to `aout` as `R → ∞`, then

`aout ≤ ∑ i, a' i + (∑ i, B i + Bout)`.

This is the limit `R → ∞` of
`SymplecticForm.hamiltonianAction_le_sum_add_sum_add_of_puncturedSpherePerturbation`. -/
theorem le_sum_add_sum_add_of_tendsto_hamiltonianAction_puncturedSphere (ω : SymplecticForm V)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a' : ι → ℝ} {aout : ℝ}
    (ha' : ∀ i, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (a' i)))
    (haout : Tendsto (fun R : ℝ ↦ ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 aout)) :
    aout ≤ ∑ i, a' i + (∑ i, B i + Bout) := by
  have hTS (R : ℝ) : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
    fun _ hz i ↦ ne_of_mem_puncturedSphereTruncation (ha i) hz
  exact le_of_tendsto_of_tendsto haout
    ((tendsto_finsetSum _ fun i _ ↦ ha' i).add_const _) <| eventually_atTop.2
      ⟨2, fun R hR ↦ hamiltonianAction_le_sum_add_sum_add_of_puncturedSpherePerturbation ω hH hHs
        hHout hHouts ha hsep hout hB hBout
        (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous) (hTS R) hu hR
        (fun z hz ↦ hJ z (hTS R hz)) fun z hz ↦ hfloer z (hTS R hz)⟩

/-- The energy of a solution over the truncations `Σ_R` of the sphere with moving input ends
converges to its energy over the sphere minus its punctures, by monotone convergence. Over each
`Σ_R` it is the real energy integral, the energy density being nonnegative and integrable there. -/
private theorem tendsto_ofReal_integral_floerEnergyDensity_puncturedSphereTruncation
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (he : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      0 ≤ ω.floerEnergyDensity
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z) :
    Tendsto (fun R : ℝ ↦ ENNReal.ofReal
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          ω.floerEnergyDensity
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
              Complex.I) u z)) atTop
      (𝓝 (∫⁻ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ENNReal.ofReal
        (ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z))) := by
  set S := {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
  set T : ℝ → Set (ℝ × ℝ) :=
    fun R ↦ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R
  set e := ω.floerEnergyDensity
    (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
      Complex.I) u
  have hSo : IsOpen S := isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous
  have hTm (R : ℝ) : MeasurableSet (T R) :=
    (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet
  have hTsub (R : ℝ) : T R ⊆ S := fun _ hz i ↦ ne_of_mem_puncturedSphereTruncation (ha i) hz
  have hTS : ⋃ R, T R = S := by
    rw [← preimage_iUnion, iUnion_puncturedSphereTruncation ha, preimage_ofPred_eq]
  -- Continuity from below of the measure with density `ofReal ∘ e`.
  have hlim := tendsto_measure_iUnion_atTop (μ := volume.withDensity fun z ↦ ENNReal.ofReal (e z))
    (fun _ _ h ↦ preimage_mono (puncturedSphereTruncation_mono h) : Monotone T)
  rw [hTS, withDensity_apply _ hSo.measurableSet] at hlim
  refine hlim.congr fun R ↦ ?_
  rw [comp_apply, withDensity_apply _ (hTm R), ofReal_integral_eq_lintegral_ofReal
    (ω.integrableOn_floerEnergyDensity_puncturedSpherePerturbation_truncation hH hHs hHout hHouts
      hSo (hTsub R) hu)
    ((ae_restrict_iff' (hTm R)).2 (Eventually.of_forall fun z hz ↦ he z (hTsub R hz)))]

/-- **The energy of a sphere with moving input ends.** Let `u` be a map which is `C²` on the sphere
minus its punctures, the points of the plane other than the centers `c i`, and solves the Floer
equation `(du - X_K)^{0,1} = 0` there for almost complex structures `J(z)` tamed by `ω`, under the
hypotheses of
`SymplecticForm.abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le`
on the Hamiltonians and the configuration. If the actions of the input loops
`ℓ_i(R)(t) = u(c i + a i φ₀(R + i t))` converge to `a' i` and the actions of the output loops
`ℓ_∞(R)(t) = u(φ_∞(-R + i t))` converge to `aout` as `R → ∞`, then the energy of `u` is

`E(u) = ∑ i, a' i - aout - ∫ R_K(u)`,

the curvature being integrable over the sphere minus its punctures. In particular the energy is
finite. -/
theorem lintegral_floerEnergyDensity_puncturedSpherePerturbation_eq (ω : SymplecticForm V)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a' : ι → ℝ} {aout : ℝ}
    (ha' : ∀ i, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (a' i)))
    (haout : Tendsto (fun R : ℝ ↦ ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 aout)) :
    ∫⁻ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ENNReal.ofReal
        (ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z) =
      ENNReal.ofReal ((∑ i, a' i) - aout -
        ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
          ω.hamiltonianCurvature
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
              Complex.I) z (u z)) := by
  set S := {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
  set T : ℝ → Set (ℝ × ℝ) :=
    fun R ↦ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R
  have hSo : IsOpen S := isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous
  have hTm (R : ℝ) : MeasurableSet (T R) :=
    (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet
  have hTsub (R : ℝ) : T R ⊆ S := fun _ hz i ↦ ne_of_mem_puncturedSphereTruncation (ha i) hz
  have hTS : ⋃ R, T R = S := by
    rw [← preimage_iUnion, iUnion_puncturedSphereTruncation ha, preimage_ofPred_eq]
  -- The curvature is integrable over `S`, so its integrals over the truncations converge.
  have hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
        Complex.I) z (u z)) S := by
    simpa only [hamiltonianCurvature_constSmooth] using
      ω.constSmooth.integrableOn_hamiltonianCurvature_puncturedSpherePerturbation hH
        (fun i ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs i).contMDiff) hHout
        (contMDiff_prod_modelWithCornersSelf_iff.2 hHouts.contMDiff) ha hsep hout hB hBout
        hu.continuousOn
  have hRlim : Tendsto (fun R ↦ ∫ z in T R, ω.hamiltonianCurvature
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
        Complex.I) z (u z)) atTop (𝓝 (∫ z in S, ω.hamiltonianCurvature
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
        Complex.I) z (u z))) := by
    simpa only [hTS] using tendsto_setIntegral_of_monotone hTm
      (fun _ _ h ↦ preimage_mono (puncturedSphereTruncation_mono h)) (hTS ▸ hR)
  -- Both sides of the identity on the truncations converge as `R → ∞`.
  refine tendsto_nhds_unique (tendsto_ofReal_integral_floerEnergyDensity_puncturedSphereTruncation
    ω hH hHs hHout hHouts ha (hu.of_le one_le_two) fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz)) ?_
  refine (ENNReal.continuous_ofReal.tendsto _).comp
    (((tendsto_finsetSum _ fun i _ ↦ ha' i).sub haout).sub hRlim) |>.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with R hR2
  rw [comp_apply,
    integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_eq_sum_hamiltonianAction
      ω hH hHs hHout hHouts ha hsep hout hSo (hTsub R) hu hR2]

/-- **The energy bound for a sphere with moving input ends.** Under the hypotheses of
`SymplecticForm.lintegral_floerEnergyDensity_puncturedSpherePerturbation_eq`, the energy of `u` is
at most `∑ i, a' i - aout + (∑ i, B i + Bout)`. -/
theorem lintegral_floerEnergyDensity_puncturedSpherePerturbation_le (ω : SymplecticForm V)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ω.Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a' : ι → ℝ} {aout : ℝ}
    (ha' : ∀ i, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H i) (fun t ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (a' i)))
    (haout : Tendsto (fun R : ℝ ↦ ω.hamiltonianAction Hout (fun t ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 aout)) :
    ∫⁻ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ENNReal.ofReal
        (ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z) ≤
      ENNReal.ofReal ((∑ i, a' i) - aout + (∑ i, B i + Bout)) := by
  have hTsub (R : ℝ) : Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
    fun _ hz i ↦ ne_of_mem_puncturedSphereTruncation (ha i) hz
  -- The energy over each truncation is at most the signed sum of the actions plus the bound.
  refine le_of_tendsto_of_tendsto
    (tendsto_ofReal_integral_floerEnergyDensity_puncturedSphereTruncation ω hH hHs hHout hHouts ha
      (hu.of_le one_le_two) fun z hz ↦ ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz))
    ((ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_finsetSum _ fun i _ ↦ ha' i).sub haout).add_const _)) ?_
  filter_upwards [eventually_ge_atTop 2] with R hR2
  have h := (abs_le.1
    (abs_integral_floerEnergyDensity_puncturedSpherePerturbation_truncation_sub_sum_le ω hH hHs
      hHout hHouts ha hsep hout hB hBout
      (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous) (hTsub R) hu hR2)).2
  exact ENNReal.ofReal_le_ofReal (by linarith)

end TauCeti.SymplecticForm
