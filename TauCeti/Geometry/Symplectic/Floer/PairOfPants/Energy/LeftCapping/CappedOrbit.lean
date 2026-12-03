/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Domain
public import TauCeti.Geometry.Symplectic.Floer.Plane.CappedAction
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The energy of the input-exchange family capped at `0` at its capped asymptotic orbits

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants gives a cylinder whose counts compare with continuation
maps. The comparison runs along the input-exchange family capped at `0`,
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for `0 ≤ c ≤ 1`, on the capped surface
`ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), with one input end at `1`, carrying `H_1`, and the output
end recentred at `c`, carrying `H_∞`. The left unit homotopy it produces must have supported
coefficients, and on a closed symplectic manifold this support is an action bound for capped
orbits. This file writes the energy identity of a member of the family through capped actions of
its two asymptotic orbits, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CappedOrbit` does for the uncapped
input-exchange family, and deduces the action bound and the energy cutoff, uniformly in `c` and
in the neck length `L`.

Let `u` be a map of the capped surface into a finite-dimensional manifold `M` with a
nondegenerate two-form `ω`, `C¹` on `ℂ ∖ {1}`, whose loops `t ↦ u(φ_1(R + i t))` along the input
end and `t ↦ u(c + φ_∞(-R + i t))` along the recentred output end converge pointwise to loops `x_1`
and `x_∞` as `R → ∞`. Let `D₁` be a disc of the loop of `u` along the circle at height `0` of the
input end, and cap the output by the disc `D = TauCeti.Floer.pairOfPantsGluedDisc D₀ D₁ u` glued
along `u` from `D₁` and a disc `D₀` of the loop of `u` along the circle `s = 0` of the end at `0`
of the pair of pants, sharing its seam with `D₁`. The caps of the asymptotic orbits are these
discs followed by `u` along the whole end, and their capped actions are
`TauCeti.Floer.asymptoticCappedAction`.

* **The capped puncture.** The circle `s = 0` of the end at `0` is the circle `‖w‖ = 1/2`, and
  `u` itself caps its loop by the cone `u ∘ endDisc` over that circle, the end disc of the
  negative PSS plane at the height `-(log 2) / (2π)`
  (`TauCeti.Floer.PSSPlane.endDisc_negative_mk_one_eq_endChart_zero`). Its area is minus the area
  of `u` beyond the height `0` of the end at `0`
  (`TauCeti.Floer.setIntegral_pos_fst_positiveEndCoord_zero_eq_neg_rectangleIntegral`), since that
  part of `S` is the punctured disc `0 < ‖w‖ < 1/2`
  (`TauCeti.Floer.thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_zero`). So the capped
  action at the capped puncture, where the datum vanishes, is the area `ω(D₀) - ω(u ∘ endDisc)` of
  the sphere glued from `D₀` and the cone of `u`, and it vanishes when `D₀` is that cone on the
  unit square (`TauCeti.rectangleIntegral_congr`).
* **The energy identity.** If the Floer energy density and the symplectic area density of `u`
  are integrable over `S`, then

  `∫_S E = (ω(D₀) - ω(u ∘ endDisc)) + A_{H_1}(x_1, D₁ ⋆ u|_1) - A_{H_∞}(x_∞, D ⋆ u|_∞)
    - ∫_S R_{K_c}(u)`

  (`integral_floerEnergyDensity_cappedExchangePerturbation_eq_asymptoticCappedAction` in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, like the theorems below). It combines the
  energy identity of the family
  (`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedExchangePerturbation`)
  with the area of the pair of pants through its caps
  (`TauCeti.Floer.setIntegral_eq_rectangleIntegral_pairOfPantsGluedDisc`).
* **The action bound and the energy cutoff.** Let `u` solve the Floer equation for `K_c` with
  almost complex structures tamed by `ω`, with `|H_q| ≤ B_q` and with integrable symplectic area
  density over `S`. Its energy is then integrable and nonnegative, and its integrated curvature
  is at most `B_0 + (B_0 + B_1 + B_∞)` in absolute value, so:
  - the action of the output, capped by the cap glued from `D₀` and `D₁`, is at most the capped
    action of the input plus the sphere area and `B_0 + (B_0 + B_1 + B_∞)`
    (`neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap_cappedExchangePerturbation`), the
    action bound behind the support of the coefficients of the left unit homotopy;
  - the energy is at most the sphere area plus the capped action of the input minus that of the
    output plus `B_0 + (B_0 + B_1 + B_∞)`
    (`integral_floerEnergyDensity_cappedExchangePerturbation_le_asymptoticCappedAction_add`), the
    energy cutoff behind the compactness of the moduli spaces of the family contributing below a
    given action level.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product and on capped orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants and its energy estimates.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti

namespace Floer

/-- The height `-(log 2) / (2π)` is the one at which the end disc of a PSS plane has radius
`1/2`. -/
private theorem exp_two_pi_mul_neg_log_two :
    Real.exp (2 * π * -(Real.log 2 / (2 * π))) = 1 / 2 := by
  rw [show 2 * π * -(Real.log 2 / (2 * π)) = -Real.log 2 by field_simp, Real.exp_neg,
    Real.exp_log two_pos, one_div]

/-- **The end disc of the negative plane bounds the circle `s = 0` of the end at `0`.** At the
height `-(log 2) / (2π)` the boundary circle of the end disc of the negative PSS plane is the
circle `‖w‖ = 1/2`, run through as the circle `s = 0` of the end at `0` of the pair of pants. -/
theorem PSSPlane.endDisc_negative_mk_one_eq_endChart_zero (t : ℝ) :
    PSSPlane.negative.endDisc (-(Real.log 2 / (2 * π))) (1, t) = endChart zero (0, t) := by
  rw [PSSPlane.endDisc_mk_one, PSSPlane.cylindricalEndLift_eq_circleMap,
    exp_two_pi_mul_neg_log_two, endChart_mk, cylindricalEndLift_zero, circleMap,
    PSSPlane.endSign_negative]
  congr 1
  push_cast
  ring_nf

/-- **The part of the pair of pants beyond the height `0` of the end at `0` is a punctured disc.**
It is the punctured disc `0 < ‖w‖ < 1/2` bounded by the circle `s = 0` of that end. -/
theorem thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_zero :
    thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord zero z).1} =
      Complex.equivRealProdCLM.symm ⁻¹' (Metric.ball 0 (1 / 2) \ {0}) := by
  ext z
  simp only [mem_inter_iff, mem_thricePuncturedSphereReal_iff, mem_ofPred_eq,
    fst_positiveEndCoord, endSign_zero, one_mul, mem_preimage, Set.mem_sdiff,
    Metric.mem_ball, dist_zero_right, mem_singleton_iff]
  -- Off the centre, the coordinate `s` of the end at `0` is positive exactly on `‖w‖ < 1/2`.
  have hiff (h0 : Complex.equivRealProdCLM.symm z ≠ 0) :
      0 < (zero.endCoord (Complex.equivRealProdCLM.symm z)).re ↔
        ‖Complex.equivRealProdCLM.symm z‖ < 1 / 2 := by
    have h := re_endCoord_le_iff (q := zero) (by decide) (r := 0)
      (w := Complex.equivRealProdCLM.symm z) (by rwa [endCenter_zero])
    rw [endCenter_zero, sub_zero, mul_zero, neg_zero, Real.exp_zero] at h
    rw [← not_le, h, not_le]
  constructor
  · rintro ⟨⟨h0, -⟩, hpos⟩
    exact ⟨(hiff h0).1 hpos, h0⟩
  · rintro ⟨hlt, h0⟩
    refine ⟨⟨h0, fun h1 ↦ ?_⟩, (hiff h0).2 hlt⟩
    rw [h1, norm_one] at hlt
    norm_num at hlt

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The area beyond the height `0` of the end at `0` is minus that of the cone of `u`.** Let `φ`
be a continuous two-form and `u` a map which is `C¹` on the capped surface `ℂ ∖ {1}`. The part of
the pair of pants `S` beyond the height `0` of the end at `0` is the punctured disc
`0 < ‖w‖ < 1/2`, so the integral of `u^*φ` over it is minus the integral of `φ` over the cone of
`u` over the circle `‖w‖ = 1/2`, the end disc of the negative PSS plane at the height
`-(log 2) / (2π)`: that cone runs clockwise around the circle. -/
theorem setIntegral_pos_fst_positiveEndCoord_zero_eq_neg_rectangleIntegral
    {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u cappedDomain) :
    ∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord zero z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      -rectangleIntegral φ (u ∘ PSSPlane.negative.endDisc (-(Real.log 2 / (2 * π)))) (0, 0)
        (1, 1) := by
  have hρ := exp_two_pi_mul_neg_log_two
  -- The closed disc `‖w‖ ≤ 1/2` lies in the capped surface, so the area of the cone is minus the
  -- area of `u` over that disc.
  have hsub : Complex.equivRealProdCLM.symm ⁻¹'
      Metric.closedBall 0 (Real.exp (2 * π * -(Real.log 2 / (2 * π)))) ⊆ cappedDomain := by
    intro z hz
    rw [mem_cappedDomain]
    intro h1
    rw [hρ, mem_preimage, Metric.mem_closedBall, dist_zero_right, h1, norm_one] at hz
    norm_num at hz
  rw [rectangleIntegral_comp_endDisc hφ isOpen_cappedDomain hu _ hsub, PSSPlane.endSign_negative,
    neg_one_smul, neg_neg, hρ]
  rw [thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_zero,
    Complex.setIntegral_preimage_equivRealProdCLM_symm,
    Complex.setIntegral_preimage_equivRealProdCLM_symm]
  -- The punctured open disc and the closed disc differ by the null set `{0} ∪ {‖w‖ = 1/2}`.
  refine setIntegral_congr_set (Filter.eventuallyEqSet_iff.2 ?_)
  have h0 : ∀ᵐ w : ℂ, w ∉ ({0} : Set ℂ) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  have hs : ∀ᵐ w : ℂ, w ∉ Metric.sphere (0 : ℂ) (1 / 2) :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 _)
  filter_upwards [h0, hs] with w hw0 hws
  rw [mem_singleton_iff] at hw0
  rw [mem_sphere_iff_norm, sub_zero] at hws
  simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
    mem_singleton_iff]
  exact ⟨fun h ↦ h.1.le, fun h ↦ ⟨lt_of_le_of_ne h hws, hw0⟩⟩

/-- Along the output end recentred at `c ∈ [0, 1]`, far out, the circles lie in the capped surface:
for `R ≥ 1` the point `c + φ_∞(-R + i t)` is at distance more than `1` from `0`. -/
private theorem mem_cappedDomain_add_cylindricalEndLift_inf {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    Complex.equivRealProdCLM (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)) ∈
      cappedDomain := by
  rw [mem_cappedDomain, ContinuousLinearEquiv.symm_apply_apply]
  intro h
  have hnorm : ‖inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)‖ = 2 * Real.exp (2 * π * R) := by
    simpa [endCenter_inf, endScale_inf] using
      norm_cylindricalEndLift_sub_endCenter inf (↑(-R) + ↑t * Complex.I)
  have hle := norm_sub_le ((c : ℂ) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)) (c : ℂ)
  rw [add_sub_cancel_left, h, norm_one, Complex.norm_real, Real.norm_of_nonneg hc₀,
    hnorm] at hle
  have h3 : Real.exp (2 * π) ≤ Real.exp (2 * π * R) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  linarith [Real.add_one_le_exp (2 * π), Real.two_le_pi]

end Floer

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ⊤ M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {L c : ℝ}

/-- **The energy identity of the input-exchange family capped at `0`, at its capped asymptotic
orbits.** Let `K_c` be the member `c ∈ [0, 1]` of the family capped at `0` along a neck of length
`L > 4`, for bounded period-one `C¹` Hamiltonians `H_q` on a finite-dimensional manifold with a
nondegenerate two-form `ω`. Let `u` be a map which is `C¹` on the capped surface `ℂ ∖ {1}`, whose
loops `t ↦ u(φ_1(R + i t))` along the input end at `1` and `t ↦ u(c + φ_∞(-R + i t))` along the
recentred output end converge pointwise to loops `x₁` and `x_∞` as `R → ∞`, and whose Floer energy
density for `K_c` and symplectic area density are integrable over `S`. Let `D₀` and `D₁` be `C¹`
maps of the plane which end at `s = 1` at the loops of `u` along the circles at height `0` of the
ends at `0` and `1` and share their seam. Then the energy of `u` is the area of the sphere glued
from `D₀` and the cone `u ∘ endDisc` of `u` over the circle `s = 0` of the end at `0`, plus the
asymptotic capped action of `x₁`, capped by `D₁` followed by `u` along its end, minus that of `x_∞`,
capped by the disc glued from `D₀` and `D₁` along `u` followed by `u` along the output end, minus
the integrated curvature. -/
theorem integral_floerEnergyDensity_cappedExchangePerturbation_eq_asymptoticCappedAction
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u cappedDomain) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart one (0, t))) {x₁ xinf : ℝ → M}
    (hx₁ : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      (rectangleIntegral ω.val D₀ (0, 0) (1, 1) -
          rectangleIntegral ω.val (u ∘ PSSPlane.negative.endDisc (-(Real.log 2 / (2 * π))))
            (0, 0) (1, 1)) +
        asymptoticCappedAction ω.val (H one) u one D₁ x₁ -
        asymptoticCappedAction ω.val (H inf) u inf (pairOfPantsGluedDisc D₀ D₁ u) xinf -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  have huS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal :=
    hu.mono fun z hz ↦ mem_cappedDomain.2 (mem_thricePuncturedSphereReal_iff.1 hz).2
  have hA' : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  have hφ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  -- The energy is the area plus the Hamiltonian terms at the asymptotic orbits minus the
  -- curvature; the area is that of the caps carried out along the ends, and the area beyond the
  -- height `0` of the end at `0` is minus that of the cone of `u`.
  rw [hω.integral_floerEnergyDensity_cappedExchangePerturbation hH hHs hB hL hc₀ hc₁ huS hx₁ hxinf
    hE hA]
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag]
  rw [setIntegral_eq_rectangleIntegral_pairOfPantsGluedDisc hφ huS hA' hD₀ hD₁ h₀₁ h₁₀ h₀ h₁,
    Puncture.sum_univ, setIntegral_pos_fst_positiveEndCoord_zero_eq_neg_rectangleIntegral hφ hu]
  simp only [asymptoticCappedAction_def, endSign_one, endSign_inf]
  ring

/-- The Hamiltonian terms along the circles of the output end recentred at `c ∈ [0, 1]` converge,
for a bounded continuous Hamiltonian and a map continuous on the capped surface whose loops there
converge pointwise. -/
private theorem tendsto_intervalIntegral_add_cylindricalEndLift_inf (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Hq : ℝ → M → ℝ} (hHc : Continuous (uncurry Hq)) {B : ℝ} (hB : ∀ t x, |Hq t x| ≤ B)
    {u : ℝ × ℝ → M} (hu : ContinuousOn u cappedDomain) {xinf : ℝ → M}
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf t))) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, Hq t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, Hq t (xinf t))) := by
  refine tendsto_intervalIntegral_comp_of_continuousOn (Φ := uncurry Hq) hHc
    (fun _ ↦ (Real.norm_eq_abs _).trans_le (hB _ _)) hu
    (y := fun (R : ℝ) (t : ℝ) ↦ Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))
    (Eventually.of_forall fun R ↦ Continuous.continuousOn ?_)
    (eventually_ge_atTop 1 |>.mono fun R hR t _ ↦
      mem_cappedDomain_add_cylindricalEndLift_inf hc₀ hc₁ hR t)
    fun t _ ↦ hxinf t
  exact Complex.equivRealProdCLM.continuous.comp (continuous_const.add
    ((inf.contDiff_cylindricalEndLift 0).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))

/-- The energy density of a Floer solution along the input-exchange family capped at `0`, for
tamed almost complex structures, a map `C¹` on the capped surface with converging end loops and
integrable area density, is integrable over `S`: it is nonnegative, and the Hamiltonian terms
along the two ends converge. -/
private theorem integrableOn_floerEnergyDensity_of_isComplexLinearMap_cappedExchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u cappedDomain) {x₁ xinf : ℝ → M}
    (hx₁ : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) thricePuncturedSphereReal := by
  have huS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal :=
    hu.mono fun z hz ↦ mem_cappedDomain.2 (mem_thricePuncturedSphereReal_iff.1 hz).2
  have hHc (q : Puncture) := (hHs q).continuous
  have hh₁ : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H one t (u (Complex.equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, H one t (x₁ t))) := by
    simpa using tendsto_intervalIntegral_endLoop hHc hB huS.continuousOn (q := one)
      fun t ↦ by simpa using hx₁ t
  exact hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation hH hHs hL hc₀ hc₁ huS hh₁
    (tendsto_intervalIntegral_add_cylindricalEndLift_inf hc₀ hc₁ (hHc inf) (hB inf)
      hu.continuousOn hxinf) (fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)) hA

/-- **The capped asymptotic actions along the input-exchange family capped at `0` are bounded
below.** Under the hypotheses of
`IsNondegenerate.integral_floerEnergyDensity_cappedExchangePerturbation_eq_asymptoticCappedAction`,
without integrability of the energy density, let `u` solve the Floer equation
`(du - X_{K_c})^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent spaces
`T_{u(z)} M` tamed by the two-form. Since the energy is nonnegative and the integrated curvature is
at most `B_0 + (B_0 + B_1 + B_∞)` in absolute value, the area of the sphere glued from `D₀` and the
cone of `u` plus the asymptotic capped action of the input minus that of the output, capped by the
disc glued from `D₀` and `D₁` along `u`, is at least `-(B_0 + (B_0 + B_1 + B_∞))`, uniformly in `c`
and in the neck length `L`. -/
theorem neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap_cappedExchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u cappedDomain) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart one (0, t))) {x₁ xinf : ℝ → M}
    (hx₁ : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    -(B zero + ∑ q, B q) ≤
      (rectangleIntegral ω.val D₀ (0, 0) (1, 1) -
          rectangleIntegral ω.val (u ∘ PSSPlane.negative.endDisc (-(Real.log 2 / (2 * π))))
            (0, 0) (1, 1)) +
        asymptoticCappedAction ω.val (H one) u one D₁ x₁ -
        asymptoticCappedAction ω.val (H inf) u inf (pairOfPantsGluedDisc D₀ D₁ u) xinf := by
  have hpos := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  rw [hω.integral_floerEnergyDensity_cappedExchangePerturbation_eq_asymptoticCappedAction hH hHs
    hB hL hc₀ hc₁ hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx₁ hxinf
    (integrableOn_floerEnergyDensity_of_isComplexLinearMap_cappedExchangePerturbation hω hH hHs
      hB hL hc₀ hc₁ hu hx₁ hxinf hA hJ hfloer) hA] at hpos
  linarith [(abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le hH hHs
    hB hL hc₀ hc₁ u thricePuncturedSphereReal)).1]

/-- **The energy cutoff along the input-exchange family capped at `0`, at its capped asymptotic
orbits.** Under the hypotheses of
`neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap_cappedExchangePerturbation`, the energy
of the Floer solution `u` is at most the area of the sphere glued from `D₀` and the cone of `u`,
plus the asymptotic capped action of the input minus that of the output, capped by the
disc glued from `D₀` and `D₁` along `u`, plus `B_0 + (B_0 + B_1 + B_∞)`, uniformly in `c` and in
the neck length `L`. So an upper bound on the capped actions bounds the energy. -/
theorem integral_floerEnergyDensity_cappedExchangePerturbation_le_asymptoticCappedAction_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u cappedDomain) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart one (0, t))) {x₁ xinf : ℝ → M}
    (hx₁ : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤
      (rectangleIntegral ω.val D₀ (0, 0) (1, 1) -
          rectangleIntegral ω.val (u ∘ PSSPlane.negative.endDisc (-(Real.log 2 / (2 * π))))
            (0, 0) (1, 1)) +
        asymptoticCappedAction ω.val (H one) u one D₁ x₁ -
        asymptoticCappedAction ω.val (H inf) u inf (pairOfPantsGluedDisc D₀ D₁ u) xinf +
        (B zero + ∑ q, B q) := by
  rw [hω.integral_floerEnergyDensity_cappedExchangePerturbation_eq_asymptoticCappedAction hH hHs
    hB hL hc₀ hc₁ hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx₁ hxinf
    (integrableOn_floerEnergyDensity_of_isComplexLinearMap_cappedExchangePerturbation hω hH hHs
      hB hL hc₀ hc₁ hu hx₁ hxinf hA hJ hfloer) hA]
  linarith [(abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le hH hHs
    hB hL hc₀ hc₁ u thricePuncturedSphereReal)).1]

end SmoothTwoForm.IsNondegenerate

end TauCeti
