/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.Limit

/-!
# The energy of the input-exchange family at its capped asymptotic orbits

Graded commutativity of the pair-of-pants product is proved with the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, of perturbation data on the pair of
pants `S = ℂ ∖ {0, 1}`, whose output end is the end at `∞` recentred at `c`. The chain homotopy it
produces must have supported coefficients, and on a closed symplectic manifold this support is an
action bound for capped orbits. This file writes the energy identity of a member of the family
through capped actions of the asymptotic orbits, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit` does for the pair of pants, and
deduces the action bound and the energy cutoff, uniformly in `c`.

Let `u` be a map of `S` into a finite-dimensional manifold `M` with a nondegenerate two-form `ω`,
`C¹` on `S`, whose loops `t ↦ u(φ_q(R + i t))` along the circles of the input ends `q ∈ {0, 1}` and
`t ↦ u(c + φ_∞(-R + i t))` along the circles of the recentred output end converge pointwise to
loops `x_q` as `R → ∞`. Let `D₀` and `D₁` be discs of the loops of `u` along the input ends at
height `0` which share their seam, and cap the output by the disc
`TauCeti.Floer.pairOfPantsGluedDisc D₀ D₁ u` glued from them along `u`. The caps of the asymptotic
orbits are these discs followed by `u` along the whole end, and the capped actions are
`TauCeti.Floer.asymptoticCappedAction`.

* **The asymptotic orbits do not move under recentring.** The member `c` of the family is the
  pullback of the pair-of-pants datum along the diffeomorphism `Φ_c` of the plane
  (`TauCeti.Floer.exchangeMap`), which is the identity on the disc `‖w‖ ≤ 3`. The input ends beyond
  the height `0`, the core of `S` and the circle `‖w‖ = 2` of the output end at height `0` all lie
  in this disc, and `Φ_c` maps the part `‖w‖ > 2` of `S` beyond the height `0` of the output end
  onto itself. So the glued disc and the asymptotic capped actions of `u ∘ Φ_c` are those of `u`
  (`TauCeti.Floer.pairOfPantsGluedDisc_comp_exchangeMap`,
  `TauCeti.Floer.asymptoticCappedAction_comp_exchangeMap`): along the output end the area of
  `u ∘ Φ_c` beyond the height `0` is that of `u`, by the change of variables along `Φ_c`.
* **The energy identity.** If the Floer energy density and the symplectic area density of `u` are
  integrable over `S`, then

  `∫_S E = A_{H_0}(x_0, D₀ ⋆ u|_0) + A_{H_1}(x_1, D₁ ⋆ u|_1) - A_{H_∞}(x_∞, D ⋆ u|_∞)
    - ∫_S R_{K_c}(u)`

  for the disc `D` glued from `D₀` and `D₁` along `u`
  (`IsNondegenerate.integral_floerEnergyDensity_exchangePerturbation_eq_asymptoticCappedAction`
  in `TauCeti.SmoothTwoForm`). It is the identity of the pair of pants for `u ∘ Φ_c`, transported
  along `Φ_c`.
* **The action bound and the energy cutoff.** Let `u` solve the Floer equation for `K_c` with
  almost complex structures tamed by `ω`, with `|H_q| ≤ B_q`. Its energy is then integrable
  (`IsNondegenerate.integrableOn_floerEnergyDensity_exchangePerturbation` in
  `TauCeti.SmoothTwoForm`) and nonnegative, and its integrated curvature is at most
  `B₀ + B₁ + B_∞` in absolute value, so:
  - the action of the output, capped by the cap glued from the caps of the inputs, is at most the
    sum of the capped actions of the inputs plus `B₀ + B₁ + B_∞`
    (`IsNondegenerate.neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap_exchangePerturbation`
    in `TauCeti.SmoothTwoForm`), the action bound behind the support of the coefficients of the
    commutativity homotopy;
  - the energy is at most the capped actions of the inputs minus that of the output plus
    `B₀ + B₁ + B_∞`
  (`IsNondegenerate.integral_floerEnergyDensity_exchangePerturbation_le_asymptoticCappedAction_add`
    in `TauCeti.SmoothTwoForm`), the energy cutoff behind the compactness of the moduli spaces of
    the family contributing below a given action level.

  Both constants are those of the pair of pants and do not depend on `c`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and its energy
  estimate.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti

namespace Floer

variable {c : ℝ}

/-! ### The map `Φ_c` away from the output end -/

/-- Beyond the height `0` of an input end, points lie in the disc `‖w‖ < 3`. -/
private theorem norm_lt_three_of_pos_fst_positiveEndCoord {q : Puncture} (hq : q ≠ inf)
    {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord q z).1) :
    ‖Complex.equivRealProdCLM.symm z‖ < 3 := by
  have hsign : q.endSign = 1 := by
    cases q <;> simp_all
  rw [fst_positiveEndCoord, hsign, one_mul] at hz
  have hlt : ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ < 1 / 2 :=
    not_le.1 fun h ↦ (not_le.2 hz) (re_endCoord_nonpos_of_le_norm_sub_endCenter hq h)
  have h₁ := norm_add_le (Complex.equivRealProdCLM.symm z - q.endCenter) q.endCenter
  rw [sub_add_cancel] at h₁
  linarith [norm_endCenter_le_one q]

/-- On the circle `s = R ≥ 0` of an input end, `Φ_c` is the identity. -/
private theorem exchangeMap_endChart {q : Puncture} (hq : q ≠ inf) {R : ℝ} (hR : 0 ≤ R)
    (t : ℝ) : exchangeMap c (endChart q (R, t)) = endChart q (R, t) := by
  rw [endChart_mk, exchangeMap_cylindricalEndLift c hq hR]

/-- A point of `S` lies beyond the height `0` of the output end exactly when `‖w‖ > 2`. -/
private theorem mem_outputEnd_iff {z : ℝ × ℝ} :
    z ∈ thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1} ↔
      2 < ‖Complex.equivRealProdCLM.symm z‖ := by
  constructor
  · rintro ⟨hS, hz⟩
    simpa using (lt_fst_positiveEndCoord_inf_iff (r := 0)
      (mem_thricePuncturedSphereReal_iff.1 hS).1).1 hz
  · intro h
    have h0 : Complex.equivRealProdCLM.symm z ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at h
      linarith
    exact ⟨mem_thricePuncturedSphereReal_of_two_le_norm h.le,
      (lt_fst_positiveEndCoord_inf_iff (r := 0) h0).2 (by simpa using h)⟩

/-- For `0 ≤ c ≤ 1`, `Φ_c` maps the part of `S` beyond the height `0` of the output end, the
points with `‖w‖ > 2`, onto itself. -/
private theorem image_exchangeMap_outputEnd (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    exchangeMap c '' (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1}) =
      thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1} := by
  have h : thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1} =
      exchangeMap c ⁻¹' (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1}) := by
    ext y
    rw [mem_preimage, mem_outputEnd_iff, mem_outputEnd_iff]
    rcases le_or_gt ‖Complex.equivRealProdCLM.symm y‖ 3 with h₃ | h₃
    · rw [exchangeMap_of_norm_le h₃]
    · -- Off the disc `‖w‖ ≤ 3`, `Φ_c` moves points horizontally by at most `c ≤ 1`.
      have he : Complex.equivRealProdCLM.symm (exchangeMap c y) -
          Complex.equivRealProdCLM.symm y = (((exchangeMap c y).1 - y.1 : ℝ) : ℂ) := by
        simp only [Complex.equivRealProdCLM_symm_apply, snd_exchangeMap]
        push_cast
        ring
      have hd : ‖Complex.equivRealProdCLM.symm (exchangeMap c y) -
          Complex.equivRealProdCLM.symm y‖ ≤ 1 := by
        rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [le_fst_exchangeMap hc₀ y, fst_exchangeMap_le hc₀ y]
      have h₁ := norm_sub_norm_le (Complex.equivRealProdCLM.symm y)
        (Complex.equivRealProdCLM.symm (exchangeMap c y))
      rw [norm_sub_rev] at h₁
      exact iff_of_true (by linarith) (by linarith)
  conv_lhs => rw [h]
  exact image_preimage_eq _ (surjective_exchangeMap (abs_le.2 ⟨by linarith, hc₁⟩))

/-- **The glued disc does not change under `Φ_c`.** The core of the pair of pants and its output
cylinder lie in the disc `‖w‖ ≤ 2`, where `Φ_c` is the identity, so the disc glued from `D₀` and
`D₁` along `u ∘ Φ_c` is the one glued along `u`. -/
theorem pairOfPantsGluedDisc_comp_exchangeMap {M : Type*} (D₀ D₁ u : ℝ × ℝ → M) :
    pairOfPantsGluedDisc D₀ D₁ (u ∘ exchangeMap c) = pairOfPantsGluedDisc D₀ D₁ u := by
  have hcore : exchangeMap c ∘ pairOfPantsCoreChart = pairOfPantsCoreChart := funext fun z ↦ by
    refine exchangeMap_of_norm_le ?_
    have h := (truncation_subset_closedBall_sdiff_ball 0
      (pairOfPantsCoreChart_mem_preimage_truncation z)).1
    rw [Metric.mem_closedBall, dist_zero_right, mul_zero, Real.exp_zero, mul_one] at h
    linarith
  have hout : exchangeMap c ∘ pairOfPantsOutputCylinder = pairOfPantsOutputCylinder :=
    funext fun z ↦ exchangeMap_of_norm_le (by rw [norm_symm_pairOfPantsOutputCylinder]; norm_num)
  simp only [pairOfPantsGluedDisc_def, comp_assoc, hcore, hout]

section Manifold

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M]

/-- **The asymptotic capped actions do not change under `Φ_c`.** For `0 ≤ c ≤ 1` and a map `u`
which is `C¹` on `S`, the asymptotic capped action of a loop at an end of `S`, capped by a map `D`
followed by `u ∘ Φ_c` along the end, is the one capped by `D` followed by `u` along the end. On
the input ends `u ∘ Φ_c` agrees with `u` near every point beyond the height `0`; on the output end
the area of `u ∘ Φ_c` beyond the height `0` is that of `u`, since `Φ_c` maps that part of `S` onto
itself. -/
theorem asymptoticCappedAction_comp_exchangeMap (ω : SmoothTwoForm I M) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (q : Puncture)
    (D : ℝ × ℝ → M) (x : ℝ → M) :
    asymptoticCappedAction ω.val H (u ∘ exchangeMap c) q D x =
      asymptoticCappedAction ω.val H u q D x := by
  have hs : MeasurableSet (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1}) :=
    isOpen_thricePuncturedSphereReal.measurableSet.inter
      (measurableSet_lt measurable_const (measurable_positiveEndCoord q).fst)
  have harea : ∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1},
        ω.val ((u ∘ exchangeMap c) z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (0, 1)] =
      ∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1},
        ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
    rcases eq_or_ne q inf with rfl | hq
    · -- On the output end, change variables along `Φ_c`.
      have h := SmoothTwoForm.integral_area_image_exchangeMap ω hc₀ hc₁ hu hs inter_subset_left
      rw [image_exchangeMap_outputEnd hc₀ hc₁] at h
      simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using
        h.symm
    · -- On an input end, `Φ_c` is the identity near every point beyond the height `0`, so the
      -- area density of `u ∘ Φ_c` there is that of `u`, with Jacobian `1`.
      refine setIntegral_congr_fun hs fun z hz ↦ ?_
      have hz₃ := norm_lt_three_of_pos_fst_positiveEndCoord hq hz.2
      have h := ω.eval₂_mfderiv_comp_stdComplexLine
        ((contDiff_exchangeMap c).differentiable two_ne_zero z)
        (mdifferentiableAt_exchangeMap hc₀ hc₁ hu hz.1)
      rw [(exchangeMap_eventuallyEq_id hz₃).fderiv_eq, fderiv_id, exchangeMap_of_norm_le hz₃.le]
        at h
      simpa only [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul,
        SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using h
  rw [asymptoticCappedAction_def, asymptoticCappedAction_def, harea]

end Manifold

/-! ### The end loops of `u ∘ Φ_c` -/

/-- The loops of `u ∘ Φ_c` along the circles of the three ends of `S` are eventually those of `u`
along the circles of the input ends and of the output end recentred at `c`, so they converge to
the same limits. -/
private theorem tendsto_comp_exchangeMap_endChart {M : Type*} [TopologicalSpace M]
    {u : ℝ × ℝ → M} {x : Puncture → ℝ → M}
    (hx : ∀ q ≠ inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (x inf t)))
    (q : Puncture) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (u ∘ exchangeMap c) (endChart q (q.endSign * R, t))) atTop
      (𝓝 (x q t)) := by
  rcases eq_or_ne q inf with rfl | hq
  · refine (hxinf t).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [endSign_inf, neg_one_mul, endChart_mk, comp_apply,
      exchangeMap_cylindricalEndLift_inf c hR]
  · have hsign : q.endSign = 1 := by
      cases q <;> simp_all
    refine (hx q hq t).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    rw [hsign, one_mul, comp_apply, exchangeMap_endChart hq hR, endChart_mk]

end Floer

namespace SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ⊤ M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {c : ℝ}

/-- **The energy identity of the input-exchange family at its capped asymptotic orbits.** Let
`K_c` be the member `c ∈ [0, 1]` of the input-exchange family of bounded period-one `C¹`
Hamiltonians `H_q` on a finite-dimensional manifold with a nondegenerate two-form, and let `u` be a
map which is `C¹` on `S`, whose Floer energy density for `K_c` and symplectic area density are
integrable over `S`, and whose loops `t ↦ u(φ_q(R + i t))` along the circles of the input ends
`q ∈ {0, 1}` and `t ↦ u(c + φ_∞(-R + i t))` along the circles of the recentred output end converge
pointwise to loops `x_q` as `R → ∞`. Let `D₀` and `D₁` be `C¹` maps of the plane which end at
`s = 1` at the loops of `u` along the input ends `0` and `1` at height `0` and share their seam.
Then the energy of `u` is the asymptotic capped actions of the inputs `x₀`, `x₁`, capped by `D₀` and
`D₁` followed by `u` along their ends, minus that of the output `x_∞`, capped by the disc glued
from `D₀` and `D₁` along `u` followed by `u` along the output end, minus the integrated
curvature. For `c = 0` this is
`IsNondegenerate.integral_floerEnergyDensity_pairOfPantsPerturbation_eq_asymptoticCappedAction`.
-/
theorem IsNondegenerate.integral_floerEnergyDensity_exchangePerturbation_eq_asymptoticCappedAction
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q ≠ inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (x inf t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      asymptoticCappedAction ω.val (H zero) u zero D₀ (x zero) +
        asymptoticCappedAction ω.val (H one) u one D₁ (x one) -
        asymptoticCappedAction ω.val (H inf) u inf (pairOfPantsGluedDisc D₀ D₁ u) (x inf) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  have hK := contMDiffAt_exchangePerturbation_apply hH hHs c
  have hp := perturbationPullback_exchangeMap_exchangePerturbation (H := H) hc₀ hc₁
  -- Transport everything along `Φ_c`, which maps `S` onto itself, to the map `u ∘ Φ_c` and the
  -- pair-of-pants datum.
  have hv := contMDiffOn_comp_exchangeMap hc₀ hc₁ hu
  have hs := isOpen_thricePuncturedSphereReal.measurableSet
  have himage := image_exchangeMap_thricePuncturedSphereReal hc₀ hc₁
  rw [← himage] at hE hA
  have hEv := integrableOn_of_integrableOn_image_exchangeMap hc₀ hc₁ hs hE
    fun w hw ↦ ω.floerEnergyDensity_comp_exchangeMap hK hp hc₀ hc₁ hu hw
  have hAv := integrableOn_of_integrableOn_image_exchangeMap hc₀ hc₁ hs hA
    fun w hw ↦ ω.eval₂_mfderiv_comp_stdComplexLine
      ((contDiff_exchangeMap c).differentiable two_ne_zero w)
      (mdifferentiableAt_exchangeMap hc₀ hc₁ hu hw)
  -- The input caps end at the loops of `u ∘ Φ_c`, which are those of `u` near the inputs.
  have h₀v (t : ℝ) : D₀ (1, t) = (u ∘ exchangeMap c) (endChart zero (0, t)) := by
    rw [comp_apply, exchangeMap_endChart (by decide) le_rfl, h₀]
  have h₁v (t : ℝ) : D₁ (1, t) = (u ∘ exchangeMap c) (endChart one (0, t)) := by
    rw [comp_apply, exchangeMap_endChart (by decide) le_rfl, h₁]
  have key := hω.integral_floerEnergyDensity_pairOfPantsPerturbation_eq_asymptoticCappedAction hH
    hHs hB hv hD₀ hD₁ h₀₁ h₁₀ h₀v h₁v (tendsto_comp_exchangeMap_endChart hx hxinf) hEv hAv
  rw [pairOfPantsGluedDisc_comp_exchangeMap, asymptoticCappedAction_comp_exchangeMap ω hc₀ hc₁ hu,
    asymptoticCappedAction_comp_exchangeMap ω hc₀ hc₁ hu,
    asymptoticCappedAction_comp_exchangeMap ω hc₀ hc₁ hu] at key
  rw [← himage, ω.integral_floerEnergyDensity_image_exchangeMap hK hp hc₀ hc₁ hu hs subset_rfl,
    ω.integral_hamiltonianCurvature_image_exchangeMap hK hp hc₀ hc₁ u hs subset_rfl]
  exact key

/-- The energy density of a Floer solution along the input-exchange family whose end loops
converge is integrable over `S`. -/
private theorem IsNondegenerate.integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {x : Puncture → ℝ → M}
    (hx : ∀ q ≠ inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (x inf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal := by
  -- The Hamiltonian terms along the end circles of `u ∘ Φ_c` converge, and they are eventually
  -- those of `u` along the circles of the input ends and of the recentred output end.
  have hh (q : Puncture) := tendsto_intervalIntegral_endChart (hHs q).continuous (hB q)
    (contMDiffOn_comp_exchangeMap hc₀ hc₁ hu).continuousOn
    (tendsto_comp_exchangeMap_endChart hx hxinf q)
  refine hω.integrableOn_floerEnergyDensity_exchangePerturbation hH hHs hc₀ hc₁ hu hJ hfloer hA
    (h := fun q ↦ ∫ t in (0 : ℝ)..1, H q t (x q t)) (fun q hq ↦ (hh q).congr' ?_)
    ((hh inf).congr' ?_)
  · have hsign : q.endSign = 1 := by
      cases q <;> simp_all
    filter_upwards [eventually_ge_atTop 0] with R hR
    simp only [hsign, one_mul, comp_apply, endChart_mk, exchangeMap_cylindricalEndLift c hq hR]
  · filter_upwards [eventually_ge_atTop 1] with R hR
    simp only [endSign_inf, neg_one_mul, endChart_mk, comp_apply,
      exchangeMap_cylindricalEndLift_inf c hR]

/-- **The capped asymptotic actions along the input-exchange family are bounded below.** Under the
hypotheses of
`IsNondegenerate.integral_floerEnergyDensity_exchangePerturbation_eq_asymptoticCappedAction`,
without integrability of the energy density, let `u` solve the Floer equation
`(du - X_{K_c})^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent spaces
`T_{u(z)} M` tamed by the two-form. Since the energy is nonnegative and the integrated curvature is
at most `B₀ + B₁ + B_∞` in absolute value, the asymptotic capped actions of the inputs minus that of
the output, capped by the disc glued from the input caps along `u`, is at least
`-(B₀ + B₁ + B_∞)`, uniformly in `c`. -/
theorem IsNondegenerate.neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap_exchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q ≠ inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (x inf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    -∑ q, B q ≤
      asymptoticCappedAction ω.val (H zero) u zero D₀ (x zero) +
        asymptoticCappedAction ω.val (H one) u one D₁ (x one) -
        asymptoticCappedAction ω.val (H inf) u inf (pairOfPantsGluedDisc D₀ D₁ u) (x inf) := by
  have hpos := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  rw [hω.integral_floerEnergyDensity_exchangePerturbation_eq_asymptoticCappedAction hH hHs hB hc₀
    hc₁ hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx hxinf
    (hω.integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto hH hHs hB hc₀ hc₁ hu hx
      hxinf hA hJ hfloer) hA] at hpos
  linarith [(abs_le.1 (abs_setIntegral_hamiltonianCurvature_exchangePerturbation_le ω hH hHs hB
    hc₀ hc₁ u thricePuncturedSphereReal)).1]

/-- **The energy cutoff along the input-exchange family.** Under the hypotheses of
`IsNondegenerate.neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap_exchangePerturbation`,
the energy of the Floer solution `u` is at most the asymptotic capped actions of the inputs minus
that of the output, capped by the disc glued from the input caps along `u`, plus
`B₀ + B₁ + B_∞`, uniformly in `c`. -/
theorem
    IsNondegenerate.integral_floerEnergyDensity_exchangePerturbation_le_asymptoticCappedAction_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q ≠ inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (x inf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      asymptoticCappedAction ω.val (H zero) u zero D₀ (x zero) +
        asymptoticCappedAction ω.val (H one) u one D₁ (x one) -
        asymptoticCappedAction ω.val (H inf) u inf (pairOfPantsGluedDisc D₀ D₁ u) (x inf) +
        ∑ q, B q := by
  rw [hω.integral_floerEnergyDensity_exchangePerturbation_eq_asymptoticCappedAction hH hHs hB hc₀
    hc₁ hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx hxinf
    (hω.integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto hH hHs hB hc₀ hc₁ hu hx
      hxinf hA hJ hfloer) hA]
  linarith [(abs_le.1 (abs_setIntegral_hamiltonianCurvature_exchangePerturbation_le ω hH hHs hB
    hc₀ hc₁ u thricePuncturedSphereReal)).1]

end SmoothTwoForm

end TauCeti
