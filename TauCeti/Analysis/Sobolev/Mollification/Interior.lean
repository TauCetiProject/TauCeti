/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Mollification.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Analysis.Distribution.TestFunction.Approximation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Interior mollification of domain Sobolev functions

A function and its weak derivative in `Lᵖ(Ω)`, for `1 ≤ p ≤ ∞`, can be extended by zero
and convolved with a smooth compactly supported kernel. Wherever the translated kernel
support lies inside `Ω`, the classical derivative of the mollification is the mollification
of the weak derivative. Zero extension need not preserve weak differentiability at the boundary;
the support condition ensures that no boundary term enters the identity.

`HasWeakFDerivOn.hasFDerivAt_indicator_convolution_right` states this for arbitrary kernels.
`HasWeakFDerivOn.hasFDerivAt_normed_convolution_indicator` and
`HasWeakFDerivOn.fderiv_normed_convolution_indicator` specialize to normalized smooth bumps
as the left factor of the convolution for the zero extension from an open cutoff `V ≤ Ω` whose
zero extensions of `u` and `U` are locally integrable.
`HasWeakFDerivOn.fderiv_normed_convolution_indicator_apply` restates this identity with `Lᵖ`
hypotheses on `Ω`, zero extension from `Ω`, and evaluation in a fixed direction.
`HasWeakFDerivOn.hasFDerivAt_normed_convolution` and
`HasWeakFDerivOn.fderiv_normed_convolution` transfer this identity to the actual convolution
`phi.normed mu ⋆ u` at any point `x` with `closedBall x phi.rOut ⊆ Omega`, complementing the
interior smoothness lemmas `MeasureTheory.LocallyIntegrableOn.contDiffAt_normed_convolution` and
`MeasureTheory.LocallyIntegrableOn.contDiffOn_normed_convolution` (re-exported via
`TauCeti.Analysis.Calculus.BumpFunction.Convolution`).
The vector-valued formulation applies to successive weak derivative fields when constructing
smooth local approximations in higher-order Sobolev spaces.

`HasWeakFDerivOn.exists_testFunction_convolution_normed` packages the mollifications of a compactly
supported field as test functions on `Ω` whose derivatives near the support are the mollifications
of the weak derivative; this approximates Sobolev test fields by smooth ones.

## References

L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.3.1.
-/

public section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution ENNReal Distributions

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {mu : Measure E} [SFinite mu] [IsLocallyFiniteMeasure mu]
  {Omega : Opens E} {u : E → F} {U : E → E →L[ℝ] F} {p q : ℝ≥0∞}

/-- If `U` is a weak derivative field of `u` on `Omega`, with `u ∈ Lᵖ(Omega)` and
`U ∈ L^q(Omega)` for `1 ≤ p, q ≤ ∞`, the convolution of the zero extension of `u` with a
smooth compactly supported kernel `rho` has derivative at `x` the convolution of the zero
extension of `U` with `rho`, whenever `x - tsupport rho ⊆ Omega`. -/
theorem HasWeakFDerivOn.hasFDerivAt_indicator_convolution_right
    [mu.IsAddLeftInvariant] (h : HasWeakFDerivOn mu Omega u U)
    (hu : MemLp u p (mu.restrict Omega)) (hU : MemLp U q (mu.restrict Omega))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (rho : E → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    HasFDerivAt
      (((Omega : Set E).indicator u) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, mu] rho)
      ((((Omega : Set E).indicator U) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F).flip, mu] rho) x) x := by
  have hu_ext : MemLp ((Omega : Set E).indicator u) p mu :=
    (memLp_indicator_iff_restrict (f := u) Omega.isOpen.measurableSet.nullMeasurableSet).2 hu
  have hU_ext : MemLp ((Omega : Set E).indicator U) q mu :=
    (memLp_indicator_iff_restrict (f := U) Omega.isOpen.measurableSet.nullMeasurableSet).2 hU
  exact h.indicator.hasFDerivAt_convolution_right (hu_ext.locallyIntegrable hp)
    (hU_ext.locallyIntegrable hq) rho hrho hrho_cpt x hx

/-- Where `x - tsupport rho ⊆ Omega`, the Fréchet derivative of the convolution of the zero
extension of `u` with `rho` equals the convolution of the zero extension of its weak derivative
field `U` with `rho`. The fields may have different integrability exponents `1 ≤ p, q ≤ ∞`. -/
theorem HasWeakFDerivOn.fderiv_indicator_convolution_right
    [mu.IsAddLeftInvariant] (h : HasWeakFDerivOn mu Omega u U)
    (hu : MemLp u p (mu.restrict Omega)) (hU : MemLp U q (mu.restrict Omega))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (rho : E → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    fderiv ℝ
      (((Omega : Set E).indicator u) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, mu] rho) x =
      (((Omega : Set E).indicator U) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F).flip, mu] rho) x :=
  (h.hasFDerivAt_indicator_convolution_right hu hU hp hq rho hrho hrho_cpt x hx).fderiv

omit [SFinite mu] [IsLocallyFiniteMeasure mu] in
/-- **Interior derivative of a normalized-bump mollification.** If `u` has weak Fréchet derivative
`U` on `Omega`, `V` is an open subset of `Omega` such that `(V : Set E).indicator u` and
`(V : Set E).indicator U` are locally integrable on the ambient space, and
`closedBall x phi.rOut ⊆ V`, then `phi.normed mu ⋆ V.indicator u` is Fréchet differentiable at `x`
with derivative `(phi.normed mu ⋆ V.indicator U) x`. -/
theorem HasWeakFDerivOn.hasFDerivAt_normed_convolution_indicator
    [FiniteDimensional ℝ E] [HasContDiffBump E] [mu.IsAddHaarMeasure]
    (h : HasWeakFDerivOn mu Omega u U) {V : Opens E} (hVΩ : V ≤ Omega)
    (huV : LocallyIntegrable ((V : Set E).indicator u) mu)
    (hUV : LocallyIntegrable ((V : Set E).indicator U) mu)
    (phi : ContDiffBump (0 : E)) {x : E} (hx : Metric.closedBall x phi.rOut ⊆ V) :
    HasFDerivAt (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] (V : Set E).indicator u)
      ((phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] (V : Set E).indicator U) x) x := by
  have h' := (h.mono hVΩ).indicator.hasFDerivAt_convolution_right huV hUV
    (phi.normed mu) phi.contDiff_normed phi.hasCompactSupport_normed x fun y hy => by
    apply hx
    rw [phi.tsupport_normed_eq] at hy
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      sub_zero] using hy
  simpa only [convolution_flip] using h'

omit [SFinite mu] [IsLocallyFiniteMeasure mu] in
/-- **Interior derivative identity for a normalized-bump mollification.** If `u` has weak Fréchet
derivative `U` on `Omega`, `V` is an open subset of `Omega` such that `(V : Set E).indicator u` and
`(V : Set E).indicator U` are locally integrable on the ambient space, and
`closedBall x phi.rOut ⊆ V`, then
`fderiv ℝ (phi.normed mu ⋆ V.indicator u) x = (phi.normed mu ⋆ V.indicator U) x`. -/
theorem HasWeakFDerivOn.fderiv_normed_convolution_indicator
    [FiniteDimensional ℝ E] [HasContDiffBump E] [mu.IsAddHaarMeasure]
    (h : HasWeakFDerivOn mu Omega u U) {V : Opens E} (hVΩ : V ≤ Omega)
    (huV : LocallyIntegrable ((V : Set E).indicator u) mu)
    (hUV : LocallyIntegrable ((V : Set E).indicator U) mu)
    (phi : ContDiffBump (0 : E)) {x : E} (hx : Metric.closedBall x phi.rOut ⊆ V) :
    fderiv ℝ (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] (V : Set E).indicator u) x =
      (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] (V : Set E).indicator U) x :=
  (h.hasFDerivAt_normed_convolution_indicator hVΩ huV hUV phi hx).fderiv

omit [SFinite mu] [IsLocallyFiniteMeasure mu] in
/-- **Mollifications of compactly supported Sobolev fields are test functions.** Let `u` be a
compactly supported `Lᵖ` field with weak derivative field `U ∈ L^q(Omega)`, `1 ≤ p, q`, and let
the closed `δ`-balls around the points of `K = cthickening δ (tsupport u)` lie in `Omega`. Then
for a normalized bump `phi` with `phi.rOut ≤ δ`, the mollification of `u` by `phi` is a test
function on `Omega` supported in `K`, whose derivative on `K` is the mollification of the zero
extension of `U`. -/
theorem HasWeakFDerivOn.exists_testFunction_convolution_normed
    [FiniteDimensional ℝ E] [HasContDiffBump E] [mu.IsAddHaarMeasure]
    (h : HasWeakFDerivOn mu Omega u U) (huc : HasCompactSupport u) (hu : MemLp u p mu)
    (hU : MemLp U q (mu.restrict Omega)) (hp : 1 ≤ p) (hq : 1 ≤ q) {δ : ℝ}
    (hball : ∀ x ∈ Metric.cthickening δ (tsupport u), Metric.closedBall x δ ⊆ Omega)
    (phi : ContDiffBump (0 : E)) (hphi : phi.rOut ≤ δ) :
    ∃ φ : 𝓓(Omega, F), ⇑φ = phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] u ∧
      tsupport φ ⊆ Metric.cthickening δ (tsupport u) ∧
      ∀ x ∈ Metric.cthickening δ (tsupport u), fderiv ℝ φ x =
        (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] (Omega : Set E).indicator U) x := by
  have hK'Omega : Metric.cthickening δ (tsupport u) ⊆ Omega := fun x hx =>
    hball x hx (Metric.mem_closedBall_self (phi.rOut_pos.le.trans hphi))
  obtain ⟨φ, hφ, hφs⟩ := (hu.locallyIntegrable hp).exists_testFunction_eq_normed_convolution
    huc.isCompact subset_rfl hK'Omega phi hphi
  refine ⟨φ, hφ, hφs, fun x hx => ?_⟩
  have huOmega : (Omega : Set E).indicator u = u :=
    indicator_eq_self.2 ((subset_tsupport u).trans
      ((Metric.self_subset_cthickening _).trans hK'Omega))
  have hu_loc : LocallyIntegrable ((Omega : Set E).indicator u) mu := by
    rw [huOmega]
    exact hu.locallyIntegrable hp
  have hU_loc : LocallyIntegrable ((Omega : Set E).indicator U) mu :=
    ((memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      hU).locallyIntegrable hq
  have := h.fderiv_normed_convolution_indicator le_rfl hu_loc hU_loc phi
    ((Metric.closedBall_subset_closedBall hphi).trans (hball x hx))
  rw [huOmega] at this
  rw [hφ]
  exact this

omit [SFinite mu] in
/-- At a point `x` with `closedBall x phi.rOut ⊆ Omega`, the derivative in a direction `e` of the
mollification `phi.normed mu ⋆ u` of the zero extension of `u`, with the bump on the left, is the
mollification of the zero extension of the weak directional derivative `fun y => U y e`. -/
theorem HasWeakFDerivOn.fderiv_normed_convolution_indicator_apply
    [FiniteDimensional ℝ E] [HasContDiffBump E] [mu.IsAddHaarMeasure] [mu.IsNegInvariant]
    (h : HasWeakFDerivOn mu Omega u U)
    (hu : MemLp u p (mu.restrict Omega)) (hU : MemLp U q (mu.restrict Omega))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (phi : ContDiffBump (0 : E)) {x : E}
    (hx : Metric.closedBall x phi.rOut ⊆ Omega) (e : E) :
    fderiv ℝ (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] (Omega : Set E).indicator u) x e =
      (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu]
        (Omega : Set E).indicator (fun y => U y e)) x := by
  have hu_loc : LocallyIntegrable ((Omega : Set E).indicator u) mu :=
    ((memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      hu).locallyIntegrable hp
  have hU_loc : LocallyIntegrable ((Omega : Set E).indicator U) mu :=
    ((memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      hU).locallyIntegrable hq
  have h1 := h.fderiv_normed_convolution_indicator le_rfl hu_loc hU_loc phi hx
  have hint := ((phi.hasCompactSupport_normed (μ := mu)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) phi.continuous_normed hU_loc) x
  rw [h1, convolution_def, convolution_def, ContinuousLinearMap.integral_apply hint]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : x - y ∈ (Omega : Set E)
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

omit [SFinite mu] [IsLocallyFiniteMeasure mu] in
/-- **Interior derivative of a normalized-bump mollification.** If `u` has weak Fréchet derivative
`U` on `Omega` and `closedBall x phi.rOut ⊆ Omega`, then `phi.normed mu ⋆ u` is Fréchet
differentiable at `x` with derivative `(phi.normed mu ⋆ U) x`. -/
theorem HasWeakFDerivOn.hasFDerivAt_normed_convolution
    [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure]
    (h : HasWeakFDerivOn mu Omega u U)
    (phi : ContDiffBump (0 : E)) {x : E} (hx : Metric.closedBall x phi.rOut ⊆ Omega) :
    HasFDerivAt (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] u)
      ((phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] U) x) x := by
  obtain ⟨δ, hδ, hδΩ⟩ :=
    (isCompact_closedBall x phi.rOut).exists_cthickening_subset_open Omega.isOpen hx
  let V : Opens E := ⟨Metric.thickening δ (Metric.closedBall x phi.rOut), Metric.isOpen_thickening⟩
  have hVc : IsCompact (closure (V : Set E)) :=
    (isCompact_closedBall x phi.rOut).isBounded.thickening.isCompact_closure
  have hVΩ : closure (V : Set E) ⊆ Omega :=
    (Metric.closure_thickening_subset_cthickening _ _).trans hδΩ
  have huV : LocallyIntegrable ((V : Set E).indicator u) mu :=
    ((h.locallyIntegrableOn.integrableOn_of_isCompact_closure hVc hVΩ).integrable_indicator
      V.isOpen.measurableSet).locallyIntegrable
  have hUV : LocallyIntegrable ((V : Set E).indicator U) mu :=
    ((h.locallyIntegrableOn_deriv.integrableOn_of_isCompact_closure hVc hVΩ).integrable_indicator
      V.isOpen.measurableSet).locallyIntegrable
  have hball_self : Metric.closedBall x phi.rOut ⊆ V := Metric.self_subset_thickening hδ _
  have hball : ∀ y ∈ Metric.ball x δ, Metric.ball y phi.rOut ⊆ V := fun y hy z hz =>
    Metric.mem_thickening_iff.2 ⟨z - y + x, Metric.ball_subset_closedBall (by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right] using hz),
      by simpa only [dist_eq_norm, show z - (z - y + x) = y - x by abel] using
        Metric.mem_ball.1 hy⟩
  have heq : (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] (V : Set E).indicator u) =ᶠ[
      nhds x] (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] u) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x hδ) fun y hy =>
      phi.normed_convolution_eq_of_eqOn fun _ hz => Set.indicator_of_mem (hball y hy hz) _
  have hUeq : (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] (V : Set E).indicator U) x =
      (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] U) x :=
    phi.normed_convolution_eq_of_eqOn fun _ hz =>
      Set.indicator_of_mem (hball x (Metric.mem_ball_self hδ) hz) _
  rw [← hUeq]
  exact (h.hasFDerivAt_normed_convolution_indicator (subset_closure.trans hVΩ) huV hUV phi
    hball_self).congr_of_eventuallyEq heq.symm

omit [SFinite mu] [IsLocallyFiniteMeasure mu] in
/-- **Interior derivative identity for a normalized-bump mollification.** If `u` has weak Fréchet
derivative `U` on `Omega` and `closedBall x phi.rOut ⊆ Omega`, then
`fderiv ℝ (phi.normed mu ⋆ u) x = (phi.normed mu ⋆ U) x`. -/
theorem HasWeakFDerivOn.fderiv_normed_convolution
    [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure]
    (h : HasWeakFDerivOn mu Omega u U)
    (phi : ContDiffBump (0 : E)) {x : E} (hx : Metric.closedBall x phi.rOut ⊆ Omega) :
    fderiv ℝ (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] u) x =
      (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] U) x :=
  (h.hasFDerivAt_normed_convolution phi hx).fderiv

end TauCeti
