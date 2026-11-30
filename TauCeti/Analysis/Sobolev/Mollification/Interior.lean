/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Mollification.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import TauCeti.Analysis.Distribution.TestFunction.Approximation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Interior mollification of domain Sobolev functions

A function and its weak derivative in `Lᵖ(Ω)`, for `1 ≤ p ≤ ∞`, can be extended by zero
and convolved with a smooth compactly supported kernel. Wherever the translated kernel
support lies inside `Ω`, the classical derivative of the mollification is the mollification
of the weak derivative. Zero extension need not preserve weak differentiability at the boundary;
the support condition ensures that no boundary term enters the identity.

`HasWeakFDerivOn.hasFDerivAt_indicator_convolution_right` states this for arbitrary kernels.
`HasWeakFDerivOn.hasFDerivAt_indicator_convolution_normed` specializes to normalized smooth bumps,
with the geometric condition that the closed ball of the outer radius lies inside the domain.
`HasWeakFDerivOn.fderiv_normed_convolution_indicator_apply` restates the derivative identity in a
fixed direction, with the bump as the left factor of the convolution.
The vector-valued formulation applies to successive weak derivative fields when constructing
smooth local approximations in higher-order Sobolev spaces.

Mollifying along shrinking bumps approximates a field in `Lᵖ(Ω)` and its weak derivative
simultaneously, in `Lᵖ` of any set whose points keep a fixed distance from the complement of `Ω`,
by smooth fields (`HasWeakFDerivOn.exists_contDiff_tendsto_eLpNorm`).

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
/-- At any point `x` whose closed ball of radius `phi.rOut` lies in `Omega`, the mollification
of the zero extension of `u` by the normalized bump has derivative the mollification of the
zero extension of its weak derivative field `U`. -/
theorem HasWeakFDerivOn.hasFDerivAt_indicator_convolution_normed
    [FiniteDimensional ℝ E] [HasContDiffBump E] [mu.IsAddHaarMeasure]
    (h : HasWeakFDerivOn mu Omega u U)
    (hu : MemLp u p (mu.restrict Omega)) (hU : MemLp U q (mu.restrict Omega))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (phi : ContDiffBump (0 : E)) (x : E)
    (hx : Metric.closedBall x phi.rOut ⊆ Omega) :
    HasFDerivAt
      (((Omega : Set E).indicator u) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, mu] phi.normed mu)
      ((((Omega : Set E).indicator U) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F).flip, mu] phi.normed mu) x) x := by
  apply h.hasFDerivAt_indicator_convolution_right hu hU hp hq
    (phi.normed mu) phi.contDiff_normed phi.hasCompactSupport_normed x
  intro y hy
  apply hx
  rw [phi.tsupport_normed_eq] at hy
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
    sub_zero] using hy

omit [SFinite mu] [IsLocallyFiniteMeasure mu] in
/-- At a point `x` with `closedBall x phi.rOut ⊆ Omega`, the Fréchet derivative of the
mollification of the zero extension of `u` by the normalized bump equals the mollification
of the zero extension of its weak derivative field `U`. -/
theorem HasWeakFDerivOn.fderiv_indicator_convolution_normed
    [FiniteDimensional ℝ E] [HasContDiffBump E] [mu.IsAddHaarMeasure]
    (h : HasWeakFDerivOn mu Omega u U)
    (hu : MemLp u p (mu.restrict Omega)) (hU : MemLp U q (mu.restrict Omega))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (phi : ContDiffBump (0 : E)) (x : E)
    (hx : Metric.closedBall x phi.rOut ⊆ Omega) :
    fderiv ℝ
      (((Omega : Set E).indicator u) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, mu] phi.normed mu) x =
      (((Omega : Set E).indicator U) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F).flip, mu] phi.normed mu) x :=
  (h.hasFDerivAt_indicator_convolution_normed hu hU hp hq phi x hx).fderiv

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
  have := h.fderiv_indicator_convolution_normed (hu.restrict Omega) hU hp hq phi x
    ((Metric.closedBall_subset_closedBall hphi).trans (hball x hx))
  rw [huOmega, convolution_flip, convolution_flip] at this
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
  have h1 := h.fderiv_indicator_convolution_normed hu hU hp hq phi x hx
  rw [convolution_flip, convolution_flip] at h1
  have hloc : LocallyIntegrable ((Omega : Set E).indicator U) mu :=
    ((memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      hU).locallyIntegrable hq
  have hint := ((phi.hasCompactSupport_normed (μ := mu)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) phi.continuous_normed hloc) x
  rw [h1, convolution_def, convolution_def, ContinuousLinearMap.integral_apply hint]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : x - y ∈ (Omega : Set E)
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

omit [SFinite mu] [IsLocallyFiniteMeasure mu] in
open Filter Topology in
/-- **Simultaneous smooth `Lᵖ` approximation of a Sobolev field and its weak derivative.** If `u`
and its weak derivative `U` lie in `Lᵖ(Ω)`, `1 ≤ p < ∞`, and every point of a measurable set `V`
has its closed `ε`-ball inside `Ω`, then smooth fields `v n` converge to `u` in `Lᵖ(V)` while their
derivatives converge to `U` in `Lᵖ(V)`. The fields are mollifications of the zero extension of `u`
by bumps of outer radius at most `ε`. -/
theorem HasWeakFDerivOn.exists_contDiff_tendsto_eLpNorm [FiniteDimensional ℝ E]
    [HasContDiffBump E] [mu.IsAddHaarMeasure] [CompleteSpace F] (h : HasWeakFDerivOn mu Omega u U)
    (hu : MemLp u p (mu.restrict Omega)) (hU : MemLp U p (mu.restrict Omega)) (hp : 1 ≤ p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {V : Set E} (hVm : MeasurableSet V) {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ z ∈ V, Metric.closedBall z ε ⊆ Omega) :
    ∃ v : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (v n)) ∧
      (∀ n, MemLp (v n) p (mu.restrict V) ∧ MemLp (fderiv ℝ (v n)) p (mu.restrict V)) ∧
      Tendsto (fun n ↦ eLpNorm (v n - u) p (mu.restrict V)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fderiv ℝ (v n) - U) p (mu.restrict V)) atTop (𝓝 0) := by
  let ρ := ContDiffBump.shrinking (c := (0 : E)) hε
  have hρ := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) hε
  let u₀ := (Omega : Set E).indicator u
  let U₀ := (Omega : Set E).indicator U
  have hu₀ : MemLp u₀ p mu :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2 hu
  have hU₀ : MemLp U₀ p mu :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2 hU
  let v : ℕ → E → F := fun n ↦ (ρ n).normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] u₀
  let W : ℕ → E → E →L[ℝ] F := fun n ↦
    (ρ n).normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] U₀
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      (hu₀.locallyIntegrable hp)
  have hW (n : ℕ) : EqOn (fderiv ℝ (v n)) (W n) V := by
    intro z hz
    have h := h.fderiv_indicator_convolution_normed hu hU hp hp (ρ n) z
      ((Metric.closedBall_subset_closedBall (ContDiffBump.rOut_shrinking_le hε n)).trans
        (hball z hz))
    rwa [convolution_flip, convolution_flip] at h
  -- Almost every point of `V` lies in `Ω`, where both zero extensions are the original fields.
  have hVΩ : ∀ᵐ z ∂mu.restrict V, z ∈ (Omega : Set E) :=
    ae_restrict_of_forall_mem hVm fun z hz ↦ hball z hz (Metric.mem_closedBall_self hε.le)
  have huV : u₀ =ᵐ[mu.restrict V] u := hVΩ.mono fun _ hz ↦ indicator_of_mem hz _
  have hUV : U₀ =ᵐ[mu.restrict V] U := hVΩ.mono fun _ hz ↦ indicator_of_mem hz _
  have hV (n : ℕ) : fderiv ℝ (v n) =ᵐ[mu.restrict V] W n :=
    (ae_restrict_mem hVm).mono fun _ hz ↦ hW n hz
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hμ : mu.restrict V ≤ mu := Measure.restrict_le_self
  refine ⟨v, hv, fun n ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((Lp.memLp _).ae_eq (normedBumpLp_ae_eq_convolution hp_top (ρ n) hu₀)).mono_measure hμ
  · exact (((Lp.memLp _).ae_eq (normedBumpLp_ae_eq_convolution hp_top (ρ n) hU₀)).mono_measure
      hμ).ae_eq (hV n).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_normed_convolution_sub hp_top hρ hu₀) (fun _ ↦ zero_le) fun n ↦ ?_
    rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub huV.symm)]
    exact eLpNorm_mono_measure _ hμ
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_normed_convolution_sub hp_top hρ hU₀) (fun _ ↦ zero_le) fun n ↦ ?_
    rw [eLpNorm_congr_ae ((hV n).sub hUV.symm)]
    exact eLpNorm_mono_measure _ hμ

end TauCeti
