/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import TauCeti.Analysis.Convolution.Jensen
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.MeasureTheory.Measure.Haar.IntegralUnique
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Mollification of weakly differentiable functions

This file proves the identity at the heart of mollification in Sobolev spaces. If `u'` is the
weak derivative of `u` in the direction `v` on an open domain and `rho` is smooth with compact
support, then

`D_v (u ⋆ rho) = u' ⋆ rho`

at every point `x` for which `x - tsupport rho` lies in the domain. The convolved function
(and, for the Fréchet form, its weak derivative field) is assumed locally integrable on the
whole space; zero extensions of domain `Lᵖ` functions satisfy this assumption. No weak
derivative identity outside the domain is required.

The derivative identities hold for functions with values in an arbitrary real Banach space and
for any s-finite, left-invariant measure on a real normed space, such as an additive Haar measure.
The Jensen corollary below needs only left invariance: its probability kernel makes the space
finite-dimensional and the measure an additive Haar measure.

This identity applies successively to the derivative fields of a Sobolev function, and is the
analytic input to local smooth approximation and Meyers--Serrin density. Combined with Jensen's
inequality for convolution (`ConvexOn.lintegral_ofReal_map_norm_convolution_le`), it shows that
mollifying by a probability kernel does not increase a convex integral `∫ Φ(‖Du‖)` of the
gradient, which is the form in which superlinear bounds from de la Vallée Poussin's criterion
pass to mollifications.

## Main statements

* `TauCeti.HasWeakLineDerivOn.hasLineDerivAt_convolution_right`: convolution by a smooth,
  compactly supported scalar kernel turns a local weak directional derivative into the
  corresponding classical directional derivative.
* `TauCeti.HasWeakFDerivOn.hasFDerivAt_convolution_right`: the Fréchet form, identifying the
  derivative with the convolution of the weak derivative field.
* `TauCeti.HasWeakLineDerivOn.convolution_eq_apply_fderiv_convolution`: mollification commutes
  with a weak derivative taken through a continuous linear map.
* `TauCeti.HasWeakLineDerivOn.lineDeriv_convolution_right` and
  `TauCeti.HasWeakFDerivOn.fderiv_convolution_right`: the corresponding derivative equations.
* `TauCeti.HasWeakFDerivOn.fderiv_convolution_left`: the Fréchet equation with the kernel on the
  left, `D (rho ⋆ u) = rho ⋆ U`, and `TauCeti.HasWeakFDerivOn.fderiv_convolution_left_sub`, which
  compares the mollification of another function `f` with it:
  `D (rho ⋆ (f - u)) = D (rho ⋆ f) - rho ⋆ U`.
* `TauCeti.HasWeakFDerivOn.lintegral_ofReal_map_norm_fderiv_convolution_le`: for a whole-space
  weak derivative and a smooth compactly supported probability kernel `rho`, Jensen's bound
  `∫ Φ(‖D(u ⋆ rho)‖) ≤ ∫ Φ(‖U‖)` for every `Φ` convex and monotone on `[0, ∞)`.

## References

L. C. Evans, *Partial Differential Equations*, Section 5.3.1, Theorem 1; L. C. Evans and
R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Section 4.1.1.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped ContDiff Convolution Distributions

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {mu : Measure E} [mu.IsAddLeftInvariant] [SFinite mu] {Omega : Opens E}

/-- A nonzero compactly supported continuous kernel makes `E` finite-dimensional, and then the
s-finite left-invariant measure `mu` is negation-invariant. -/
private theorem eq_zero_or_isNegInvariant {rho : E → ℝ} (hrho : Continuous rho)
    (hrho_cpt : HasCompactSupport rho) : rho = 0 ∨ mu.IsNegInvariant := by
  refine (hrho_cpt.eq_zero_or_finiteDimensional ℝ hrho).imp_right
    fun _ : FiniteDimensional ℝ E ↦ ?_
  have := FiniteDimensional.proper_real E
  exact Measure.isNegInvariant_of_isAddRightInvariant mu

/-- **A weak derivative commutes with convolution by a smooth compactly supported kernel.**
If `u'` is the weak derivative of `u` in the direction `v` on `Omega`, then the convolution of
`u` with `rho` has directional derivative `(u' ⋆ rho) x` in the direction `v` at every point `x`
whose translated kernel support `x - tsupport rho` is contained in `Omega`. -/
theorem HasWeakLineDerivOn.hasLineDerivAt_convolution_right {u u' : E → F} {v : E}
    (h : HasWeakLineDerivOn mu Omega u u' v) (hu : LocallyIntegrable u mu)
    (rho : E → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    HasLineDerivAt ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) ((u' ⋆[(lsmul ℝ ℝ).flip, mu] rho) x) x v := by
  have hweak := h.integral_lineDeriv_smul_eq_neg_integral_smul
    (reflectTranslateTestFunction rho x hrho hrho_cpt hx)
  simp only [lineDeriv_reflectTranslateTestFunction, reflectTranslateTestFunction_apply, neg_smul,
    integral_neg, neg_inj] at hweak
  convert (hrho_cpt.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hu
    (hrho.of_le (by simp)) x).hasLineDerivAt v using 1
  rw [convolution_precompR_apply (lsmul ℝ ℝ).flip hu (hrho_cpt.fderiv ℝ)
    (hrho.continuous_fderiv (by simp)) x v]
  simpa only [convolution_def, flip_apply, lsmul_apply] using hweak.symm

/-- The directional derivative of a convolution with a smooth compactly supported kernel is the
convolution of the weak directional derivative with that kernel. -/
theorem HasWeakLineDerivOn.lineDeriv_convolution_right {u u' : E → F} {v : E}
    (h : HasWeakLineDerivOn mu Omega u u' v) (hu : LocallyIntegrable u mu)
    (rho : E → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    lineDeriv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) x v = (u' ⋆[(lsmul ℝ ℝ).flip, mu] rho) x :=
  (h.hasLineDerivAt_convolution_right hu rho hrho hrho_cpt x hx).lineDeriv

/-- **Mollification commutes with a weak derivative taken through a continuous linear map.** Let
`U` be locally integrable, let `y ↦ L (U y)` have weak derivative `U'` on `Omega`, and let `rho` be
a smooth compactly supported kernel with `x - tsupport rho ⊆ Omega`. Then the mollification
`g = rho ⋆ U` satisfies `(rho ⋆ U') x = L (∂_v g x)`. -/
theorem HasWeakLineDerivOn.convolution_eq_apply_fderiv_convolution [CompleteSpace F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : F →L[ℝ] G} {U : E → F} {U' : E → G} {v : E}
    (hind : HasWeakLineDerivOn mu Omega (fun y ↦ L (U y)) U' v) (hU : LocallyIntegrable U mu)
    {rho : E → ℝ} (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) {x : E}
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    (rho ⋆[lsmul ℝ ℝ, mu] U') x = L (fderiv ℝ (rho ⋆[lsmul ℝ ℝ, mu] U) x v) := by
  rcases eq_zero_or_isNegInvariant (mu := mu) hrho.continuous hrho_cpt with rfl | _
  · simp
  have := hind.completeSpace
  set g := rho ⋆[lsmul ℝ ℝ, mu] U with hg_def
  have hgd : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hrho_cpt.contDiff_convolution_left _ (hrho.of_le (by simp)) hU :
      ContDiff ℝ 1 g).differentiable one_ne_zero x).hasFDerivAt
  -- `L ∘ g` is the mollification of `L ∘ U`, so its derivative is the mollification of `U'`.
  have hLg : (fun y ↦ L (g y)) = (fun y ↦ L (U y)) ⋆[(lsmul ℝ ℝ).flip, mu] rho := by
    ext1 y
    rw [convolution_flip, hg_def,
      L.convolution_lsmul_comp_comm (hrho_cpt.convolutionExists_left _ hrho.continuous hU y)]
  have h₁ : HasLineDerivAt ℝ (fun y ↦ L (g y)) ((U' ⋆[(lsmul ℝ ℝ).flip, mu] rho) x) x v := by
    rw [hLg]
    exact hind.hasLineDerivAt_convolution_right
      (fun y ↦ L.integrableAtFilter_comp (hU y)) rho hrho hrho_cpt x hx
  rw [← convolution_flip]
  exact h₁.unique ((L.hasFDerivAt.comp x hgd).hasLineDerivAt v)

/-- **The Fréchet derivative of a mollification is the mollification of the weak derivative.**
If `U` is a weak derivative field of `u` on `Omega` and both are locally integrable on the whole
space, the convolution of `u` with a smooth compactly supported scalar kernel `rho` has derivative
`(U ⋆ rho) x` at every point `x` whose translated kernel support `x - tsupport rho` lies in
`Omega`. -/
theorem HasWeakFDerivOn.hasFDerivAt_convolution_right {u : E → F} {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn mu Omega u U) (hu : LocallyIntegrable u mu)
    (hU : LocallyIntegrable U mu) (rho : E → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    HasFDerivAt (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) ((U ⋆[(lsmul ℝ ℝ).flip, mu] rho) x) x := by
  have hd := hrho_cpt.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hu (hrho.of_le (by simp)) x
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  refine ((hd.hasLineDerivAt v).unique ((h.hasWeakLineDerivOn v).hasLineDerivAt_convolution_right
    hu rho hrho hrho_cpt x hx)).trans ?_
  have hInt := (hrho_cpt.convolutionExists_right (lsmul ℝ ℝ).flip hU hrho.continuous x).integrable
  simp only [convolution_def]
  rw [ContinuousLinearMap.integral_apply hInt]
  simp only [flip_apply, lsmul_apply, smul_apply]

/-- The Fréchet derivative of a convolution with a smooth compactly supported kernel is the
convolution of the weak Fréchet derivative field with that kernel. -/
theorem HasWeakFDerivOn.fderiv_convolution_right {u : E → F} {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn mu Omega u U) (hu : LocallyIntegrable u mu)
    (hU : LocallyIntegrable U mu) (rho : E → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    fderiv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) x = (U ⋆[(lsmul ℝ ℝ).flip, mu] rho) x :=
  (h.hasFDerivAt_convolution_right hu hU rho hrho hrho_cpt x hx).fderiv

/-- **The derivative of a mollification, with the kernel on the left.** This is
`TauCeti.HasWeakFDerivOn.fderiv_convolution_right` for `rho ⋆ u` instead of `u ⋆ rho`. -/
theorem HasWeakFDerivOn.fderiv_convolution_left {u : E → F}
    {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn mu Omega u U) (hu : LocallyIntegrable u mu)
    (hU : LocallyIntegrable U mu) (rho : E → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    fderiv ℝ (rho ⋆[lsmul ℝ ℝ, mu] u) x = (rho ⋆[lsmul ℝ ℝ, mu] U) x := by
  rcases eq_zero_or_isNegInvariant (mu := mu) hrho.continuous hrho_cpt with rfl | _
  · simp
  rw [← convolution_flip, h.fderiv_convolution_right hu hU rho hrho hrho_cpt x hx,
    convolution_flip]

/-- **The derivative of the mollification of a difference.** If `U` is a weak derivative field of
`u` on `Omega`, then `D (rho ⋆ (f - u)) = D (rho ⋆ f) - rho ⋆ U` at every point `x` whose
translated kernel support `x - tsupport rho` lies in `Omega`. The function `f` is only locally
integrable. So a bound on the derivative of `rho ⋆ (f - u)` compares the derivative of `rho ⋆ f`
with the mollified weak derivative of `u`. -/
theorem HasWeakFDerivOn.fderiv_convolution_left_sub {u f : E → F}
    {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn mu Omega u U) (hu : LocallyIntegrable u mu)
    (hU : LocallyIntegrable U mu) (hf : LocallyIntegrable f mu) (rho : E → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (x : E)
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    fderiv ℝ (rho ⋆[lsmul ℝ ℝ, mu] (f - u)) x =
      fderiv ℝ (rho ⋆[lsmul ℝ ℝ, mu] f) x - (rho ⋆[lsmul ℝ ℝ, mu] U) x := by
  rcases eq_zero_or_isNegInvariant (mu := mu) hrho.continuous hrho_cpt with rfl | _
  · simp
  have hd {g : E → F} (hg : LocallyIntegrable g mu) :
      DifferentiableAt ℝ (rho ⋆[lsmul ℝ ℝ, mu] g) x :=
    (hrho_cpt.hasFDerivAt_convolution_left _ (hrho.of_le (by simp)) hg x).differentiableAt
  rw [(hrho_cpt.convolutionExists_left _ hrho.continuous hf).distrib_sub
    (hrho_cpt.convolutionExists_left _ hrho.continuous hu), fderiv_sub (hd hf) (hd hu),
    h.fderiv_convolution_left hu hU rho hrho hrho_cpt x hx]

omit [SFinite mu] in
/-- **Jensen's bound for the gradient of a mollification.** If `U` is a weak derivative field of
`u` on the whole space and `rho` is a smooth compactly supported probability kernel, then
`∫ Φ(‖D(u ⋆ rho)‖) ≤ ∫ Φ(‖U‖)` for every `Φ` convex and monotone on `[0, ∞)`, in extended
nonnegative form. The existence of `rho` makes `E` finite-dimensional and `mu` a Haar measure, so
neither is assumed. -/
theorem HasWeakFDerivOn.lintegral_ofReal_map_norm_fderiv_convolution_le
    {u : E → F} {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn mu ⊤ u U) {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) (hΦm : MonotoneOn Φ (Set.Ici 0)) {rho : E → ℝ}
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (hrho0 : 0 ≤ᵐ[mu] rho)
    (hrho1 : ∫ x, rho x ∂mu = 1) :
    ∫⁻ x, ENNReal.ofReal (Φ ‖fderiv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) x‖) ∂mu ≤
      ∫⁻ x, ENNReal.ofReal (Φ ‖U x‖) ∂mu := by
  have hrho_int : ∫ x, rho x ∂mu ≠ 0 := hrho1 ▸ one_ne_zero
  have := (hrho_cpt.eq_zero_or_finiteDimensional ℝ hrho.continuous).resolve_left
    fun h0 ↦ hrho_int (by simp [h0])
  have := Measure.isAddHaarMeasure_of_integral_ne_zero hrho.continuous
    hrho_cpt.isCompact.isLindelof hrho_int
  have hu : LocallyIntegrable u mu :=
    locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn)
  have hU : LocallyIntegrable U mu :=
    locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn_deriv)
  have hfderiv : fderiv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) = rho ⋆[lsmul ℝ ℝ, mu] U := by
    ext1 x
    rw [convolution_flip, h.fderiv_convolution_left hu hU rho hrho hrho_cpt x fun _ _ => trivial]
  rw [hfderiv]
  exact hΦ.lintegral_ofReal_map_norm_convolution_le hΦm hrho0 hrho1 hU.aestronglyMeasurable

end TauCeti
