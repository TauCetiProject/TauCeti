/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import TauCeti.Analysis.Convolution.Jensen
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.Translation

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
The Jensen corollary below also assumes that the measure is negation-invariant and that the space
is second countable, as holds for an additive Haar measure on a finite-dimensional space.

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
* `TauCeti.HasWeakFDerivOn.lintegral_ofReal_map_norm_fderiv_convolution_le`: for a whole-space
  weak derivative and a smooth compactly supported probability kernel `rho`, Jensen's bound
  `∫ Φ(‖D(u ⋆ rho)‖) ≤ ∫ Φ(‖U‖)` for every `Φ` convex and monotone on `[0, ∞)`, for a
  negation-invariant measure on a second-countable space.
* `TauCeti.HasWeakFDerivOn.exists_ae_eq_const`: a locally integrable function on a
  finite-dimensional space whose weak derivative on the whole space vanishes is almost everywhere
  constant. Its mollifications have derivative `0`, so they are constants, and they converge to
  the function almost everywhere by Lebesgue's differentiation theorem.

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
theorem HasWeakLineDerivOn.convolution_eq_apply_fderiv_convolution [mu.IsNegInvariant]
    [CompleteSpace F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {L : F →L[ℝ] G} {U : E → F} {U' : E → G} {v : E}
    (hind : HasWeakLineDerivOn mu Omega (fun y ↦ L (U y)) U' v) (hU : LocallyIntegrable U mu)
    {rho : E → ℝ} (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) {x : E}
    (hx : ∀ y ∈ tsupport rho, x - y ∈ Omega) :
    (rho ⋆[lsmul ℝ ℝ, mu] U') x = L (fderiv ℝ (rho ⋆[lsmul ℝ ℝ, mu] U) x v) := by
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

/-- **Jensen's bound for the gradient of a mollification.** If `U` is a weak derivative field of
`u` on the whole space and `rho` is a smooth compactly supported probability kernel, then
`∫ Φ(‖D(u ⋆ rho)‖) ≤ ∫ Φ(‖U‖)` for every `Φ` convex and monotone on `[0, ∞)`, in extended
nonnegative form. -/
theorem HasWeakFDerivOn.lintegral_ofReal_map_norm_fderiv_convolution_le
    [SecondCountableTopology E] [mu.IsNegInvariant] {u : E → F} {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn mu ⊤ u U)
    (hu : LocallyIntegrable u mu) (hU : LocallyIntegrable U mu) {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) (hΦm : MonotoneOn Φ (Set.Ici 0)) {rho : E → ℝ}
    (hrho : ContDiff ℝ ∞ rho) (hrho_cpt : HasCompactSupport rho) (hrho0 : 0 ≤ᵐ[mu] rho)
    (hrho1 : ∫ x, rho x ∂mu = 1) :
    ∫⁻ x, ENNReal.ofReal (Φ ‖fderiv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) x‖) ∂mu ≤
      ∫⁻ x, ENNReal.ofReal (Φ ‖U x‖) ∂mu := by
  have hfderiv : fderiv ℝ (u ⋆[(lsmul ℝ ℝ).flip, mu] rho) = rho ⋆[lsmul ℝ ℝ, mu] U := by
    ext1 x
    rw [h.fderiv_convolution_right hu hU rho hrho hrho_cpt x fun _ _ => trivial, convolution_flip]
  rw [hfderiv]
  exact hΦ.lintegral_ofReal_map_norm_convolution_le hΦm hrho0 hrho1 hU.aestronglyMeasurable

/-! ### Functions with vanishing weak derivative -/

section Constant

omit [mu.IsAddLeftInvariant] [SFinite mu]

variable [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] [CompleteSpace F]

open Filter Topology in
/-- **A function with vanishing weak derivative on the whole space is almost everywhere
constant.** A locally integrable function on a finite-dimensional space whose weak derivative on
the whole space is `0` agrees almost everywhere with a constant. -/
theorem HasWeakFDerivOn.exists_ae_eq_const {u : E → F} (h : HasWeakFDerivOn mu ⊤ u 0)
    (hu : LocallyIntegrable u mu) : ∃ c : F, u =ᵐ[mu] fun _ ↦ c := by
  -- The bump functions of radii `1 / (n + 1)` and `2 / (n + 1)`.
  let φ : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨1 / (n + 1), 2 / (n + 1), by positivity, by gcongr; norm_num⟩
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2 |>.comp (tendsto_add_atTop_nat 1) |>.congr
      fun n ↦ by simp [φ]
  have h'φ : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n ↦ le_of_eq (by simp only [φ]; ring)
  -- Each mollification has derivative `0`, hence is constant.
  set g : ℕ → E → F := fun n ↦ (φ n).normed mu ⋆[lsmul ℝ ℝ, mu] u
  have hd (n : ℕ) (x : E) : HasFDerivAt (g n) (0 : E →L[ℝ] F) x := by
    have := h.hasFDerivAt_convolution_right hu (locallyIntegrable_const (μ := mu) 0)
      ((φ n).normed mu) (φ n).contDiff_normed (φ n).hasCompactSupport_normed x fun _ _ ↦ trivial
    rwa [zero_convolution, Pi.zero_apply, convolution_flip] at this
  have hconst (n : ℕ) (x : E) : g n x = g n 0 :=
    is_const_of_fderiv_eq_zero (fun y ↦ (hd n y).differentiableAt) (fun y ↦ (hd n y).fderiv) x 0
  have hae : ∀ᵐ x ∂mu, Tendsto (fun n ↦ g n 0) atTop (𝓝 (u x)) := by
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ h'φ hu]
      with x hx
    exact hx.congr fun n ↦ hconst n x
  have : (ae mu).NeBot := ae_neBot.2 (NeZero.ne mu)
  obtain ⟨x₀, hx₀⟩ := hae.exists
  exact ⟨u x₀, hae.mono fun x hx ↦ tendsto_nhds_unique hx hx₀⟩

end Constant

end TauCeti
