/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.MeasureTheory.Group.TranslationDeriv

/-!
# Averages of derivatives along the orbits of a compact Lie group

Let a compact Lie group `G` act on a manifold `N` by a `C¹` action, and let `ξ` be an element of its
Lie algebra, with fundamental vector field `ξ_N`. Averaging a function over the orbits of `G` gives
an invariant function, which is constant along the flow of `ξ_N`; infinitesimally, the integral of
`df(ξ_N)` over every orbit is zero, for every differentiable function `f` from `N` to a real normed
space.

The integral is the Bochner integral, which is `0` for a function that is not integrable or takes
values in an incomplete space. It is an average in the ordinary sense when `V` is complete and
`a ↦ df(ξ_N)(a⁻¹ • y)` is integrable, as it is when `f` is `C¹` and `G` is compact.

## Main results

* `MeasureTheory.Measure.integral_mvfderiv_fundamentalVectorField_inv_smul_eq_zero`: the average of
  `df(ξ_N)` over an orbit is zero.
-/

public section

open MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [MulAction G N]
  [ContMDiffSMul I J 1 G N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The average of `df(ξ_N)` over an orbit vanishes.** Let a compact Lie group `G` act on `N` by a
`C¹` action, let `f` be a differentiable function from `N` to a real normed space and `ξ` an
element of the Lie algebra. The Bochner integral of `df(ξ_N)` over the orbit of `y`, against a
right-invariant finite measure on `G`, is zero: `df(ξ_N)` is the derivative of `f` along the flow
of `ξ_N`, which preserves the average of `f`. This is a vanishing average when the integrand is
integrable and the target is complete; otherwise the integral is `0` by convention. -/
theorem _root_.MeasureTheory.Measure.integral_mvfderiv_fundamentalVectorField_inv_smul_eq_zero
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsMulRightInvariant] {f : N → V}
    (hf : MDifferentiable J 𝓘(ℝ, V) f) (ξ : GroupLieAlgebra I G) (y : N) :
    ∫ a : G, mvfderiv J f (a⁻¹ • y) (fundamentalVectorField J ξ (a⁻¹ • y)) ∂ν = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  have horbit : Continuous fun a : G ↦ a⁻¹ • y :=
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := J) (n := 1) y).continuous.comp
      continuous_inv
  have hexp : Continuous fun t : ℝ ↦ (mulInvariantExp (t • ξ) : G)⁻¹ :=
    (contMDiff_mulInvariantExp_smul ξ).continuous.inv
  have hint : Integrable (fun a : G ↦ f (a⁻¹ • y)) ν :=
    (hf.continuous.comp horbit).integrable_of_hasCompactSupport (.of_compactSpace _)
  -- `df(ξ_N)` as a function on `N`, so that it can be rewritten along equal points.
  let g : N → V := fun z ↦ mvfderiv J f z (fundamentalVectorField J ξ z)
  change ∫ a : G, g (a⁻¹ • y) ∂ν = 0
  refine integral_eq_zero_of_hasDerivAt_mul_right (F' := fun a ↦ g (a⁻¹ • y)) hexp.measurable hint
    (.of_forall fun a t _ ↦ ?_)
  have h := Manifold.hasDerivAt_comp_curve (hf (mulInvariantExp (t • ξ) • a⁻¹ • y))
    (ξ.isMIntegralCurve_mulInvariantExp_smul_smul (a⁻¹ • y)
      (fun _ ↦ (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := J) (n := 1) _).mdifferentiable
        one_ne_zero 1) t)
  -- `(a exp(t ξ)⁻¹)⁻¹ • y = exp(t ξ) • a⁻¹ • y` runs along the flow of `ξ_N`.
  have hcurve (s : ℝ) : (a * (mulInvariantExp (s • ξ) : G)⁻¹)⁻¹ • y =
      mulInvariantExp (s • ξ) • a⁻¹ • y := by rw [mul_inv_rev, inv_inv, mul_smul]
  simp only [hcurve]
  exact h

end TauCeti
