/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Regular analytic zero sets

`IsRegularAnalyticZeroSet.exists_local_graph` uses Mathlib's
`HasStrictFDerivAt.implicitFunctionOfComplemented` to write a regular analytic zero set as a graph
over its derivative kernel.
Over `ℂ` this gives the local graph of a regular holomorphic zero set.
-/

public section

open Filter Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The map `f` presents a regular analytic zero set at `a` if it is analytic at `a`,
vanishes there, and is a differential submersion there (its derivative is split surjective). -/
structure IsRegularAnalyticZeroSet (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (f : E → F) (a : E) : Prop where
  /-- The defining map is analytic at the base point. -/
  analyticAt : AnalyticAt 𝕜 f a
  /-- The base point lies in the zero locus. -/
  eq_zero : f a = 0
  /-- The derivative at the base point is split surjective. -/
  isDiffSubmersionAt : IsDiffSubmersionAt 𝓘(𝕜, E) 𝓘(𝕜, F) f a

/-- The defining derivative of a regular analytic zero set admits a continuous right inverse. -/
theorem IsRegularAnalyticZeroSet.hasRightInverse_fderiv {f : E → F} {a : E}
    (h : IsRegularAnalyticZeroSet 𝕜 f a) : (fderiv 𝕜 f a).HasRightInverse :=
  isDiffSubmersionAt_iff_hasRightInverse_fderiv.mp h.isDiffSubmersionAt

/-- Over a complete field with finite-dimensional codomain, regularity is equivalent to
analyticity, vanishing, and surjectivity of the derivative. -/
theorem isRegularAnalyticZeroSet_iff_surjective_fderiv [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {f : E → F} {a : E} :
    IsRegularAnalyticZeroSet 𝕜 f a ↔
      AnalyticAt 𝕜 f a ∧ f a = 0 ∧ Function.Surjective (fderiv 𝕜 f a) := by
  rw [← isRegularPoint_iff_surjective_fderiv, ← isDiffSubmersionAt_iff_isRegularPoint]
  exact ⟨fun h ↦ ⟨h.analyticAt, h.eq_zero, h.isDiffSubmersionAt⟩,
    fun ⟨ha, hz, hs⟩ ↦ ⟨ha, hz, hs⟩⟩

/-- Near a regular analytic zero, the zeros of
`f` form the graph of an analytic map `g` over the derivative kernel. The graph parametrization
has derivative the kernel inclusion at zero, identifying its tangent space with that kernel.
The first coordinate is fixed by the derivative; the second depends on a choice of projection onto
the kernel, as in `ContinuousLinearMap.implicitCoordEquiv`. -/
theorem IsRegularAnalyticZeroSet.exists_local_graph [CompleteSpace E] {f : E → F} {a : E}
    (h : IsRegularAnalyticZeroSet 𝕜 f a) :
    ∃ (e : E ≃L[𝕜] F × (fderiv 𝕜 f a).ker) (g : (fderiv 𝕜 f a).ker → F),
      (∀ x, (e x).1 = fderiv 𝕜 f a x) ∧ AnalyticAt 𝕜 g 0 ∧ g 0 = 0 ∧
      HasFDerivAt (fun k ↦ a + e.symm (g k, k)) (fderiv 𝕜 f a).ker.subtypeL 0 ∧
      ∀ᶠ x in 𝓝 a, f x = 0 ↔ (e (x - a)).1 = g (e (x - a)).2 := by
  let A := fderiv 𝕜 f a
  let K := A.ker
  obtain ⟨R, hR⟩ := h.hasRightInverse_fderiv
  have : CompleteSpace F := ContinuousLinearMap.HasLeftInverse.completeSpace ⟨A, hR⟩
  have hr : A.range = ⊤ := LinearMap.range_eq_top.2 h.hasRightInverse_fderiv.surjective
  have hc : K.ClosedComplemented := A.closedComplemented_ker_of_rightInverse R hR
  let e := A.implicitCoordEquiv hr hc
  have he (x : E) : e x = (A x, Classical.choose hc x) := A.implicitCoordEquiv_apply hr hc x
  have hf : HasStrictFDerivAt f A a := h.analyticAt.hasStrictFDerivAt
  let c := hf.implicitToOpenPartialHomeomorphOfComplemented f A hr hc
  let φ := hf.implicitFunctionOfComplemented f A hr hc (f a)
  have hc_apply (x : E) : c x = (f x, (e (x - a)).2) := by
    rw [hf.implicitToOpenPartialHomeomorphOfComplemented_apply hr hc, he]
  have hφc : φ =ᶠ[𝓝 0] fun k ↦ c.symm (f a, k) :=
    hf.eventually_implicitFunctionOfComplemented_eq hr hc
  have hφan : AnalyticAt 𝕜 φ 0 := by
    have han := (hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm
      h.analyticAt.contDiffAt hr hc).analyticAt
    exact (han.comp (analyticAt_const.prod analyticAt_id)).congr hφc.symm
  have hslice : Tendsto (fun k : K ↦ (f a, k)) (𝓝 0) (𝓝 (f a, (0 : K))) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have hright : ∀ᶠ k in 𝓝 (0 : K), c (φ k) = (f a, k) := by
    filter_upwards [hφc, hslice.eventually (c.eventually_right_inverse
      (hf.mem_implicitToOpenPartialHomeomorphOfComplemented_target hr hc))] with k hk hi
    exact (congrArg c hk).trans hi
  let g (k : K) := (e (φ k - a)).1
  have hcoords : ∀ᶠ k in 𝓝 (0 : K), e (φ k - a) = (g k, k) :=
    hright.mono fun k hk ↦
      have hk₂ : (e (φ k - a)).2 = k := congrArg Prod.snd ((hc_apply (φ k)).symm.trans hk)
      Prod.ext rfl hk₂
  refine ⟨e, g, fun x ↦ congrArg Prod.fst (he x),
    analyticAt_fst.comp ((e.analyticAt _).comp (hφan.sub analyticAt_const)), ?_, ?_, ?_⟩
  · have hφ0 : φ 0 = a := hf.implicitFunctionOfComplemented_apply_image hr hc
    simp only [g, hφ0, sub_self, map_zero, Prod.fst_zero]
  · apply (hf.to_implicitFunctionOfComplemented hr hc).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hcoords] with k hk
    rw [← hk, e.symm_apply_apply, add_sub_cancel]
  · have hcont : Continuous fun x ↦ (e (x - a)).2 := by fun_prop
    have ht := hcont.tendsto' a (0 : K) (by simp only [sub_self, map_zero, Prod.snd_zero])
    have hleft : ∀ᶠ x in 𝓝 a,
        hf.implicitFunctionOfComplemented f A hr hc (f x) (c x).2 = x :=
      hf.eq_implicitFunctionOfComplemented hr hc
    filter_upwards [hleft, ht.eventually hright, ht.eventually hcoords] with x hleft hrightx hcoord
    refine ⟨fun hz ↦ ?_, fun hg ↦ ?_⟩
    · have hφx : φ (e (x - a)).2 = x := by
        rw [hc_apply x, hz.trans h.eq_zero.symm] at hleft
        exact hleft
      exact (congrArg (fun y ↦ (e (y - a)).1) hφx).symm
    · have hφx : φ (e (x - a)).2 = x :=
        sub_left_inj.mp (e.injective (hcoord.trans (Prod.ext hg.symm rfl)))
      rw [hφx, hc_apply x, h.eq_zero] at hrightx
      exact congrArg Prod.fst hrightx
end TauCeti
