/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import TauCeti.Geometry.Manifold.Submersion.Split
import all Mathlib.Analysis.Calculus.Implicit -- for the complemented data projections
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Regular analytic zero sets

`IsRegularAnalyticZeroSet.exists_local_graph` uses the complemented-kernel implicit function
to write a regular analytic zero set as a graph over its derivative kernel.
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
  have hs : A.HasRightInverse := h.hasRightInverse_fderiv
  have : CompleteSpace F :=
    ContinuousLinearMap.HasLeftInverse.completeSpace ⟨A, hs.rightInverse_rightInverse⟩
  have hr : A.range = ⊤ := LinearMap.range_eq_top.2 hs.surjective
  have hc : K.ClosedComplemented :=
    A.closedComplemented_ker_of_rightInverse hs.rightInverse hs.rightInverse_rightInverse
  let e := A.implicitCoordEquiv hr hc
  have he (x : E) : e x = (A x, Classical.choose hc x) := A.implicitCoordEquiv_apply hr hc x
  have hd : HasStrictFDerivAt f A a := h.analyticAt.hasStrictFDerivAt
  let D := hd.implicitFunctionDataOfComplemented f A hr hc
  let φ := D.implicitFunction (f a)
  have hright : ∀ x, D.rightFun x = (e (x - a)).2 :=
    fun x ↦ (congrArg Prod.snd (he (x - a))).symm
  have hbase : D.prodFun D.pt = (f a, (0 : K)) := by
    rw [D.prodFun_apply, hright]
    simp only [D, HasStrictFDerivAt.implicitFunctionDataOfComplemented, sub_self, map_zero,
      Prod.snd_zero]
  have hDan : AnalyticAt 𝕜 D.implicitFunction.uncurry (D.prodFun D.pt) :=
    D.analyticAt_implicitFunction h.analyticAt
      (((Classical.choose hc).analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  rw [hbase] at hDan
  have hφan : AnalyticAt 𝕜 φ 0 :=
    hDan.comp (analyticAt_const.prod (analyticAt_id (z := (0 : K))))
  let g (k : K) := (e (φ k - a)).1
  have hslice : Tendsto (fun k : K ↦ (f a, k)) (𝓝 0) (𝓝 (D.prodFun D.pt)) := by
    rw [hbase]
    exact (continuous_const.prodMk continuous_id).tendsto 0
  refine ⟨e, g, fun x ↦ congrArg Prod.fst (he x),
    analyticAt_fst.comp ((e.analyticAt _).comp (hφan.sub analyticAt_const)), ?_, ?_, ?_⟩
  · have hφ0 : φ 0 = a := hd.implicitFunctionOfComplemented_apply_image hr hc
    simp only [g, hφ0, sub_self, map_zero, Prod.fst_zero]
  · have hφ : HasFDerivAt φ K.subtypeL 0 :=
      (hd.to_implicitFunctionOfComplemented hr hc).hasFDerivAt
    apply hφ.congr_of_eventuallyEq
    filter_upwards [hslice.eventually D.rightFun_implicitFunction] with k hk
    have hcoords : e (φ k - a) = (g k, k) :=
      Prod.ext rfl ((hright (φ k)).symm.trans hk)
    rw [← hcoords, e.symm_apply_apply, add_sub_cancel]
  · filter_upwards [D.leftFun_eq_iff_implicitFunction, D.rightFun_implicitFunction_eq_rightFun]
      with x hx hk
    have hx' : f x = f a ↔ φ ((e (x - a)).2) = x := by rwa [hright] at hx
    have hk' : (e (φ ((e (x - a)).2) - a)).2 = (e (x - a)).2 := by
      rw [hright, hright] at hk
      exact hk
    rw [← h.eq_zero, hx']
    exact ⟨fun hφx ↦ (congrArg (fun y ↦ (e (y - a)).1) hφx).symm,
      fun hg ↦ sub_left_inj.mp (e.injective (Prod.ext hg.symm hk'))⟩

end TauCeti
