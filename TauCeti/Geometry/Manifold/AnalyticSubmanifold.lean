/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Analytic submanifolds: local graphs of regular zero sets

`IsRegularAnalyticZeroSet.exists_local_graph` applies the analytic inverse function theorem in
implicit coordinates to write a regular analytic zero set as a graph over its derivative kernel.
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
  -- Use the splitting to take the target and kernel as coordinates.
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
  let ψ (x : E) := (f x, (e (x - a)).2)
  have hd : HasStrictFDerivAt ψ (e : E →L[𝕜] F × K) a := by
    simpa only [ψ, he] using h.analyticAt.hasStrictFDerivAt.hasStrictFDerivAt_implicitCoord hr hc
  have ha : ψ a = (f a, 0) := by simp only [ψ, sub_self, map_zero, Prod.snd_zero]
  -- Invert the analytic coordinates and restrict to the slice at the defining value.
  let φ := hd.localInverse ψ e a ∘ (Prod.mk (f a) : K → F × K)
  have hψ : AnalyticAt 𝕜 ψ a := h.analyticAt.prod
    (analyticAt_snd.comp ((e.analyticAt _).comp (analyticAt_id.sub analyticAt_const)))
  have han := ((ha ▸ hd.analyticAt_localInverse hψ)).comp
    (analyticAt_const.prod (analyticAt_id (z := (0 : K))))
  -- The inverse preserves the kernel coordinate; its first linear coordinate defines the graph.
  let g (k : K) := (e (φ k - a)).1
  have hgraph : ∀ᶠ k in 𝓝 (0 : K), f (φ k) = f a ∧ e (φ k - a) = (g k, k) := by
    have ht := ((continuous_const : Continuous fun _ : K ↦ f a).prodMk continuous_id).tendsto 0
    filter_upwards [ht.eventually (ha ▸ hd.eventually_right_inverse)] with k hk
    exact ⟨congrArg Prod.fst hk, Prod.ext rfl (congrArg Prod.snd hk : (e (φ k - a)).2 = k)⟩
  refine ⟨e, g, fun x ↦ congrArg Prod.fst (he x),
    analyticAt_fst.comp ((e.analyticAt _).comp (han.sub analyticAt_const)), ?_, ?_, ?_⟩
  · simp only [g, φ, Function.comp_apply, ← ha, hd.localInverse_apply_image, sub_self, map_zero,
      Prod.fst_zero]
  · have hi := ha ▸ hd.to_localInverse.hasFDerivAt
    have hφ : HasFDerivAt φ K.subtypeL 0 := by
      have hlin : e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝕜 F K) =
          K.subtypeL := by ext k; exact A.implicitCoordEquiv_symm_apply_zero_mk hr hc k
      simpa only [hlin] using hi.comp 0 (hasFDerivAt_prodMk_right (𝕜 := 𝕜) (f a) (0 : K))
    apply hφ.congr_of_eventuallyEq
    filter_upwards [hgraph] with k hk
    rw [← hk.2, e.symm_apply_apply, add_sub_cancel]
  · -- The two local inverse identities identify the graph with the zero locus.
    have hker : Continuous fun x ↦ (e (x - a)).2 := by fun_prop
    filter_upwards [hd.eventually_left_inverse,
      (hker.tendsto' a 0 (by simp)).eventually hgraph] with x hx hg
    rw [← h.eq_zero]
    refine ⟨fun hz ↦ ?_, fun hgx ↦ ?_⟩
    · have hx' : φ (e (x - a)).2 = x := by simpa only [ψ, φ, Function.comp_apply, hz] using hx
      rw [← hx', hg.2]
    · have hφx : φ (e (x - a)).2 = x :=
        sub_left_inj.mp (e.injective (hg.2.trans (Prod.ext hgx.symm rfl)))
      exact hφx ▸ hg.1

end TauCeti
