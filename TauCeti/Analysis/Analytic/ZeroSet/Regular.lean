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
# Regular analytic zero sets

`IsRegularAnalyticZeroSet.exists_local_graph` uses the analytic inverse of the
complemented-kernel coordinate map to write a regular analytic zero set as a graph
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
  have hs : A.HasRightInverse := ⟨R, hR⟩
  have : CompleteSpace F := ContinuousLinearMap.HasLeftInverse.completeSpace ⟨A, hR⟩
  have hr : A.range = ⊤ := LinearMap.range_eq_top.2 hs.surjective
  have hc : K.ClosedComplemented := A.closedComplemented_ker_of_rightInverse R hR
  let e := A.implicitCoordEquiv hr hc
  have he (x : E) : e x = (A x, Classical.choose hc x) := A.implicitCoordEquiv_apply hr hc x
  let B (x : E) : F × K := (f x, Classical.choose hc (x - a))
  have hBx (x : E) : B x = (f x, (e (x - a)).2) := by simp only [B, he]
  have hd : HasStrictFDerivAt B (e : E →L[𝕜] F × K) a :=
    h.analyticAt.hasStrictFDerivAt.hasStrictFDerivAt_implicitCoord hr hc
  have hB : AnalyticAt 𝕜 B a := h.analyticAt.prod
    (((Classical.choose hc).analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  have hbase : B a = (f a, (0 : K)) := by simp only [B, sub_self, map_zero]
  let s (k : K) : F × K := (f a, k)
  let φ (k : K) := hd.localInverse B e a (s k)
  have hφan : AnalyticAt 𝕜 φ 0 :=
    (hbase ▸ hd.analyticAt_localInverse hB).comp (analyticAt_const.prod analyticAt_id)
  have hslice : Tendsto s (𝓝 0) (𝓝 (B a)) :=
    hbase.symm ▸ (continuous_const.prodMk continuous_id).tendsto 0
  let g (k : K) := (e (φ k - a)).1
  have hright : ∀ᶠ k in 𝓝 (0 : K), B (φ k) = s k := hslice.eventually hd.eventually_right_inverse
  have hcoords : ∀ᶠ k in 𝓝 (0 : K), e (φ k - a) = (g k, k) :=
    hright.mono fun k hk ↦
      have hsecond := congrArg Prod.snd ((hBx (φ k)).symm.trans hk)
      Prod.ext rfl hsecond
  refine ⟨e, g, fun x ↦ congrArg Prod.fst (he x),
    analyticAt_fst.comp ((e.analyticAt _).comp (hφan.sub analyticAt_const)), ?_, ?_, ?_⟩
  · have hφ0 : hd.localInverse B e a (f a, 0) = a := hbase ▸ hd.localInverse_apply_image
    simp only [g, φ, s, hφ0, sub_self, map_zero, Prod.fst_zero]
  · have hds := (hasFDerivAt_const (𝕜 := 𝕜) (f a) (0 : K)).prodMk (hasFDerivAt_id (0 : K))
    have hdi : HasFDerivAt (hd.localInverse B e a) (e.symm : F × K →L[𝕜] E) (f a, 0) :=
      hbase ▸ hd.to_localInverse.hasFDerivAt
    have hφ : HasFDerivAt φ K.subtypeL 0 := (hdi.comp 0 hds).congr_fderiv
      (DFunLike.ext _ _ fun k ↦ A.implicitCoordEquiv_symm_apply_zero_mk hr hc k)
    apply hφ.congr_of_eventuallyEq
    filter_upwards [hcoords] with k hk
    rw [← hk, e.symm_apply_apply, add_sub_cancel]
  · have hcont : Continuous fun x ↦ (e (x - a)).2 := by fun_prop
    have ht := hcont.tendsto' a (0 : K) (by simp only [sub_self, map_zero, Prod.snd_zero])
    filter_upwards [hd.eventually_left_inverse, ht.eventually hright, ht.eventually hcoords]
      with x hl hf hcoord
    refine h.eq_zero ▸ Iff.intro (fun hz ↦ ?_) (fun hg ↦ ?_)
    · have hφx : φ (e (x - a)).2 = x := by rwa [hBx x, hz] at hl
      exact (congrArg (fun y ↦ (e (y - a)).1) hφx).symm
    · have hφx : φ (e (x - a)).2 = x :=
        sub_left_inj.mp (e.injective (hcoord.trans (Prod.ext hg.symm rfl)))
      exact congrArg Prod.fst ((congrArg B hφx).symm.trans hf)

end TauCeti
