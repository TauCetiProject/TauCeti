/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Submersion.Split
import all Mathlib.Analysis.Calculus.Implicit
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Holomorphic submanifolds: local graphs of regular zero sets

`IsRegularHolomorphicZeroSet.localGraph` uses the analytic implicit function theorem to
write a regular holomorphic zero set as a graph over the kernel of its defining derivative.
-/

public section

open Filter Manifold Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The map `f` presents a regular holomorphic zero set at `a` if it is analytic at `a`,
vanishes there, and is a differential submersion there (its derivative is split surjective). -/
structure IsRegularHolomorphicZeroSet (f : E → F) (a : E) : Prop where
  /-- The defining map is analytic at the base point. -/
  analyticAt : AnalyticAt ℂ f a
  /-- The base point lies in the zero locus. -/
  eq_zero : f a = 0
  /-- The derivative at the base point is split surjective. -/
  isDiffSubmersionAt : IsDiffSubmersionAt 𝓘(ℂ, E) 𝓘(ℂ, F) f a

/-- For a finite-dimensional codomain, regularity is equivalent to analyticity, vanishing,
and surjectivity of the derivative. -/
@[simp]
theorem IsRegularHolomorphicZeroSet.iff_surjective_fderiv [FiniteDimensional ℂ F]
    {f : E → F} {a : E} :
    IsRegularHolomorphicZeroSet f a ↔
      AnalyticAt ℂ f a ∧ f a = 0 ∧ Function.Surjective (fderiv ℂ f a) := by
  rw [← isRegularPoint_iff_surjective_fderiv, ← isDiffSubmersionAt_iff_isRegularPoint]
  exact ⟨fun h ↦ ⟨h.analyticAt, h.eq_zero, h.isDiffSubmersionAt⟩,
    fun ⟨ha, hz, hs⟩ ↦ ⟨ha, hz, hs⟩⟩

/-- Near a regular holomorphic zero, the zeros of
`f` form the graph of an analytic map `g` over the derivative kernel. The graph parametrization
has derivative the kernel inclusion at zero, identifying its tangent space with that kernel.
The first coordinate is fixed by the derivative; the second depends on a choice of projection onto
the kernel, as in `ContinuousLinearMap.implicitCoordEquiv`. -/
theorem IsRegularHolomorphicZeroSet.localGraph [CompleteSpace E] {f : E → F} {a : E}
    (h : IsRegularHolomorphicZeroSet f a) :
    ∃ (e : E ≃L[ℂ] F × (fderiv ℂ f a).ker) (g : (fderiv ℂ f a).ker → F),
      (∀ x, (e x).1 = fderiv ℂ f a x) ∧ AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      HasFDerivAt (fun k ↦ a + e.symm (g k, k)) (fderiv ℂ f a).ker.subtypeL 0 ∧
      ∀ᶠ x in 𝓝 a, f x = 0 ↔ (e (x - a)).1 = g (e (x - a)).2 := by
  obtain ⟨ha, hz, hs⟩ := h
  let A := fderiv ℂ f a
  let K := A.ker
  have hs' : A.HasRightInverse := by
    rw [isDiffSubmersionAt_iff, mfderiv_eq_fderiv, ← ContinuousLinearMap.comp_assoc] at hs
    have ht := hs.of_comp.continuousLinearEquivalence_comp
      (g := NormedSpace.fromTangentSpace (𝕜 := ℂ) (f a))
    simpa only [← ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_comp_coe_symm,
      ContinuousLinearMap.id_comp] using ht
  have : CompleteSpace F :=
    ContinuousLinearMap.HasLeftInverse.completeSpace ⟨A, hs'.rightInverse_rightInverse⟩
  have hr : A.range = ⊤ := LinearMap.range_eq_top.2 hs'.surjective
  have hc : K.ClosedComplemented :=
    A.closedComplemented_ker_of_rightInverse hs'.rightInverse hs'.rightInverse_rightInverse
  let hf : HasStrictFDerivAt f A a := ha.hasStrictFDerivAt
  let D := hf.implicitFunctionDataOfComplemented f A hr hc
  let φ := hf.implicitFunctionOfComplemented f A hr hc (f a)
  let e := A.implicitCoordEquiv hr hc
  have he (x : E) : e x = (A x, Classical.choose hc x) := A.implicitCoordEquiv_apply hr hc x
  have hbase : D.prodFun D.pt = (f a, 0) :=
    hf.implicitToOpenPartialHomeomorphOfComplemented_self hr hc
  have han : AnalyticAt ℂ φ 0 := by
    have hD : AnalyticAt ℂ D.rightFun D.pt :=
      ((Classical.choose hc).analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    have hφ := D.analyticAt_implicitFunction ha hD
    rw [hbase] at hφ
    exact hφ.comp (analyticAt_const.prod analyticAt_id)
  have hφ0 : φ 0 = a := hf.implicitFunctionOfComplemented_apply_image hr hc
  let g (k : K) := (e (φ k - a)).1
  have hgraph : ∀ᶠ k in 𝓝 (0 : K), e (φ k - a) = (g k, k) := by
    have hk := D.rightFun_implicitFunction
    rw [hbase] at hk
    filter_upwards [hk.curry_nhds.self_of_nhds] with k hk
    exact Prod.ext rfl ((congrArg Prod.snd (he (φ k - a))).trans hk)
  refine ⟨e, g, fun x ↦ congrArg Prod.fst (he x),
    analyticAt_fst.comp ((e.analyticAt _).comp (han.sub analyticAt_const)), ?_, ?_, ?_⟩
  · simp only [g, hφ0, sub_self, map_zero, Prod.fst_zero]
  · refine (hf.to_implicitFunctionOfComplemented hr hc).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hgraph] with k hk
    rw [← hk, e.symm_apply_apply, add_sub_cancel]
  · have ht : Tendsto (fun x ↦ (e (x - a)).2) (𝓝 a) (𝓝 0) :=
      (continuous_snd.comp (e.continuous.comp (continuous_id.sub continuous_const))).tendsto' a _
        (by simp only [Function.comp_apply, Pi.sub_apply, id_eq, sub_self, map_zero, Prod.snd_zero])
    filter_upwards [D.leftFun_eq_iff_implicitFunction, ht.eventually hgraph] with x hx hg
    have hx' : f x = f a ↔ φ (e (x - a)).2 = x := by
      rwa [he]
    rw [← hz, hx']
    refine ⟨fun h ↦ ?_, fun h ↦ sub_left_inj.mp (e.injective (hg.trans (Prod.ext h.symm rfl)))⟩
    rw [h] at hg
    exact (Prod.ext_iff.mp hg).1

end TauCeti
