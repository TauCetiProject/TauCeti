/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Holomorphic submanifolds: local graphs of regular zero sets

`IsRegularHolomorphicZeroSet.localGraph` uses the analytic inverse function theorem to
write a regular holomorphic zero set as a graph over the kernel of its defining derivative.
-/

public section

open Filter Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The map `f` presents a regular holomorphic zero set at `a` if it is analytic at `a`,
vanishes there, and its derivative admits a continuous linear right inverse. For a
finite-dimensional codomain, surjectivity supplies the right inverse via
`ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional`. -/
structure IsRegularHolomorphicZeroSet (f : E → F) (a : E) : Prop where
  /-- The defining map is analytic at the base point. -/
  analyticAt : AnalyticAt ℂ f a
  /-- The base point lies in the zero locus. -/
  eq_zero : f a = 0
  /-- The derivative at the base point is split surjective. -/
  hasRightInverse : (fderiv ℂ f a).HasRightInverse

/-- For a finite-dimensional codomain, regularity is equivalent to analyticity, vanishing,
and surjectivity of the derivative. -/
theorem isRegularHolomorphicZeroSet_iff [FiniteDimensional ℂ F] {f : E → F} {a : E} :
    IsRegularHolomorphicZeroSet f a ↔
      AnalyticAt ℂ f a ∧ f a = 0 ∧ Function.Surjective (fderiv ℂ f a) := by
  constructor
  · intro h
    exact ⟨h.analyticAt, h.eq_zero, h.hasRightInverse.surjective⟩
  · rintro ⟨ha, hz, hs⟩
    exact ⟨ha, hz,
      ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs⟩

/-- Near a regular holomorphic zero, the zeros of
`f` form the graph of an analytic map `g` over the derivative kernel. The graph parametrization
has derivative the kernel inclusion at zero, identifying its tangent space with that kernel.
The coordinates are built by `ContinuousLinearMap.implicitCoordEquiv`, using a choice of
projection onto the kernel. -/
theorem IsRegularHolomorphicZeroSet.localGraph [CompleteSpace E] {f : E → F} {a : E}
    (h : IsRegularHolomorphicZeroSet f a) :
    ∃ (e : E ≃L[ℂ] F × (fderiv ℂ f a).ker) (g : (fderiv ℂ f a).ker → F),
      (∀ x, (e x).1 = fderiv ℂ f a x) ∧ AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      HasFDerivAt (fun k ↦ a + e.symm (g k, k)) (fderiv ℂ f a).ker.subtypeL 0 ∧
      ∀ᶠ x in 𝓝 a, f x = 0 ↔ (e (x - a)).1 = g (e (x - a)).2 := by
  obtain ⟨ha, hz, hs⟩ := h
  let A := fderiv ℂ f a
  let K := A.ker
  have : CompleteSpace F :=
    ContinuousLinearMap.HasLeftInverse.completeSpace ⟨A, hs.rightInverse_rightInverse⟩
  have hr : A.range = ⊤ := LinearMap.range_eq_top.2 hs.surjective
  have hc : K.ClosedComplemented :=
    A.closedComplemented_ker_of_rightInverse hs.rightInverse hs.rightInverse_rightInverse
  let e := A.implicitCoordEquiv hr hc
  let P := Classical.choose hc
  let Ψ (x : E) : F × K := (f x, P (x - a))
  have he (x : E) : e x = (A x, P x) := A.implicitCoordEquiv_apply hr hc x
  have hΨa : Ψ a = 0 := by simp only [Ψ, hz, sub_self, map_zero, Prod.zero_eq_mk]
  have hΨ : HasStrictFDerivAt Ψ (e : E →L[ℂ] F × K) a :=
    ha.hasStrictFDerivAt.hasStrictFDerivAt_implicitCoord hr hc
  have hΨan : AnalyticAt ℂ Ψ a :=
    ha.prod ((P.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  let ι := ContinuousLinearMap.inr ℂ F K
  let φ (k : K) := hΨ.localInverse Ψ e a (ι k)
  have han : AnalyticAt ℂ φ 0 :=
    (hΨ.analyticAt_localInverse hΨan).comp_of_eq (ι.analyticAt _) (by rw [map_zero, hΨa])
  have hφ0 : φ 0 = a := by
    simpa only [φ, map_zero, hΨa] using hΨ.localInverse_apply_image
  have hφd : HasFDerivAt φ K.subtypeL 0 := by
    have hi : HasFDerivAt (hΨ.localInverse Ψ e a) (e.symm : F × K →L[ℂ] E) (ι 0) := by
      simpa only [map_zero, hΨa] using hΨ.to_localInverse.hasFDerivAt
    refine (hi.comp 0 ι.hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun k ↦ A.implicitCoordEquiv_symm_apply_zero_mk hr hc k
  let g (k : K) := (e (φ k - a)).1
  have hgraph : ∀ᶠ k in 𝓝 (0 : K), f (φ k) = 0 ∧ e (φ k - a) = (g k, k) := by
    have ht : Tendsto ι (𝓝 0) (𝓝 (Ψ a)) := ι.continuous.tendsto' 0 _ (by rw [map_zero, hΨa])
    filter_upwards [ht.eventually hΨ.eventually_right_inverse] with k hk
    exact ⟨congrArg Prod.fst hk, Prod.ext rfl (by
      simpa only [he, φ, Ψ, ι, ContinuousLinearMap.inr_apply] using congrArg Prod.snd hk)⟩
  refine ⟨e, g, fun x ↦ congrArg Prod.fst (he x), ?_, ?_, ?_, ?_⟩
  · exact analyticAt_fst.comp ((e.analyticAt _).comp (han.sub analyticAt_const))
  · simp only [g, hφ0, sub_self, map_zero, Prod.fst_zero]
  · refine hφd.congr_of_eventuallyEq ?_
    filter_upwards [hgraph] with k hk
    rw [← hk.2, e.symm_apply_apply, add_sub_cancel]
  · have ht : Tendsto (fun x ↦ (e (x - a)).2) (𝓝 a) (𝓝 0) :=
      (e.continuous.comp (continuous_id.sub continuous_const)).snd.tendsto' a 0 (by simp)
    filter_upwards [hΨ.eventually_left_inverse, ht.eventually hgraph] with x hx hg
    refine ⟨fun hx0 ↦ ?_, fun hgx ↦ ?_⟩
    · have hcoord : Ψ x = ι (e (x - a)).2 := by
        simp only [Ψ, he, ι, hx0, ContinuousLinearMap.inr_apply]
      exact congrArg (fun y ↦ (e (y - a)).1) ((hcoord ▸ hx).symm)
    · have hxe : φ (e (x - a)).2 - a = x - a :=
        e.injective (hg.2.trans (Prod.ext hgx.symm rfl))
      exact (sub_left_inj.mp hxe) ▸ hg.1

end TauCeti
