/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# Holomorphic bundle maps are invertible off isolated points

Let `e : E → E'` be a holomorphic map of vector bundles over a complex curve `X`, with `E` of finite
rank, given by its fibre maps `e z : E z →L[ℂ] E' z`. In charts and trivializations, `e` is a
holomorphic family of linear maps, whose determinant is a holomorphic function when the ranks
agree. By the identity theorem that function either vanishes near a point or has an isolated zero
there. So near every point `e` is either nowhere invertible or invertible on a punctured
neighbourhood, and on a preconnected curve a map which is invertible at one point is invertible off
a closed discrete set.

## Main results

* `TauCeti.eventually_not_isInvertible_or_eventually_isInvertible`: the local dichotomy.
* `TauCeti.isInvertible_mem_codiscrete`: on a preconnected curve, a holomorphic bundle map which is
  an isomorphism on one fibre is an isomorphism on the fibres over a codiscrete set.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §1 and §29.
-/

public section

open Bundle Set Topology Filter
open scoped Manifold ContDiff

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
  [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {E' : X → Type*} [∀ z, AddCommGroup (E' z)] [∀ z, Module ℂ (E' z)]
  [∀ z, TopologicalSpace (E' z)] [TopologicalSpace (TotalSpace F' E')]
  [FiberBundle F' E'] [VectorBundle ℂ F' E']

/-- **The local dichotomy.** A family of maps from the fibres of a bundle of finite rank to those of
another bundle, holomorphic at `x`, is invertible at no point of a neighbourhood of `x` or at every
point of a punctured neighbourhood of `x`. -/
theorem eventually_not_isInvertible_or_eventually_isInvertible
    {e : ∀ z, E z →L[ℂ] E' z} {x : X} (he : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, F →L[ℂ] F') ω
      (fun z ↦ ContinuousLinearMap.inCoordinates F E F' E' x z x z (e z)) x) :
    (∀ᶠ z in 𝓝 x, ¬ (e z).IsInvertible) ∨ ∀ᶠ z in 𝓝[≠] x, (e z).IsInvertible := by
  have hE := (trivializationAt F E x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x)
  have hE' := (trivializationAt F' E' x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F' E' x)
  by_cases hL : Nonempty (F ≃L[ℂ] F')
  swap
  · refine .inl ?_
    filter_upwards [hE, hE'] with z hz hz' h
    obtain ⟨L, -⟩ := (ContinuousLinearMap.isInvertible_inCoordinates_iff hz hz').2 h
    exact hL ⟨L⟩
  obtain ⟨L⟩ := hL
  have := L.toLinearEquiv.finiteDimensional
  have hF := L.toLinearEquiv.finrank_eq
  have hd := ((ContinuousLinearMap.contDiff_coordDet hF).contMDiff.contMDiffAt.comp x
    he).analyticAt_comp_chartAt_symm
  have hb : ∀ᶠ z in 𝓝 x, (e z).IsInvertible ↔
      (ContinuousLinearMap.inCoordinates F E F' E' x ((chartAt ℂ x).symm (chartAt ℂ x z)) x
        ((chartAt ℂ x).symm (chartAt ℂ x z))
        (e ((chartAt ℂ x).symm (chartAt ℂ x z)))).coordDet hF ≠ 0 := by
    filter_upwards [hE, hE', chart_source_mem_nhds ℂ x] with z hz hz' hc
    rw [(chartAt ℂ x).left_inv hc, ContinuousLinearMap.coordDet_ne_zero_iff,
      ContinuousLinearMap.isInvertible_inCoordinates_iff hz hz']
  have hc := mem_chart_source ℂ x
  refine hd.eventually_eq_zero_or_eventually_ne_zero.imp (fun h ↦ ?_) fun h ↦ ?_
  · filter_upwards [((chartAt ℂ x).continuousAt hc).eventually h, hb] with z hz hbz
    exact fun h₀ ↦ hbz.1 h₀ hz
  · filter_upwards [((chartAt ℂ x).tendsto_nhdsNE hc).eventually h,
      hb.filter_mono nhdsWithin_le_nhds] with z hz hbz
    exact hbz.2 hz

/-- **Invertible at one point, invertible off isolated points.** On a preconnected curve, a
holomorphic map from a bundle of finite rank which is an isomorphism on the fibre over one point is
an isomorphism on the fibres over a codiscrete set. -/
theorem isInvertible_mem_codiscrete [PreconnectedSpace X] {e : ∀ z, E z →L[ℂ] E' z}
    (he : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, F)) (𝓘(ℂ).prod 𝓘(ℂ, F')) ω
      fun p : TotalSpace F E ↦ TotalSpace.mk' F' p.proj (e p.proj p.snd))
    {x₀ : X} (h₀ : (e x₀).IsInvertible) : {z | (e z).IsInvertible} ∈ codiscrete X := by
  have (z : X) : IsTopologicalAddGroup (E' z) := VectorBundle.isTopologicalAddGroup ℂ F' E' z
  have (z : X) : ContinuousSMul ℂ (E' z) := VectorBundle.continuousSMul ℂ F' E' z
  have hdich (x : X) := eventually_not_isInvertible_or_eventually_isInvertible
    ((contMDiffAt_hom_bundle _).1 ((contMDiff_hom_bundle_iff e).2 he x)).2
  -- By the dichotomy it is enough that `e` is not nowhere invertible near a point `x`.
  refine mem_codiscrete_iff_forall_mem_nhdsNE.2 fun x ↦ (hdich x).resolve_left fun hx ↦ ?_
  -- The points near which `e` is nowhere invertible form an open set, which is closed by the
  -- dichotomy. The connectedness lemma states this for the zeros of a function, so apply it to the
  -- indicator function `s` of the invertible fibres.
  classical
  let s (z : X) : ℕ := if (e z).IsInvertible then 1 else 0
  have hs (z : X) : s z = 0 ↔ ¬ (e z).IsInvertible := one_ne_zero.ite_eq_right_iff
  have h : s = 0 := eq_zero_of_eventually_eq_zero_of_forall_eventually
    (by simpa only [ne_eq, hs, not_not] using hdich) (by simpa only [hs] using hx)
  exact (hs x₀).1 (congrFun h x₀) h₀

end TauCeti
