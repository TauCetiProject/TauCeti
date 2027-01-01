/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.LocallyPlanar
import TauCeti.Analysis.Normed.Module.Ball.Radial.Polar
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Geometry.Manifold.OneManifold
import TauCeti.Topology.Connected.CollapseComponents
import TauCeti.Topology.Constructions.Basic
import TauCeti.Topology.Separation.Quotient
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Collapsing the boundary circles of a compact surface

Collapsing each boundary component of a compact Hausdorff surface to a point produces a compact
Hausdorff surface without boundary. At a collapsed circle the collar gives a chart. In polar
coordinates the collapse in the collar is the map `(z, t) ↦ t • z`, which identifies its
zero-depth circle with the origin.

* `TauCeti.exists_isLocallyPlanar_isOpenEmbedding_interior`: the interior of a compact surface
  embeds openly in a compact Hausdorff locally planar space with finite complement.
-/

public section

open Function Metric Set Topology
open scoped Manifold

namespace TauCeti

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The image of a collar above a whole boundary component is open in the collapse quotient
when the collar meets the boundary only at depth zero. -/
private theorem isOpen_image_collapse_range_collar {A : Set X} (x : A) {g : Circle → A}
    (hg : range (Subtype.val ∘ g) = Subtype.val '' connectedComponent x)
    {c : Circle × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val ∘ g) c) (hcA : ∀ p, c p ∈ A → (p.2 : ℝ) = 0) :
    IsOpen (Quotient.mk (collapseComponents A) '' range c) := by
  let q := Quotient.mk (collapseComponents A)
  refine (collapseComponents A).isOpen_image_quotient_mk hc.isOpenEmbedding.isOpen_range ?_
  rintro _ y ⟨p, rfl⟩ hxy
  have hq : q (c p) = q y := Quotient.sound hxy
  rcases collapseComponents_iff.1 hxy with rfl | hcomp
  · exact mem_range_self _
  · have hx : c p ∈ A := connectedComponentIn_nonempty_iff.1 ⟨y, hcomp⟩
    have hxp := (collapseComponents_mk_eq_iff x (c p)).2
      (hg ▸ hc.apply_mem_range_iff.2 (hcA p hx))
    exact hc.range_subset_range (hg.symm ▸ (collapseComponents_mk_eq_iff x y).1 (hxp.trans hq))

/-- An injective parametrization that meets the collapsed subset only at radius zero and sends
its zero slice to one quotient class has the fibres of the polar parametrization. -/
private theorem collapseComponents_mk_eq_iff_polarClosedBall_eq {B : Set X}
    {f : Circle × unitInterval → X} (hf : Injective f)
    (hfB : ∀ p, f p ∈ B → (p.2 : ℝ) = 0) {b : Quotient (collapseComponents B)}
    (hzero : ∀ p, (p.2 : ℝ) = 0 → Quotient.mk (collapseComponents B) (f p) = b)
    (p q : Circle × unitInterval) :
    Quotient.mk (collapseComponents B) (f p) = Quotient.mk (collapseComponents B) (f q) ↔
      polarClosedBall p = polarClosedBall q := by
  rw [polarClosedBall_eq_iff]
  constructor
  · intro he
    rcases collapseComponents_iff.1 (Quotient.exact he) with hpq | hcomp
    · exact Or.inl (hf hpq)
    · have hp : f p ∈ B := connectedComponentIn_nonempty_iff.1 ⟨f q, hcomp⟩
      have hq : f q ∈ B := connectedComponentIn_subset _ _ hcomp
      exact Or.inr ⟨hfB p hp, hfB q hq⟩
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · exact (hzero p hp).trans (hzero q hq).symm

private theorem exists_capChart_of_circleCollar {B : Set X}
    [T2Space (Quotient (collapseComponents B))] (x : B) {g : Circle → B}
    (hg : range (Subtype.val ∘ g) = Subtype.val '' connectedComponent x)
    {c : Circle × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val ∘ g) c) (hcB : ∀ p, c p ∈ B ↔ (p.2 : ℝ) = 0) :
    ∃ e : ℂ → Quotient (collapseComponents B), IsOpenEmbedding e ∧ e 0 = Quotient.mk _ (x : X) := by
  let π := Quotient.mk (collapseComponents B)
  -- Use half the collar depth to include the outer circle of a compact annulus.
  let depth (t : unitInterval) : Ico (0 : ℝ) 1 :=
    ⟨(1 / 2) * (t : ℝ), mul_nonneg (by norm_num) t.property.1,
      (mul_le_of_le_one_right (by norm_num) t.property.2).trans_lt (by norm_num)⟩
  have hdepth (t : unitInterval) : (depth t : ℝ) = 0 ↔ (t : ℝ) = 0 := by
    simp [depth, mul_eq_zero]
  have hdepthi : Injective depth := fun s t hst ↦ by
    refine Subtype.ext (mul_right_injective₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) ?_)
    simpa only [depth] using congrArg Subtype.val hst
  let f (p : Circle × unitInterval) : X := c (p.1, depth p.2)
  have hf : Continuous f := hc.isOpenEmbedding.continuous.comp (by fun_prop)
  have hfi : Injective f := by
    intro p q hpq
    simp only [f] at hpq
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj (hc.isOpenEmbedding.injective hpq)
    exact Prod.ext hfst (hdepthi hsnd)
  have hfB (p : Circle × unitInterval) (hp : f p ∈ B) : (p.2 : ℝ) = 0 :=
    (hdepth p.2).1 ((hcB (p.1, depth p.2)).1 hp)
  have hzero (p : Circle × unitInterval) (hp : (p.2 : ℝ) = 0) : π (f p) = π x := by
    have hfp : f p ∈ range (Subtype.val ∘ g) :=
      hc.apply_mem_range_iff.2 ((hdepth p.2).2 hp)
    exact ((collapseComponents_mk_eq_iff x (f p)).2 (hg ▸ hfp)).symm
  have hker := collapseComponents_mk_eq_iff_polarClosedBall_eq hfi hfB hzero
  obtain ⟨e, he, heMap⟩ :=
    exists_isEmbedding_polarClosedBall_lift ⟨π ∘ f, continuous_quotient_mk'.comp hf⟩ hker
  let incl : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := inclusion ball_subset_closedBall
  let e' := e ∘ incl
  let c₁ (p : Circle × Ico (0 : ℝ) 1) := f (p.1, inclusion Ico_subset_Icc_self p.2)
  have hc₁_eq : c₁ = c ∘ Prod.map id (fun t : Ico (0 : ℝ) 1 ↦
      ⟨(1 / 2 : ℝ) * t, mul_nonneg (by norm_num) t.property.1,
        (mul_le_of_le_one_left t.property.1 (by norm_num)).trans_lt t.property.2⟩) := by
    funext p
    rcases p with ⟨z, t⟩
    simp only [c₁, f, Function.comp_apply, Prod.map_apply, id_eq, depth]
  have hc₁ : IsCollar (Subtype.val ∘ g) c₁ := hc₁_eq.symm ▸ hc.scale (1 / 2) (by norm_num)
  have hrange : range e' = π '' range c₁ := by
    rw [← polarBall_surjective.range_comp e', ← range_comp]
    refine congrArg range (funext fun p ↦ ?_)
    simp only [e', Function.comp_apply, incl, inclusion_polarBall, c₁]
    exact heMap (p.1, inclusion Ico_subset_Icc_self p.2)
  have hOpen : IsOpen (range e') := hrange.symm ▸ isOpen_image_collapse_range_collar x hg hc₁
    (fun p hp ↦ (hdepth _).1 ((hcB _).1 hp))
  have he' : IsOpenEmbedding e' := ⟨he.comp (IsEmbedding.inclusion _), hOpen⟩
  refine ⟨e' ∘ Homeomorph.unitBall, he'.comp Homeomorph.unitBall.isOpenEmbedding, ?_⟩
  have hz : incl (Homeomorph.unitBall (0 : ℂ)) = polarClosedBall (1, 0) := Subtype.ext (by
    simp [incl])
  exact (congrArg e hz).trans ((heMap (1, 0)).trans (hzero (1, 0) rfl))

private theorem exists_capChart {B : Set X} [LocallyConnectedSpace B]
    [T2Space (Quotient (collapseComponents B))] (x : B) (hJ : IsJordanCurve (connectedComponent x))
    {c : B × Ico (0 : ℝ) 1 → X} (hc : IsCollar (Subtype.val : B → X) c) :
    ∃ e : ℂ → Quotient (collapseComponents B), IsOpenEmbedding e ∧ e 0 = Quotient.mk _ (x : X) := by
  obtain ⟨h⟩ := isJordanCurve_iff.1 hJ
  have hparam : jordanParam h = Subtype.val ∘ h.symm := funext (jordanParam_apply h)
  have hg : IsOpenEmbedding (jordanParam h) := hparam.symm ▸
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding
  have hrange : range (Subtype.val ∘ jordanParam h) = Subtype.val '' connectedComponent x := by
    rw [range_comp, range_jordanParam]
  refine exists_capChart_of_circleCollar x hrange (hc.comp_isOpenEmbedding hg) ?_
  rintro ⟨z, t⟩
  simpa only [Function.comp_apply, Prod.map_apply, id_eq, Subtype.range_coe] using
    hc.apply_mem_range_iff (p := (jordanParam h z, t))

section Surface

variable [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X] [CompactSpace X]

/-- The interior of a compact Hausdorff surface, possibly with boundary, embeds openly in a
compact Hausdorff surface without boundary. Its image has finite complement. -/
theorem exists_isLocallyPlanar_isOpenEmbedding_interior :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (i : (𝓡∂ 2).interior X → Y), IsLocallyPlanar Y ∧ IsOpenEmbedding i ∧ (range i)ᶜ.Finite := by
  let B := (𝓡∂ 2).boundary X
  let Q := Quotient (collapseComponents B)
  let π := Quotient.mk (collapseComponents B)
  have : LocallyConnectedSpace B :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) B
  have hQ := (collapseComponents B).t2Space_quotient_of_isClosed (isClosed_collapseComponents B)
  let i : (𝓡∂ 2).interior X → Q := π ∘ Subtype.val
  have hfix ⦃x y : X⦄ (h : collapseComponents B x y) (hne : x ≠ y) : x ∈ B :=
    connectedComponentIn_nonempty_iff.1 ⟨y, (collapseComponents_iff.1 h).resolve_left hne⟩
  have hi : IsOpenEmbedding i :=
    (collapseComponents B).isOpenEmbedding_domRestrict_quotient_mk_of_isOpen
      ((𝓡∂ 2).isOpen_interior_of_finiteDimensional X) fun x y hx h ↦ by
        by_contra hne
        rw [← (𝓡∂ 2).compl_boundary] at hx
        exact hx (hfix h hne)
  have hrange : (range i)ᶜ = π '' B := by
    rw [show range i = π '' (𝓡∂ 2).interior X by rw [range_comp, Subtype.range_val],
      ← (𝓡∂ 2).compl_boundary, (collapseComponents B).image_quotient_mk_compl hfix, compl_compl]
  refine ⟨Q, inferInstance, hQ, inferInstance, i, ?_, hi,
    hrange.symm ▸ finite_image_collapseComponents B⟩
  obtain ⟨c, hc⟩ := isCollared_iff.1
    (isCollared_subtypeVal_boundary_of_compactSpace (M := X) (n := 1))
  rw [isLocallyPlanar_iff]
  intro y
  induction y using Quotient.inductionOn with
  | h y =>
    by_cases hy : y ∈ B
    · let z : B := ⟨y, hy⟩
      exact exists_capChart z (isJordanCurve_connectedComponent_of_chartedSpace z) hc
    · have hInt : y ∈ (𝓡∂ 2).interior X := by rwa [← (𝓡∂ 2).compl_boundary]
      have hPlanar := isLocallyPlanar_iff.1 (isLocallyPlanar_of_chartedSpace
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) ((𝓡∂ 2).interior X))
      obtain ⟨j, hj, hj0⟩ := hPlanar ⟨y, hInt⟩
      exact ⟨i ∘ j, hi.comp hj, congrArg i hj0⟩

end Surface

end TauCeti
