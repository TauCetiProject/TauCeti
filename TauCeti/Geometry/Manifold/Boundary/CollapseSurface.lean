/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.LocallyPlanar
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Geometry.Manifold.OneManifold
import TauCeti.Topology.Constructions.Basic
import TauCeti.Topology.Separation.Quotient
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Collapsing the boundary circles of a compact surface

Collapsing each boundary component of a compact Hausdorff surface to a point produces a compact
Hausdorff surface without boundary. At a collapsed circle the collar gives a chart. In polar
coordinates the collapse in the collar is the map `(z, t) ↦ t • z`, which identifies its
zero-depth circle with the origin.

* `TauCeti.exists_compactLocallyPlanar_interiorEmbedding`: the interior of a compact surface
  embeds openly in a compact Hausdorff locally planar space with finite complement.
-/

public section

open Function Metric Set Topology
open scoped Manifold

namespace TauCeti

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Identify points belonging to the same connected component of `B`. -/
private def collapseComponents (B : Set X) : Setoid X where
  r x y := x = y ∨ ∃ (hx : x ∈ B) (hy : y ∈ B),
    ((⟨x, hx⟩ : B) : ConnectedComponents B) = (⟨y, hy⟩ : B)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨hx, hy, h⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hx, h.symm⟩
      trans := by
        rintro x y z (rfl | ⟨hx, hy, hxy⟩) (rfl | ⟨hy', hz, hyz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy', hz, hyz⟩
        · exact Or.inr ⟨hx, hy, hxy⟩
        · exact Or.inr ⟨hx, hz, hxy.trans hyz⟩ }

private theorem collapse_mk_eq_iff {B : Set X} (x : B) {Z : Type*} {g : Z → B}
    (hg : range g = connectedComponent x) (y : X) :
    Quotient.mk (collapseComponents B) (x : X) = Quotient.mk (collapseComponents B) y ↔
      y ∈ range (Subtype.val ∘ g) := by
  rw [Quotient.eq, range_comp, hg]
  constructor
  · rintro (rfl | ⟨_, hy, h⟩)
    · exact ⟨x, mem_connectedComponent, rfl⟩
    · exact ⟨⟨y, hy⟩, ConnectedComponents.coe_eq_coe'.1 h.symm, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact Or.inr ⟨x.property, y.property, (ConnectedComponents.coe_eq_coe'.2 hy).symm⟩

private theorem isClosed_collapseComponents [T2Space X] (B : Set X) [CompactSpace B] :
    IsClosed {p : X × X | collapseComponents B p.1 p.2} := by
  let A : Set (B × B) := {p | (p.1 : ConnectedComponents B) = p.2}
  have hA : IsClosed A := isClosed_eq (ConnectedComponents.continuous_coe.comp continuous_fst)
    (ConnectedComponents.continuous_coe.comp continuous_snd)
  let g : B × B → X × X := Prod.map Subtype.val Subtype.val
  have hEq : {p : X × X | collapseComponents B p.1 p.2} = diagonal X ∪ g '' A := by
    ext ⟨x, y⟩
    change (x = y ∨ ∃ (hx : x ∈ B) (hy : y ∈ B),
      ((⟨x, hx⟩ : B) : ConnectedComponents B) = (⟨y, hy⟩ : B)) ↔ _
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨hx, hy, h⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), h, rfl⟩
    · rintro ⟨⟨x', y'⟩, h, hp⟩
      change ((x' : X), (y' : X)) = (x, y) at hp
      cases hp
      exact ⟨x'.property, y'.property, h⟩
  have hg : Continuous g := continuous_subtypeVal.prodMap continuous_subtypeVal
  exact hEq ▸ isClosed_diagonal.union (hg.isClosedMap _ hA)

private theorem finite_image_collapseComponents (B : Set X) [Finite (ConnectedComponents B)] :
    (Quotient.mk (collapseComponents B) '' B).Finite := by
  let g : B → Quotient (collapseComponents B) := Quotient.mk (collapseComponents B) ∘ Subtype.val
  let f : ConnectedComponents B → Quotient (collapseComponents B) :=
    Quotient.lift g (fun x y h ↦ Quotient.sound
      (show collapseComponents B (x : X) y from Or.inr ⟨x.property, y.property, Quotient.sound h⟩))
  refine (finite_range f).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨ConnectedComponents.mk (⟨x, hx⟩ : B), rfl⟩

private noncomputable def polarDisc : C(Circle × unitInterval, closedBall (0 : ℂ) 1) where
  toFun p := ⟨(p.2 : ℝ) • (p.1 : ℂ), mem_closedBall_zero_iff.2 (by
    simpa only [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg p.2.property.1]
      using p.2.property.2)⟩
  continuous_toFun := by fun_prop

private theorem coe_polarDisc_apply (p : Circle × unitInterval) :
    (polarDisc p : ℂ) = (p.2 : ℝ) • (p.1 : ℂ) := rfl

private theorem norm_polarDisc (p : Circle × unitInterval) : ‖(polarDisc p : ℂ)‖ = p.2 := by
  simp [coe_polarDisc_apply, Real.norm_of_nonneg p.2.property.1]

private theorem polarDisc_surjective : Surjective polarDisc := by
  intro z
  by_cases hz : (z : ℂ) = 0
  · exact ⟨(1, 0), Subtype.ext (by simp [coe_polarDisc_apply, hz])⟩
  · let u : Circle := ⟨NormedSpace.normalize (z : ℂ),
      mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hz)⟩
    exact ⟨(u, ⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.property⟩),
      Subtype.ext (NormedSpace.norm_smul_normalize _)⟩

private theorem polarDisc_eq_iff (p q : Circle × unitInterval) :
    polarDisc p = polarDisc q ↔ p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0) := by
  constructor
  · intro h
    have ht : (p.2 : ℝ) = q.2 := by
      simpa only [norm_polarDisc] using congrArg (fun z : closedBall (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) h
    by_cases hp : (p.2 : ℝ) = 0
    · exact Or.inr ⟨hp, ht.symm.trans hp⟩
    · have hsmul : (p.2 : ℝ) • (p.1 : ℂ) = (p.2 : ℝ) • (q.1 : ℂ) := by
        simpa only [coe_polarDisc_apply, ← ht] using congrArg Subtype.val h
      exact Or.inl (Prod.ext (Subtype.ext (smul_right_injective ℂ hp hsmul)) (Subtype.ext ht))
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · exact Subtype.ext (by simp [coe_polarDisc_apply, hp, hq])

/-- A map with the same fibres as the polar parametrization descends to a disc embedding. -/
private theorem exists_embedding_polarDisc_lift {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : C(Circle × unitInterval, Y))
    (hker : ∀ p q, f p = f q ↔ polarDisc p = polarDisc q) :
    ∃ e : closedBall (0 : ℂ) 1 → Y, IsEmbedding e ∧ ∀ p, e (polarDisc p) = f p := by
  have hpolar := IsQuotientMap.of_surjective_continuous polarDisc_surjective polarDisc.continuous
  have hfac : FactorsThrough f polarDisc := fun p q h ↦ (hker p q).2 h
  let e := hpolar.lift f hfac
  have he (p : Circle × unitInterval) : e (polarDisc p) = f p :=
    DFunLike.congr_fun (hpolar.lift_comp f hfac) p
  refine ⟨e, (e.continuous.isClosedEmbedding ?_).isEmbedding, he⟩
  intro z w hzw
  obtain ⟨p, rfl⟩ := polarDisc_surjective z
  obtain ⟨q, rfl⟩ := polarDisc_surjective w
  exact (hker p q).1 ((he p).symm.trans (hzw.trans (he q)))

private noncomputable def polarBall (p : Circle × Ico (0 : ℝ) 1) : ball (0 : ℂ) 1 :=
  ⟨polarDisc (p.1, inclusion Ico_subset_Icc_self p.2),
    mem_ball_zero_iff.2 (by rw [norm_polarDisc]; exact p.2.property.2)⟩

private theorem polarBall_surjective : Surjective polarBall := by
  intro z
  obtain ⟨p, hp⟩ := polarDisc_surjective (inclusion ball_subset_closedBall z)
  have ht : (p.2 : ℝ) < 1 := by
    rw [← norm_polarDisc, hp]
    exact mem_ball_zero_iff.1 z.property
  refine ⟨(p.1, ⟨p.2, p.2.property.1, ht⟩), Subtype.ext ?_⟩
  change (polarDisc p : ℂ) = z
  exact congrArg Subtype.val hp

/-- The image of a collar above a whole boundary component is open in the collapse quotient
when the collar meets the boundary only at depth zero. -/
private theorem isOpen_image_collapse_range_collar {A : Set X} (x : A) {g : Circle → A}
    (hg : range g = connectedComponent x) {c : Circle × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val ∘ g) c) (hcA : ∀ p, c p ∈ A → (p.2 : ℝ) = 0) :
    IsOpen (Quotient.mk (collapseComponents A) '' range c) := by
  let q := Quotient.mk (collapseComponents A)
  refine (collapseComponents A).isOpen_image_quotient_mk hc.isOpenEmbedding.isOpen_range ?_
  rintro _ y ⟨p, rfl⟩ hxy
  have hq : q (c p) = q y := Quotient.sound hxy
  rcases hxy with rfl | ⟨hx, -, -⟩
  · exact mem_range_self _
  · have hxp := (collapse_mk_eq_iff x hg (c p)).2 (hc.apply_mem_range_iff.2 (hcA p hx))
    exact hc.range_subset_range ((collapse_mk_eq_iff x hg y).1 (hxp.trans hq))

private theorem exists_capChart_of_circleCollar {B : Set X}
    [T2Space (Quotient (collapseComponents B))] (x : B) {g : Circle → B}
    (hg : range g = connectedComponent x) {c : Circle × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val ∘ g) c) (hcB : ∀ p, c p ∈ B ↔ (p.2 : ℝ) = 0) :
    ∃ e : ℂ → Quotient (collapseComponents B), IsOpenEmbedding e ∧ e 0 = Quotient.mk _ (x : X) := by
  let π := Quotient.mk (collapseComponents B)
  -- Use half the collar depth to include the outer circle of a compact annulus.
  let depth (t : unitInterval) : Ico (0 : ℝ) 1 :=
    ⟨(1 / 2) * (t : ℝ), mul_nonneg (by norm_num) t.property.1,
      (mul_le_of_le_one_right (by norm_num) t.property.2).trans_lt (by norm_num)⟩
  have hdepth (t : unitInterval) : (depth t : ℝ) = 0 ↔ (t : ℝ) = 0 := by
    change (1 / 2 : ℝ) * (t : ℝ) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (by norm_num)]
  have hdepthi : Injective depth := by
    intro s t hst
    exact Subtype.ext (mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (congrArg Subtype.val hst))
  let f (p : Circle × unitInterval) : X := c (p.1, depth p.2)
  have hf : Continuous f := hc.isOpenEmbedding.continuous.comp (by fun_prop)
  have hzero (p : Circle × unitInterval) (hp : (p.2 : ℝ) = 0) : π (f p) = π x :=
    ((collapse_mk_eq_iff x hg (f p)).2
      ((hc.apply_mem_range_iff (p := (p.1, depth p.2))).2 ((hdepth p.2).2 hp))).symm
  have hker (p q : Circle × unitInterval) : π (f p) = π (f q) ↔ polarDisc p = polarDisc q := by
    rw [polarDisc_eq_iff]
    constructor
    · intro he
      rcases Quotient.exact he with hpq | ⟨hp, hq, -⟩
      · have heq := hc.isOpenEmbedding.injective hpq
        exact Or.inl (Prod.ext (congrArg (fun z : Circle × Ico (0 : ℝ) 1 ↦ z.1) heq)
          (hdepthi (congrArg Prod.snd heq)))
      · exact Or.inr ⟨(hdepth p.2).1 ((hcB _).1 hp), (hdepth q.2).1 ((hcB _).1 hq)⟩
    · rintro (rfl | ⟨hp, hq⟩)
      · rfl
      · exact (hzero p hp).trans (hzero q hq).symm
  obtain ⟨e, he, heMap⟩ :=
    exists_embedding_polarDisc_lift ⟨π ∘ f, continuous_quotient_mk'.comp hf⟩ hker
  let incl : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := inclusion ball_subset_closedBall
  let e' := e ∘ incl
  let c₁ (p : Circle × Ico (0 : ℝ) 1) := f (p.1, inclusion Ico_subset_Icc_self p.2)
  have hc₁ : IsCollar (Subtype.val ∘ g) c₁ := hc.scale (1 / 2) (by norm_num)
  have hrange : range e' = π '' range c₁ := by
    rw [← polarBall_surjective.range_comp e', ← range_comp]
    exact congrArg range (funext fun p ↦ heMap (p.1, inclusion Ico_subset_Icc_self p.2))
  have hOpen : IsOpen (range e') := hrange.symm ▸ isOpen_image_collapse_range_collar x hg hc₁
    (fun p hp ↦ (hdepth _).1 ((hcB _).1 hp))
  have he' : IsOpenEmbedding e' := ⟨he.comp (IsEmbedding.inclusion _), hOpen⟩
  refine ⟨e' ∘ Homeomorph.unitBall, he'.comp Homeomorph.unitBall.isOpenEmbedding, ?_⟩
  have hz : incl (Homeomorph.unitBall (0 : ℂ)) = polarDisc (1, 0) := Subtype.ext (by
    simp [incl, coe_polarDisc_apply])
  exact (congrArg e hz).trans ((heMap (1, 0)).trans (hzero (1, 0) rfl))

private theorem exists_capChart {B : Set X} [LocallyConnectedSpace B]
    [T2Space (Quotient (collapseComponents B))] (x : B) (hJ : IsJordanCurve (connectedComponent x))
    {c : B × Ico (0 : ℝ) 1 → X} (hc : IsCollar (Subtype.val : B → X) c) :
    ∃ e : ℂ → Quotient (collapseComponents B), IsOpenEmbedding e ∧ e 0 = Quotient.mk _ (x : X) := by
  obtain ⟨h⟩ := isJordanCurve_iff.1 hJ
  have hparam : jordanParam h = Subtype.val ∘ h.symm := funext (jordanParam_apply h)
  have hg : IsOpenEmbedding (jordanParam h) := hparam.symm ▸
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding
  refine exists_capChart_of_circleCollar x (range_jordanParam h) (hc.comp_isOpenEmbedding hg) ?_
  intro p
  change c (jordanParam h p.1, p.2) ∈ B ↔ (p.2 : ℝ) = 0
  simpa only [Subtype.range_coe] using (hc.apply_mem_range_iff (p := (jordanParam h p.1, p.2)))

section Surface

variable [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X] [CompactSpace X]

/-- The interior of a compact Hausdorff surface, possibly with boundary, embeds openly in a
compact Hausdorff surface without boundary. Its image has finite complement. -/
theorem exists_compactLocallyPlanar_interiorEmbedding :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (i : (𝓡∂ 2).interior X → Y), IsLocallyPlanar Y ∧ IsOpenEmbedding i ∧ (range i)ᶜ.Finite := by
  let B := (𝓡∂ 2).boundary X
  let Q := Quotient (collapseComponents B)
  let π := Quotient.mk (collapseComponents B)
  have : LocallyConnectedSpace B :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) B
  have hQ := (collapseComponents B).t2Space_quotient_of_isClosed (isClosed_collapseComponents B)
  let i : (𝓡∂ 2).interior X → Q := π ∘ Subtype.val
  have hfix ⦃x y : X⦄ (h : collapseComponents B x y) (hne : x ≠ y) : x ∈ B := by
    rcases h with heq | ⟨hx, -, -⟩
    · exact (hne heq).elim
    · exact hx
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
