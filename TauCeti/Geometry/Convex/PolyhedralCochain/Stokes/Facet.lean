/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Stokes.Basic
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.Ray
import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# Stokes in a transverse triangle at a facet

Near a relative interior point of a facet, the wall cuts a complementary triangle along
an inward ray. If the vertices avoid the wall, all three edges are transverse to the wall,
and the ray leaves through a unique edge. The oriented facet index equals that edge's signed index.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Stokes/Facet.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright: Mei contributors.
-/

public section

open Set Module

namespace TauCeti.OrientedCell

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}

private theorem sum_intersectionIndex_boundaryFacets_eq_single {k : ℕ} (σ : OrientedCell h k)
    {F : Set V} (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    {v : Fin (k + 2) → V}
    (hother : ∀ τ ∈ σ.boundaryFacets, τ.carrier ≠ F → Disjoint (convexHull ℝ (range v)) τ.carrier) :
    ∑ τ ∈ σ.boundaryFacets, τ.intersectionIndex v =
      (σ.boundaryFacet hF hne hd).intersectionIndex v := by
  refine Finset.sum_eq_single_of_mem _ (σ.boundaryFacet_mem_boundaryFacets hF hne hd)
    fun τ hτ hn => intersectionIndex_of_disjoint (hother τ hτ ?_)
  intro he
  obtain ⟨G, hG, hneG, hdG, rfl⟩ := (σ.mem_boundaryFacets τ).mp hτ
  rw [boundaryFacet_carrier] at he
  subst G
  exact hn rfl

private theorem exists_ray_exit_meets_wall (σ : OrientedCell h 1) {F : Set V}
    (s : Affine.Triangle ℝ V) {p q : V} (hp : p ∈ s.interior)
    (hq : q ∈ affineSpan ℝ (range s.points)) (hqne : q ≠ p)
    (haway : ∀ t : ℝ, 0 < t → AffineMap.lineMap p q t ∉ F)
    (hlocal : ∀ x ∈ convexHull ℝ (range s.points),
      x ∈ σ.carrier ↔ ∃ t : ℝ, 0 ≤ t ∧ AffineMap.lineMap p q t = x)
    (hv : ∀ j, s.points j ∉ σ.carrier) (hF : F ⊆ σ.carrier) :
    ∃ j : Fin 3, ∃ x ∈ convexHull ℝ (range (s.points ∘ j.succAbove)),
      x ∈ σ.carrier ∧ x ∉ F ∧
        Disjoint (convexHull ℝ (range (s.points ∘ j.succAbove))) F ∧
        ∀ m ≠ j, Disjoint (convexHull ℝ (range (s.points ∘ m.succAbove))) σ.carrier := by
  have hver (t : ℝ) (ht : 0 < t) (j : Fin 3) : AffineMap.lineMap p q t ≠ s.points j := by
    intro he
    exact hv j ((hlocal _ (subset_convexHull ℝ _ (mem_range_self j))).mpr ⟨t, ht.le, he⟩)
  obtain ⟨T, j, hT, hj, hexit⟩ := s.exists_ray_exit_edge hp hq hqne hver
  have hsub (m : Fin 3) : convexHull ℝ (range (s.points ∘ m.succAbove)) ⊆
      convexHull ℝ (range s.points) := convexHull_mono (range_comp_subset_range _ _)
  have hjface : AffineMap.lineMap p q T ∈ convexHull ℝ (range (s.points ∘ j.succAbove)) := by
    rw [s.convexHull_range_comp_succAbove]
    exact (s.faceOpposite j).interior_subset_closedInterior hj
  have huniq (m : Fin 3) {x : V} (hx : x ∈ convexHull ℝ (range (s.points ∘ m.succAbove)))
      (hxσ : x ∈ σ.carrier) : x = AffineMap.lineMap p q T ∧ m = j := by
    obtain ⟨t, ht, rfl⟩ := (hlocal x (hsub m hx)).mp hxσ
    obtain ⟨rfl, rfl⟩ := (hexit t ht m).mp (s.convexHull_range_comp_succAbove m ▸ hx)
    exact ⟨rfl, rfl⟩
  refine ⟨j, _, hjface, (hlocal _ (hsub j hjface)).mpr ⟨T, hT.le, rfl⟩, haway T hT, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hx hxF => ?_
    exact haway T hT ((huniq j hx (hF hxF)).1 ▸ hxF)
  · exact fun m hm => Set.disjoint_left.mpr fun _ hx hxσ => hm (huniq m hx hxσ).2

private theorem isTransverse_of_halfSpace (σ : OrientedCell h 1) (g : V →ᵃ[ℝ] ℝ)
    {v : Fin 2 → V} (hv : ∀ j, v j ∉ σ.carrier)
    (hfront : Disjoint (convexHull ℝ (range v)) (intrinsicFrontier ℝ σ.carrier))
    (hlocal : ∀ x ∈ convexHull ℝ (range v),
      x ∈ σ.carrier ↔ x ∈ affineSpan ℝ σ.carrier ∧ g x ≤ 0) : σ.IsTransverse v := by
  let a := v 0
  let b := v 1
  have hv' : ![a, b] = v := by ext j; fin_cases j <;> rfl
  have hseg : convexHull ℝ (range v) = segment ℝ a b := by
    rw [← hv', Matrix.range_cons_cons_empty, convexHull_pair]
  rw [hseg] at hfront hlocal
  rw [← hv']
  refine (σ.isTransverse_pair_iff a b).mpr
    ⟨(σ.isWeaklyTransverse_pair_iff a b).mpr ⟨hfront, ?_⟩, hv 0, hv 1⟩
  rintro ⟨x, hx, hxσ⟩ hdir
  obtain ⟨hxA, hxg⟩ := (hlocal x hx).mp hxσ
  obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ a b ▸ hx)
  -- A segment parallel to the wall and meeting it lies in its affine span.
  have haA : a ∈ affineSpan ℝ σ.carrier := by
    have ha' := (affineSpan ℝ σ.carrier).vadd_mem_of_mem_direction
      (Submodule.smul_mem _ (-t) hdir) hxA
    simpa only [AffineMap.lineMap_apply_module', vadd_eq_add, add_assoc, neg_smul,
      neg_add_cancel_left] using ha'
  have hbA : b ∈ affineSpan ℝ σ.carrier := by
    simpa only [vadd_eq_add, sub_add_cancel] using
      (affineSpan ℝ σ.carrier).vadd_mem_of_mem_direction hdir haA
  have hag := lt_of_not_ge fun hg => hv 0 ((hlocal a (left_mem_segment ℝ a b)).mpr ⟨haA, hg⟩)
  have hbg := lt_of_not_ge fun hg => hv 1 ((hlocal b (right_mem_segment ℝ a b)).mpr ⟨hbA, hg⟩)
  rw [g.apply_lineMap] at hxg
  exact (not_le_of_gt (lt_of_lt_of_le (lt_min hag hbg)
    (segment_subset_uIcc _ _ (lineMap_mem_segment ℝ _ _ ht)).1)) hxg

/-- For a sufficiently small complementary triangle containing a relative interior point of a
wall facet in its interior, vertex avoidance makes its edges transverse to the wall, and the
sum of facet indices equals the signed sum of edge indices in the given vertex order. -/
theorem exists_ball_isTransverse_and_sum_boundaryFacets_eq_sum_succAbove_of_facet
    (σ : OrientedCell h 1) {F : Set V} (hF : IsExposed ℝ σ.carrier F)
    (hdim : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    {p : V} (hp : p ∈ intrinsicInterior ℝ F) :
    ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
      IsCompl (affineSpan ℝ F).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
      (∀ j, s.points j ∉ σ.carrier) →
      (∀ m : Fin 3, σ.IsTransverse (s.points ∘ m.succAbove)) ∧
      (∑ τ ∈ σ.boundaryFacets, τ.intersectionIndex s.points) =
        ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) * σ.intersectionIndex (s.points ∘ m.succAbove) := by
  have := h.finiteDimensional
  obtain ⟨g, hg, hface, hker, hlocal⟩ :=
    σ.rational.isConvexPolyhedron.exists_eventually_mem_iff_of_facet hF hdim hp
  -- Shrink the half-space neighborhood to meet only facets containing p.
  have hnear := LocallyFinite.eventually_subset
    (locallyFinite_of_finite (fun τ : σ.boundaryFacets => τ.val.carrier))
    (fun τ => τ.val.rational.isClosed) p
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hlocal.and hnear)
  refine ⟨ε, hε, fun s hps hT hs hv => ?_⟩
  have hother (τ : OrientedCell h 2) (hτ : τ ∈ σ.boundaryFacets) (hne : τ.carrier ≠ F) :
      Disjoint (convexHull ℝ (range s.points)) τ.carrier := by
    refine Set.disjoint_left.mpr fun y hy hyτ => ?_
    have hfacets := (hball y (hs hy)).2
    have hpτ : p ∈ τ.carrier := hfacets (a := ⟨τ, hτ⟩) hyτ
    obtain ⟨G, hG, _, hdG, rfl⟩ := (σ.mem_boundaryFacets τ).mp hτ
    rw [boundaryFacet_carrier] at hpτ hne
    have he := (hG.inter_of_subset hF.subset).eq_of_mem_intrinsicInterior
      ⟨hpτ, intrinsicInterior_subset hp⟩ hp
    have hFG : F ⊆ G := he ▸ Set.inter_subset_left
    have hFG' : IsExposed ℝ G F := Set.inter_eq_left.mpr hFG ▸ hF.inter_of_subset hG.subset
    exact hne (hFG'.eq_of_finrank_vectorSpan_eq ⟨p, intrinsicInterior_subset hp⟩ (by omega)).symm
  have hpA := s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hps)
  obtain ⟨q, hq, hqne, haway, hray⟩ := g.toAffineMap.exists_lineMap_iff_halfSpace
    hg hface hker (fun he => by rw [he] at hdim; omega) (intrinsicInterior_subset hp) hpA
    (by simpa only [direction_affineSpan] using hT)
  have hslice (y : V) (hy : y ∈ convexHull ℝ (range s.points)) :
      y ∈ σ.carrier ↔ ∃ t : ℝ, 0 ≤ t ∧ AffineMap.lineMap p q t = y :=
    ((hball y (hs hy)).1).trans (hray y (convexHull_subset_affineSpan _ hy))
  obtain ⟨j, x, hxj, hxσ, hxF, hdisjF, hdisj⟩ := σ.exists_ray_exit_meets_wall s hps hq hqne haway
    hslice hv hF.subset
  refine ⟨fun m => ?_, ?_⟩
  · rcases eq_or_ne m j with rfl | hm
    · have hsub := convexHull_mono (𝕜 := ℝ) (range_comp_subset_range m.succAbove s.points)
      refine σ.isTransverse_of_halfSpace g.toAffineMap (fun a => hv _) ?_
        (fun y hy => (hball y (hs (hsub hy))).1)
      · rw [σ.intrinsicFrontier_eq_biUnion_boundaryFacets]
        refine Set.disjoint_left.mpr fun y hy hyfront => ?_
        obtain ⟨τ, hτ, hyτ⟩ := Set.mem_iUnion₂.mp hyfront
        by_cases he : τ.carrier = F
        · exact Set.disjoint_left.mp hdisjF hy (he ▸ hyτ)
        · exact Set.disjoint_left.mp (hother τ hτ he) (hsub hy) hyτ
    · exact σ.isTransverse_of_disjoint (hdisj m hm)
  · obtain ⟨b, hb, hbpos, hp'⟩ := hps
    have hsum : ∑ a, b a • s.points a = p := by
      simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hb] using hp'
    rw [σ.sum_intersectionIndex_boundaryFacets_eq_single hF ⟨p, intrinsicInterior_subset hp⟩
      hdim hother, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun m _ hm => by
        rw [intersectionIndex_of_disjoint (hdisj m hm), mul_zero]]
    exact σ.intersectionIndex_boundaryFacet_eq_neg_one_pow_mul_intersectionIndex_comp_succAbove hF
      ⟨p, intrinsicInterior_subset hp⟩ hdim (fun a => (hbpos a).1.le) hb
      (hsum ▸ intrinsicInterior_subset hp) (hbpos j).1 hxj hxσ hxF

end TauCeti.OrientedCell
