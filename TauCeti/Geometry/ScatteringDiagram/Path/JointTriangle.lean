/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton
public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.Triangle
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.ScatteringDiagram.WallSubcomplex
import TauCeti.LinearAlgebra.AffineSpace.Transverse

/-!
# Admissible triangles meeting a joint

Near a relative interior point of a joint contained in a wall, a filled triangle with
admissible edges that meets the joint spans a complementary plane. A nontransverse
plane would force a boundary encounter with the joint. On a sufficiently small ball
the filled triangle therefore meets the codimension-two skeleton at one relative
interior point and meets only cells incident to the joint.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Star.lean` in
[Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set

namespace TauCeti.WallComplement

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ι → Set V}

private theorem notMem_triangle_edges_of_mem_singularSupport
    {x y z : WallComplement W} (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x)
    {p : V} (hs : p ∈ singularSupport W) :
    p ∉ segment ℝ x.val y.val ∪ segment ℝ y.val z.val ∪ segment ℝ z.val x.val := by
  have avoid {u v : WallComplement W} (g : u ⟶ v) (hm : p ∈ segment ℝ u.val v.val) :
      False := by
    rw [segment_eq_image_lineMap] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    exact g.down.regular t ht hs
  rintro ((he | hf) | hr)
  · exact avoid e he
  · exact avoid f hf
  · exact avoid r hr

/-- A singular point contained in a filled triangle with admissible edges lies in its
relative interior. -/
theorem mem_intrinsicInterior_of_mem_singularSupport_of_admissible_boundary
    {x y z : WallComplement W} (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x)
    {p : V} (hp : p ∈ convexHull ℝ {x.val, y.val, z.val}) (hs : p ∈ singularSupport W) :
    p ∈ intrinsicInterior ℝ (convexHull ℝ {x.val, y.val, z.val}) := by
  exact mem_intrinsicInterior_convexHull_triple_of_notMem_edges hp
    (notMem_triangle_edges_of_mem_singularSupport e f r hs)

end TauCeti.WallComplement

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {C : FinitePolyhedralComplex h}
  {a b c : WallComplement (fun P : C.walls => (P : Set V))} {J U : Set V}

/-- An admissible triangle in a convex region meeting a joint of a wall and avoiding the
joint's relative frontier spans a plane complementary to the joint direction. -/
theorem isCompl_of_admissible_triangle_inter_joint (hJ : J ∈ C.joints)
    {P : C.walls} (hJP : J ⊆ (P : Set V))
    (hU : Convex ℝ U) (hfront : Disjoint U (intrinsicFrontier ℝ J))
    (hsub : convexHull ℝ {a.val, b.val, c.val} ⊆ U)
    (e : a ⟶ b) (f : b ⟶ c) (g : c ⟶ a)
    (hmeet : (convexHull ℝ {a.val, b.val, c.val} ∩ J).Nonempty) :
    IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ {a.val, b.val, c.val}) := by
  have := h.finiteDimensional
  have hdJ := (mem_cellsOfCodimension.mp hJ).2
  obtain ⟨p, hp, hpJ⟩ := hmeet
  by_contra hn
  obtain ⟨z, hz, hdir⟩ :=
    (affineSpan ℝ J).direction.exists_mem_segment_sub_mem_of_not_isCompl hdJ hp hn
  have hzA : z ∈ affineSpan ℝ J := by
    simpa only [vadd_eq_add, sub_add_cancel] using
      (affineSpan ℝ J).vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ J hpJ)
  have heU : segment ℝ a.val b.val ⊆ U :=
    (segment_subset_convexHull (by simp) (by simp)).trans hsub
  have hfU : segment ℝ b.val c.val ⊆ U :=
    (segment_subset_convexHull (by simp) (by simp)).trans hsub
  have hgU : segment ℝ c.val a.val ⊆ U :=
    (segment_subset_convexHull (by simp) (by simp)).trans hsub
  have hzU := union_subset (union_subset heU hfU) hgU hz
  have hzJ := hU.inter_affineSpan_subset ⟨p, hsub hp, hpJ⟩ hfront ⟨hzU, hzA⟩
  have hsing := C.subset_singularSupport_of_joint_subset_wall hJ hJP hzJ
  exact WallComplement.notMem_triangle_edges_of_mem_singularSupport e f g hsing hz

/-- Around a relative interior point of a joint `J` contained in a wall, a ball isolates
`J` in the codimension-two skeleton. A filled triangle in that ball with admissible edges
that meets `J` is an isolating meridian. -/
theorem exists_ball_admissible_triangle_inter_joint (hJ : J ∈ C.joints)
    {P : C.walls} (hJP : J ⊆ (P : Set V)) {x : V} (hx : x ∈ intrinsicInterior ℝ J) :
    ∃ r > 0, Metric.ball x r ∩ (C.codimensionGE 2).support = Metric.ball x r ∩ J ∧
      ∀ {a b c : WallComplement (fun P : C.walls => (P : Set V))},
        (a ⟶ b) → (b ⟶ c) → (c ⟶ a) →
        convexHull ℝ {a.val, b.val, c.val} ⊆ Metric.ball x r →
        (convexHull ℝ {a.val, b.val, c.val} ∩ J).Nonempty →
        C.IsJointMeridian ⟨J, hJ⟩ a.val b.val c.val := by
  obtain ⟨r, hr, hskel, hfront, hother, hinc⟩ := C.exists_ball_inter_support_codimensionGE_eq hJ hx
  refine ⟨r, hr, hskel, fun {a b c} e f g hsub hmeet => ?_⟩
  have hT := isCompl_of_admissible_triangle_inter_joint hJ hJP (convex_ball x r)
    hfront hsub e f g hmeet
  -- Within the ball, every other cell of the codimension-two skeleton is avoided.
  have havoid : Disjoint (convexHull ℝ {a.val, b.val, c.val}) (C.codimensionGE 3).support := by
    refine disjoint_left.mpr fun q hq hq3 => ?_
    obtain ⟨Q, hQ, hqQ⟩ := mem_support.mp hq3
    have hne : Q ≠ J := by
      rintro rfl
      have := (mem_cells_codimensionGE.mp hQ).2
      have := (mem_cellsOfCodimension.mp hJ).2
      omega
    exact disjoint_left.mp (hother Q (C.cells_codimensionGE_antitone (by decide : 2 ≤ 3) hQ)
      hne) (hsub hq) hqQ
  have hdisj : Disjoint (affineSpan ℝ J).direction
      (vectorSpan ℝ (convexHull ℝ {a.val, b.val, c.val})) := by
    have hv : vectorSpan ℝ (convexHull ℝ {a.val, b.val, c.val}) =
        vectorSpan ℝ {a.val, b.val, c.val} := by
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    rw [hv]
    exact hT.disjoint
  obtain ⟨p, hpJ, hpeq⟩ :=
    C.exists_mem_intrinsicInterior_inter_eq_singleton_of_disjoint hJ havoid hdisj hmeet
  have hp : p ∈ convexHull ℝ {a.val, b.val, c.val} ∩ J := hpeq ▸ mem_singleton p
  refine ⟨hT, ⟨p, hpJ, ?_, (Set.inter_eq_inter_mono_left hskel hsub).trans hpeq⟩, ?_⟩
  · exact WallComplement.mem_intrinsicInterior_of_mem_singularSupport_of_admissible_boundary
      e f g hp.1 (C.subset_singularSupport_of_joint_subset_wall hJ hJP hp.2)
  · exact fun Q hQ hmeet => hinc Q hQ (hmeet.mono (inter_subset_inter_left _ hsub))

end TauCeti.FinitePolyhedralComplex
