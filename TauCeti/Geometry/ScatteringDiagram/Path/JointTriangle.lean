/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton
public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
import TauCeti.Analysis.Convex.Triangle
import TauCeti.Analysis.Convex.Intrinsic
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
  obtain ⟨hJC, hdJ⟩ := mem_cellsOfCodimension.mp hJ
  have hJP' := mem_cellsOfCodimension.mp P.property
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
  have hsing : z ∈ singularSupport (fun P : C.walls => (P : Set V)) := by
    by_contra hn
    have hzP := mem_intrinsicInterior_of_notMem_singularSupport (i := P) (hJP hzJ) hn
    have hPJ := C.subset_of_mem_intrinsicInterior hJP'.1 hJC hzP hzJ
    have hle := Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hPJ))
    have := hJP'.2
    omega
  have havoid {x y : WallComplement (fun P : C.walls => (P : Set V))}
      (s : x ⟶ y) (hs : z ∈ segment ℝ x.val y.val) : False := by
    rw [segment_eq_image_lineMap] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact s.down.regular t ht hsing
  rcases hz with (hz | hz) | hz
  · exact havoid e hz
  · exact havoid f hz
  · exact havoid g hz

/-- Around a relative interior point of a joint `J` contained in a wall, there is a ball
such that every cell meeting it contains `J`. Every filled triangle in that ball with
admissible edges that meets `J` spans a plane complementary to the direction of `J` and
meets the codimension-two skeleton in exactly one relative interior point of `J`. -/
theorem exists_ball_admissible_triangle_inter_joint (hJ : J ∈ C.joints)
    {P : C.walls} (hJP : J ⊆ (P : Set V)) {x : V} (hx : x ∈ intrinsicInterior ℝ J) :
    ∃ r > 0, (∀ Q ∈ C.cells, (Metric.ball x r ∩ Q).Nonempty → J ⊆ Q) ∧
      ∀ {a b c : WallComplement (fun P : C.walls => (P : Set V))},
        (a ⟶ b) → (b ⟶ c) → (c ⟶ a) →
        convexHull ℝ {a.val, b.val, c.val} ⊆ Metric.ball x r →
        (convexHull ℝ {a.val, b.val, c.val} ∩ J).Nonempty →
        IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ {a.val, b.val, c.val}) ∧
        ∃ p ∈ intrinsicInterior ℝ J,
          convexHull ℝ {a.val, b.val, c.val} ∩ (C.codimensionGE 2).support = {p} := by
  obtain ⟨r, hr, hskel, hfront, -, hinc⟩ := C.exists_ball_inter_support_codimensionGE_eq hJ hx
  refine ⟨r, hr, hinc, fun {a b c} e f g hsub hmeet => ?_⟩
  have hT := isCompl_of_admissible_triangle_inter_joint hJ hJP (convex_ball x r)
    hfront hsub e f g hmeet
  let T : Set V := convexHull ℝ {a.val, b.val, c.val}
  have heq : T ∩ (C.codimensionGE 2).support = T ∩ J := by
    ext z
    constructor
    · rintro ⟨hzT, hzC⟩
      exact ⟨hzT, (hskel ▸ ⟨hsub hzT, hzC⟩ : z ∈ Metric.ball x r ∩ J).2⟩
    · rintro ⟨hzT, hzJ⟩
      exact ⟨hzT, subset_support (C.cellsOfCodimension_subset_cells_codimensionGE 2 hJ) hzJ⟩
  obtain ⟨p, hp, hpJ⟩ := hmeet
  have hd : Disjoint (affineSpan ℝ ({a.val, b.val, c.val} : Set V)).direction
      (affineSpan ℝ J).direction := by
    rw [direction_affineSpan]
    exact hT.disjoint.symm
  have hs : (T ∩ J).Subsingleton :=
    ((affineSpan ℝ ({a.val, b.val, c.val} : Set V)).subsingleton_inter_of_disjoint_direction
      (affineSpan ℝ J) hd).anti (inter_subset_inter (convexHull_subset_affineSpan _)
        (subset_affineSpan ℝ J))
  refine ⟨hT, p, ?_, heq.trans (hs.eq_singleton_of_mem ⟨hp, hpJ⟩)⟩
  rw [← intrinsicClosure_sdiff_intrinsicFrontier]
  exact ⟨subset_intrinsicClosure hpJ, fun hf => disjoint_left.mp hfront (hsub hp) hf⟩

end TauCeti.FinitePolyhedralComplex
