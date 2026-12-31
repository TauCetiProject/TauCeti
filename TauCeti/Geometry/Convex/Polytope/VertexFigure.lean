/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import TauCeti.Analysis.Convex.Exposed.Face
public import TauCeti.Geometry.Convex.Polytope.Basic

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Exposed.Hull
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.AffineSpace.Ordered

/-!
# Vertex figures of a convex polytope

A vertex `v` of a convex polytope `P` is separated from the remaining vertices by a hyperplane
`{x | l x = c}` with `c < l v`. The section `Q = P ∩ {x | l x = c}` is again a polytope: it is a
hyperplane slice of `P`. Faces of `P` through `v` meet the hyperplane in faces of `Q` of rank one
less, and every face of `Q` arises from exactly one face of `P` through `v`. The section `Q` is a
vertex figure of `P` at `v`. At a one-point polytope the section is empty.

The correspondence records the faces of `P` incident to `v` as the faces of `Q`.

## Main results

* `Set.IsConvexPolytope.exists_separating_hyperplane_vertex`: a vertex is strictly separated from
  the other vertices by a hyperplane.
* `Set.IsConvexPolytope.faceRank_inter_hyperplane_add_one`: a face through the vertex meets the
  hyperplane in a set of rank one less.
* `Set.IsConvexPolytope.existsUnique_face_of_inter_hyperplane`: every face of the section comes
  from a unique face through the vertex.
* `Set.IsConvexPolytope.vertexFigure_faces`: the bundled correspondence.

## References

* G. M. Ziegler, *Discrete Geometry I*, preliminary lecture notes, FU Berlin, winter term 2013/14,
  Propositions 2.30 and 2.32,
  `https://wikis.fu-berlin.de/download/attachments/528515139/Ziegler%20DiscGeo%20Lec%20Notes%20Parts%201-9.pdf`.
* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Section 2.1.
-/

public section

open AffineMap AffineSubspace Module Set

namespace Set

namespace IsConvexPolytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {P : Set E} {v : E} {l : StrongDual ℝ E} {c : ℝ}

/-- A vertex of a convex polytope is strictly separated from the remaining vertices by a
hyperplane. -/
theorem exists_separating_hyperplane_vertex [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [LocallyConvexSpace ℝ E]
    (hP : IsConvexPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    ∃ (l : StrongDual ℝ E) (c : ℝ),
      c < l v ∧ ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c := by
  have hsepP : v ∉ convexHull ℝ (P \ {v}) :=
    ((hP.convex.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).1 hv).2
  have hsep : v ∉ convexHull ℝ (P.extremePoints ℝ \ {v}) := fun hvH =>
    hsepP (convexHull_mono (sdiff_subset_sdiff extremePoints_subset Subset.rfl) hvH)
  have hclosed : IsClosed (convexHull ℝ (P.extremePoints ℝ \ {v})) :=
    (hP.finite_extremePoints.subset sdiff_subset).isClosed_convexHull ℝ
  obtain ⟨l, c, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hsep
  exact ⟨l, c, hgt, fun w hw hwv => hlt w (subset_convexHull ℝ _ ⟨hw, hwv⟩)⟩

/-- A segment in a convex set `S` from a point strictly above `c` to a point strictly below `c`
meets `S ∩ {x | l x = c}` at an interior parameter. -/
private theorem exists_lineMap_mem_inter_hyperplane {S : Set E} (hS : Convex ℝ S) {w : E}
    (hvS : v ∈ S) (hwS : w ∈ S) (hlv : c < l v) (hw : l w < c) :
    ∃ t ∈ Ioo (0 : ℝ) 1, lineMap v w t ∈ S ∩ {x | l x = c} := by
  obtain ⟨t, ht, hpc⟩ := l.toLinearMap.toAffineMap.exists_lineMap_eq_of_gt hlv hw
  exact ⟨t, ht, hS.lineMap_mem hvS hwS ⟨ht.1.le, ht.2.le⟩, hpc⟩

/-- A face through a separated vertex meets the hyperplane as soon as it is not the vertex
itself. -/
theorem nonempty_inter_hyperplane_of_ne_singleton (hP : IsConvexPolytope P)
    (hlv : c < l v) (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {F : Set E}
    (hF : IsExposed ℝ P F) (hvF : v ∈ F) (hne : F ≠ {v}) :
    (F ∩ {x | l x = c}).Nonempty := by
  have hPF := hP.of_isExposed hF
  obtain ⟨w, hwF, hwv⟩ : ∃ w ∈ F.extremePoints ℝ, w ≠ v := by
    by_contra! h
    have hsub : F.extremePoints ℝ ⊆ {v} := fun w hw => h w hw
    have hFeq : F = {v} :=
      Subset.antisymm
        (hPF.convexHull_extremePoints ▸
          (convexHull_mono hsub).trans (convexHull_singleton v).subset)
        (singleton_subset_iff.2 hvF)
    exact hne hFeq
  have hwP : w ∈ P.extremePoints ℝ := hF.isExtreme.extremePoints_subset_extremePoints hwF
  obtain ⟨t, -, hmem⟩ :=
    exists_lineMap_mem_inter_hyperplane (hF.convex hP.convex) hvF hwF.1 hlv (hlt w hwP hwv)
  exact ⟨lineMap v w t, hmem⟩

/-- If the section of a face through `v` is empty, the face is the vertex itself. -/
private theorem eq_singleton_of_inter_hyperplane_empty (hP : IsConvexPolytope P)
    (hlv : c < l v) (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {F : Set E}
    (hF : IsExposed ℝ P F) (hvF : v ∈ F) (hG : F ∩ {x | l x = c} = ∅) : F = {v} := by
  by_contra hne
  exact (nonempty_inter_hyperplane_of_ne_singleton hP hlv hlt hF hvF hne).ne_empty hG

/-- The affine hull of a face through a separated vertex is spanned by the vertex and the
section of the face. -/
theorem affineSpan_eq_affineSpan_insert_inter_hyperplane (hP : IsConvexPolytope P)
    (hlv : c < l v) (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {F : Set E}
    (hF : IsExposed ℝ P F) (hvF : v ∈ F) :
    affineSpan ℝ F = affineSpan ℝ (insert v (F ∩ {x | l x = c})) := by
  refine le_antisymm ?_ (affineSpan_mono ℝ (insert_subset hvF inter_subset_left))
  have hPF := hP.of_isExposed hF
  have hspanF : affineSpan ℝ F = affineSpan ℝ (F.extremePoints ℝ) := by
    conv_lhs => rw [← hPF.convexHull_extremePoints]
    rw [affineSpan_convexHull]
  rw [hspanF, affineSpan_le]
  intro w hw
  rcases eq_or_ne w v with rfl | hwv
  · exact subset_affineSpan ℝ _ (mem_insert _ _)
  · have hwP : w ∈ P.extremePoints ℝ := hF.isExtreme.extremePoints_subset_extremePoints hw
    obtain ⟨t, ht, hmem⟩ :=
      exists_lineMap_mem_inter_hyperplane (hF.convex hP.convex) hvF hw.1 hlv (hlt w hwP hwv)
    have hpair : ({v, lineMap v w t} : Set E) ⊆ insert v (F ∩ {x | l x = c}) :=
      pair_subset (mem_insert _ _) (mem_insert_of_mem _ hmem)
    exact affineSpan_mono ℝ hpair (AffineMap.mem_affineSpan_pair_lineMap ht.1.ne')

/-- A separated vertex does not lie in the affine hull of a section of a face. -/
private theorem notMem_affineSpan_inter_hyperplane (hlv : c < l v) {F : Set E} :
    v ∉ affineSpan ℝ (F ∩ {x | l x = c}) := fun hv =>
  hlv.ne' <|
    AffineMap.eqOn_affineSpan
      (f := l.toLinearMap.toAffineMap) (g := AffineMap.const ℝ E c)
      (s := F ∩ {x | l x = c}) (fun _ hy => hy.2) hv

/-- A face through a separated vertex meets the hyperplane in a set of rank one less. -/
theorem faceRank_inter_hyperplane_add_one (hP : IsConvexPolytope P)
    (hlv : c < l v) (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {F : Set E}
    (hF : IsExposed ℝ P F) (hvF : v ∈ F) :
    faceRank (F ∩ {x | l x = c}) + 1 = faceRank F := by
  have hFne : F.Nonempty := ⟨v, hvF⟩
  rcases (F ∩ {x | l x = c}).eq_empty_or_nonempty with hG | hG
  · have hFsing := eq_singleton_of_inter_hyperplane_empty hP hlv hlt hF hvF hG
    rw [hG, hFsing, faceRank_empty, faceRank_singleton]
  · have hspan := affineSpan_eq_affineSpan_insert_inter_hyperplane hP hlv hlt hF hvF
    have : FiniteDimensional ℝ (vectorSpan ℝ F) :=
      (hP.of_isExposed hF).finiteDimensional_vectorSpan
    have : FiniteDimensional ℝ (vectorSpan ℝ (F ∩ {x | l x = c})) :=
      Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ inter_subset_left)
    have hvec : vectorSpan ℝ F = vectorSpan ℝ (insert v (F ∩ {x | l x = c})) := by
      rw [← direction_affineSpan, hspan, direction_affineSpan]
    rw [hFne.faceRank_eq, hG.faceRank_eq, hvec,
      hG.finrank_vectorSpan_insert_of_notMem_affineSpan (notMem_affineSpan_inter_hyperplane hlv)]

/-- A face through a separated vertex `v` is the intersection of `P` with the affine hull of `v`
and the section of the face. -/
private theorem face_eq_inter_affineSpan_insert (hP : IsConvexPolytope P)
    (hlv : c < l v) (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {F : Set E}
    (hF : IsExposed ℝ P F) (hvF : v ∈ F) :
    F = P ∩ affineSpan ℝ (insert v (F ∩ {x | l x = c})) := by
  rw [← affineSpan_eq_affineSpan_insert_inter_hyperplane hP hlv hlt hF hvF]
  exact hF.eq_inter_affineSpan

/-- Let `G` be the face of the section `P ∩ {l = c}` on which `b` attains its maximum `b x0`.
If `m = b + μ • l` satisfies `m v = b x0 + μ * c` and attains its maximum on `P` at `v`, then
the maximizers of `m` on `P` meet the hyperplane exactly in `G`. -/
private theorem inter_hyperplane_eq_of_toExposed {b m : StrongDual ℝ E} {μ : ℝ} {x0 : E}
    {G : Set E} (hGb : G = b.toExposed (P ∩ {x | l x = c})) (hx0 : x0 ∈ G)
    (hm_apply : ∀ x, m x = b x + μ * l x) (hmv : m v = b x0 + μ * c)
    (hvm : v ∈ m.toExposed P) :
    m.toExposed P ∩ {x | l x = c} = G := by
  ext x
  rw [hGb] at hx0 ⊢
  simp only [mem_inter_iff, mem_ofPred_eq, m.mem_toExposed_iff_of_mem hvm,
    b.mem_toExposed_iff_of_mem hx0]
  constructor
  · rintro ⟨⟨hxP, hmx⟩, hlc⟩
    have hmx' : m x = b x + μ * c := by rw [hm_apply, hlc]
    exact ⟨⟨hxP, hlc⟩, by linarith⟩
  · rintro ⟨⟨hxP, hlc⟩, hbx⟩
    exact ⟨⟨hxP, by rw [hm_apply, hlc, hbx, hmv]⟩, hlc⟩

/-- If a continuous linear functional is at most its value at a vertex `v` of a polytope `P`
on all vertices of `P`, then `v` is a maximizer of the functional on `P`. -/
private theorem mem_toExposed_of_forall_extremePoints_le (hP : IsConvexPolytope P)
    (hv : v ∈ P.extremePoints ℝ) {m : StrongDual ℝ E}
    (h : ∀ w ∈ P.extremePoints ℝ, m w ≤ m v) : v ∈ m.toExposed P := by
  have h' := subset_convexHull ℝ _
    (show v ∈ m.toExposed (P.extremePoints ℝ) from ⟨hv, h⟩)
  rwa [← m.toExposed_convexHull, hP.convexHull_extremePoints] at h'

/-- Every nonempty face `G` of the section `P ∩ {x | l x = c}` is the section of some face of
`P` containing `v`. -/
private theorem exists_face_of_nonempty_inter_hyperplane
    (hP : IsConvexPolytope P) (hlv : c < l v)
    (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {G : Set E}
    (hG : IsExposed ℝ (P ∩ {x | l x = c}) G) (hGne : G.Nonempty) :
    ∃ F, IsExposed ℝ P F ∧ v ∈ F ∧ F ∩ {x | l x = c} = G := by
  have hv : v ∈ P.extremePoints ℝ := by
    by_contra hv
    obtain ⟨x, hx⟩ := hGne
    have hxQ := hG.subset hx
    have hxP : x ∈ convexHull ℝ (P.extremePoints ℝ) := by
      rw [hP.convexHull_extremePoints]
      exact hxQ.1
    have hxc : l x < c := convexHull_min (t := {y | l y < c})
      (fun w hw => hlt w hw (fun h => hv (h ▸ hw)))
      (convex_halfSpace_lt l.toLinearMap.isLinear c) hxP
    exact hxc.ne hxQ.2
  let Q := P ∩ {x | l x = c}
  obtain ⟨b, hGb⟩ := hG hGne
  obtain ⟨x0, hx0⟩ := hGne
  have hβmax : ∀ x ∈ Q, b x ≤ b x0 := (hGb ▸ hx0).2
  let μ : ℝ := (b x0 - b v) / (l v - c)
  let m : StrongDual ℝ E := b + μ • l
  have hlvc : l v - c ≠ 0 := sub_ne_zero.2 hlv.ne'
  have hm_apply (x : E) : m x = b x + μ * l x := by simp [m]
  have hmv : m v = b x0 + μ * c := by
    rw [hm_apply]
    simp only [μ]
    field_simp [hlvc]
    ring
  have hm_le_vertex : ∀ w ∈ P.extremePoints ℝ, m w ≤ m v := by
    intro w hw
    rcases eq_or_ne w v with rfl | hwv
    · exact le_rfl
    · obtain ⟨t, ht, hpQ⟩ :=
        exists_lineMap_mem_inter_hyperplane hP.convex hv.1 hw.1 hlv (hlt w hw hwv)
      have hmp : lineMap (m v) (m w) t ≤ m v := by
        have heq : lineMap (m v) (m w) t = m (lineMap v w t) :=
          ((m.toLinearMap.toAffineMap).apply_lineMap v w t).symm
        rw [heq, hm_apply, hpQ.2, hmv]
        linarith [hβmax _ hpQ]
      exact (lineMap_le_left_iff_le ht.1).1 hmp
  have hvm : v ∈ m.toExposed P :=
    mem_toExposed_of_forall_extremePoints_le hP hv hm_le_vertex
  exact ⟨m.toExposed P, ContinuousLinearMap.toExposed.isExposed, hvm,
    inter_hyperplane_eq_of_toExposed hGb hx0 hm_apply hmv hvm⟩

/-- Every face of a vertex figure comes from a unique face through the vertex. -/
theorem existsUnique_face_of_inter_hyperplane (hP : IsConvexPolytope P)
    (hv : v ∈ P.extremePoints ℝ) (hlv : c < l v)
    (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {G : Set E}
    (hG : IsExposed ℝ (P ∩ {x | l x = c}) G) :
    ∃! F, IsExposed ℝ P F ∧ v ∈ F ∧ F ∩ {x | l x = c} = G := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases G.eq_empty_or_nonempty with rfl | hGne
    · have hl_le_vertex : ∀ w ∈ P.extremePoints ℝ, l w ≤ l v := by
        intro w hw
        rcases eq_or_ne w v with rfl | hwv
        · exact le_rfl
        · exact ((hlt w hw hwv).trans hlv).le
      have hvl : v ∈ l.toExposed P :=
        mem_toExposed_of_forall_extremePoints_le hP hv hl_le_vertex
      refine ⟨l.toExposed P, ContinuousLinearMap.toExposed.isExposed, hvl, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, l.mem_toExposed_iff_of_mem hvl, mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨-, hxl⟩ hxc
      exact hlv.ne' (hxl ▸ hxc)
    · exact exists_face_of_nonempty_inter_hyperplane hP hlv hlt hG hGne
  · rintro F₁ F₂ ⟨hF₁, hv₁, hsec₁⟩ ⟨hF₂, hv₂, hsec₂⟩
    rw [face_eq_inter_affineSpan_insert hP hlv hlt hF₁ hv₁, hsec₁,
      face_eq_inter_affineSpan_insert hP hlv hlt hF₂ hv₂, hsec₂]

/-- **Vertex figures.** A vertex of a convex polytope is separated from the other vertices by a
hyperplane; every such section is a polytope whose faces are the sections of the faces through
the vertex, with rank dropping by one, and every face of the section arises uniquely. -/
theorem vertexFigure_faces [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [LocallyConvexSpace ℝ E] (hP : IsConvexPolytope P)
    (hv : v ∈ P.extremePoints ℝ) :
    (∃ (l : StrongDual ℝ E) (c : ℝ),
        c < l v ∧ ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) ∧
      ∀ (l : StrongDual ℝ E) (c : ℝ),
        c < l v → (∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) →
          IsConvexPolytope (P ∩ {x | l x = c}) ∧
          (∀ F, IsExposed ℝ P F → v ∈ F →
            IsExposed ℝ (P ∩ {x | l x = c}) (F ∩ {x | l x = c}) ∧
              faceRank (F ∩ {x | l x = c}) + 1 = faceRank F) ∧
          ∀ G, IsExposed ℝ (P ∩ {x | l x = c}) G →
            ∃! F, IsExposed ℝ P F ∧ v ∈ F ∧ F ∩ {x | l x = c} = G :=
  ⟨exists_separating_hyperplane_vertex hP hv, fun l c hlv hlt =>
    ⟨hP.inter_hyperplane l c,
      fun F hF hvF =>
        ⟨by
            have heq : F ∩ (P ∩ {x | l x = c}) = F ∩ {x | l x = c} := by
              ext x
              exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hF.subset hx.1, hx.2⟩⟩
            rw [← heq]
            exact hF.inter_of_subset inter_subset_left,
          faceRank_inter_hyperplane_add_one hP hlv hlt hF hvF⟩,
      fun _ hG => existsUnique_face_of_inter_hyperplane hP hv hlv hlt hG⟩⟩

end IsConvexPolytope

end Set
