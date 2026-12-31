/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import TauCeti.Analysis.Convex.Exposed
public import TauCeti.Analysis.Convex.Exposed.Face
public import TauCeti.Geometry.Convex.Polytope.Basic

import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Polyhedron.Face

/-!
# Vertex figures of a convex polytope

A vertex `v` of a convex polytope `P` is separated from the remaining vertices by a hyperplane
`{x | l x = c}` with `c < l v`. The section `Q = P ∩ {x | l x = c}` is again a polytope: it is a
bounded slice of the polyhedron `P`. Faces of `P` through `v` meet the hyperplane in faces of `Q`
of rank one less, and every face of `Q` arises from exactly one face of `P` through `v`. The
section `Q` is a vertex figure of `P` at `v`. At a one-point polytope the section is empty.

The correspondence records the faces of `P` incident to `v` as the faces of `Q`.

## Main results

* `Set.IsConvexPolytope.exists_separating_hyperplane_vertex`: a vertex is strictly separated from
  the other vertices by a hyperplane.
* `Set.IsConvexPolytope.isConvexPolytope_inter_hyperplane`: the section of a polytope by a
  hyperplane is a polytope.
* `Set.IsConvexPolytope.faceRank_inter_hyperplane`: a face through the vertex meets the hyperplane
  in a set of rank one less.
* `Set.IsConvexPolytope.existsUnique_face_of_inter_hyperplane`: every face of the section comes
  from a unique face through the vertex.
* `Set.IsConvexPolytope.vertexFigure_faces`: the bundled correspondence.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Section 2.1.
-/

public section

open AffineMap AffineSubspace Module Set

namespace Set

namespace IsConvexPolytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Set E} {v : E} {l : StrongDual ℝ E} {c : ℝ}

/-- A vertex of a convex polytope is strictly separated from the remaining vertices by a
hyperplane. -/
theorem exists_separating_hyperplane_vertex (hP : IsConvexPolytope P)
    (hv : v ∈ P.extremePoints ℝ) :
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

/-- The segment from a strictly separated vertex to a point on the far side of the hyperplane
meets the hyperplane at an interior parameter. -/
private theorem exists_lineMap_hyperplane (hlv : c < l v) {w : E} (hw : l w < c) :
    ∃ t ∈ Ioo (0 : ℝ) 1, l (lineMap v w t) = c := by
  let t : ℝ := (l v - c) / (l v - l w)
  have hden : 0 < l v - l w := sub_pos.2 (hw.trans hlv)
  have ht0 : 0 < t := div_pos (sub_pos.2 hlv) hden
  have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  simp only [lineMap_apply_module, map_add, map_smul, smul_eq_mul, t]
  field_simp [hden.ne']
  ring

/-- A point of a segment from `v` that lies on the hyperplane determines the other endpoint as a
point of the line through `v` and the crossing. -/
private theorem mem_affineSpan_insert_of_lineMap {w : E} {t : ℝ} (ht0 : t ≠ 0) :
    w ∈ affineSpan ℝ ({v, lineMap v w t} : Set E) := by
  have hw : w = lineMap v (lineMap v w t) t⁻¹ := by
    rw [lineMap_lineMap_right, inv_mul_cancel₀ ht0, lineMap_apply_one]
  convert lineMap_mem_affineSpan_pair (k := ℝ) t⁻¹ v (lineMap v w t)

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
  obtain ⟨t, ht, hpc⟩ := exists_lineMap_hyperplane hlv (hlt w hwP hwv)
  exact ⟨lineMap v w t,
    (hF.convex hP.convex).segment_subset hvF hwF.1
      (lineMap_mem_segment (𝕜 := ℝ) v w ⟨ht.1.le, ht.2.le⟩), hpc⟩

/-- The section of a convex polytope by a hyperplane is a convex polytope. -/
theorem isConvexPolytope_inter_hyperplane [FiniteDimensional ℝ E] (hP : IsConvexPolytope P)
    (l : StrongDual ℝ E) (c : ℝ) : IsConvexPolytope (P ∩ {x | l x = c}) :=
  isConvexPolytope_iff_isConvexPolyhedron_and_isBounded.2
    ⟨hP.isConvexPolyhedron.inter
        (TauCeti.isConvexPolyhedron_setOf_apply_eq l.toContinuousAffineMap c),
      (hP.isCompact.inter_right (isClosed_eq l.continuous continuous_const)).isBounded⟩

/-- The affine hull of a subset of a hyperplane remains in that hyperplane. -/
private theorem affineSpan_subset_hyperplane {s : Set E} (hs : s ⊆ {x | l x = c}) :
    (affineSpan ℝ s : Set E) ⊆ {x | l x = c} := by
  intro x hx
  have hagree : Set.EqOn (l.toContinuousAffineMap.toAffineMap)
      ((ContinuousAffineMap.const ℝ E c).toAffineMap) s := fun y hy => hs hy
  exact AffineMap.eqOn_affineSpan hagree hx

/-- The affine hull of a face through a separated vertex is spanned by the vertex and the
section of the face. -/
theorem affineSpan_eq_insert_inter_hyperplane (hP : IsConvexPolytope P)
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
    obtain ⟨t, ht, hpc⟩ := exists_lineMap_hyperplane hlv (hlt w hwP hwv)
    have hpF : lineMap v w t ∈ F :=
      (hF.convex hP.convex).segment_subset hvF hw.1
        (lineMap_mem_segment (𝕜 := ℝ) v w ⟨ht.1.le, ht.2.le⟩)
    have hpair : ({v, lineMap v w t} : Set E) ⊆ insert v (F ∩ {x | l x = c}) :=
      pair_subset (mem_insert _ _) (mem_insert_of_mem _ ⟨hpF, hpc⟩)
    exact affineSpan_mono ℝ hpair (mem_affineSpan_insert_of_lineMap ht.1.ne')

/-- A separated vertex does not lie in the affine hull of a section of a face. -/
private theorem notMem_affineSpan_inter_hyperplane (hlv : c < l v) {F : Set E} :
    v ∉ affineSpan ℝ (F ∩ {x | l x = c}) := fun hv =>
  hlv.ne' (affineSpan_subset_hyperplane (s := F ∩ {x | l x = c}) inter_subset_right hv)

/-- A face through a separated vertex meets the hyperplane in a set of rank one less. -/
theorem faceRank_inter_hyperplane [FiniteDimensional ℝ E] (hP : IsConvexPolytope P)
    (hlv : c < l v) (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {F : Set E}
    (hF : IsExposed ℝ P F) (hvF : v ∈ F) :
    faceRank (F ∩ {x | l x = c}) + 1 = faceRank F := by
  have hFne : F.Nonempty := ⟨v, hvF⟩
  rcases (F ∩ {x | l x = c}).eq_empty_or_nonempty with hG | hG
  · have hFsing : F = {v} := by
      by_contra hne
      exact (nonempty_inter_hyperplane_of_ne_singleton hP hlv hlt hF hvF hne).ne_empty hG
    rw [hG, hFsing, faceRank_empty, faceRank_singleton]
  · have hspan := affineSpan_eq_insert_inter_hyperplane hP hlv hlt hF hvF
    have hp : hG.some ∈ F ∩ {x | l x = c} := hG.some_mem
    have hdir : vectorSpan ℝ F =
        Submodule.span ℝ {v -ᵥ hG.some} ⊔ vectorSpan ℝ (F ∩ {x | l x = c}) := by
      rw [← direction_affineSpan, hspan, ← affineSpan_insert_affineSpan,
        direction_affineSpan_insert (subset_affineSpan ℝ _ hp), direction_affineSpan]
    have hnot : (v -ᵥ hG.some) ∉ vectorSpan ℝ (F ∩ {x | l x = c}) := by
      intro hmem
      have : v ∈ affineSpan ℝ (F ∩ {x | l x = c}) :=
        (vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ _ hp) v).1
          (by rwa [direction_affineSpan])
      exact notMem_affineSpan_inter_hyperplane hlv this
    rw [hFne.faceRank_eq, hG.faceRank_eq, hdir, sup_comm,
      Submodule.finrank_sup_span_singleton hnot, add_comm]

/-- A face of a polytope is recovered from its section through a separated vertex. -/
private theorem face_eq_inter_affineSpan_insert (hP : IsConvexPolytope P)
    (hlv : c < l v) (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {F : Set E}
    (hF : IsExposed ℝ P F) (hvF : v ∈ F) :
    F = P ∩ affineSpan ℝ (insert v (F ∩ {x | l x = c})) := by
  rw [← affineSpan_eq_insert_inter_hyperplane hP hlv hlt hF hvF]
  exact hF.eq_inter_affineSpan

/-- If the section of a face through `v` is empty, the face is the vertex itself. -/
private theorem eq_singleton_of_inter_hyperplane_empty (hP : IsConvexPolytope P)
    (hlv : c < l v) (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {F : Set E}
    (hF : IsExposed ℝ P F) (hvF : v ∈ F) (hG : F ∩ {x | l x = c} = ∅) : F = {v} := by
  by_contra hne
  exact (nonempty_inter_hyperplane_of_ne_singleton hP hlv hlt hF hvF hne).ne_empty hG

/-- If a linear functional is at most `m v` at an interior point of the segment from `v` to
`w`, then it is at most `m v` at `w`. -/
private theorem apply_le_of_lineMap_le {m : StrongDual ℝ E} {w : E} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : m (lineMap v w t) ≤ m v) : m w ≤ m v := by
  have hlin : m (lineMap v w t) = (1 - t) * m v + t * m w := by
    simp [lineMap_apply_module, map_add, map_smul]
  have : t * m w ≤ t * m v := by linarith
  exact (mul_le_mul_iff_right₀ ht.1).1 this

/-- The maximizers of a functional that is constant on a section face `G` and bounded by its
value at `v` meet the hyperplane exactly in `G`. -/
private theorem inter_hyperplane_eq_of_toExposed {b m : StrongDual ℝ E} {μ β : ℝ} {G : Set E}
    (hG : IsExposed ℝ (P ∩ {x | l x = c}) G)
    (hGb : G = b.toExposed (P ∩ {x | l x = c}))
    (hm_apply : ∀ x, m x = b x + μ * l x) (hmv : m v = β + μ * c)
    (hβ : ∀ x ∈ G, b x = β) (hβmax : ∀ x ∈ P ∩ {x | l x = c}, b x ≤ β)
    (hm_le : ∀ x ∈ P, m x ≤ m v) (hvP : v ∈ P) :
    m.toExposed P ∩ {x | l x = c} = G := by
  ext x
  constructor
  · intro hx
    have hxQ : x ∈ P ∩ {x | l x = c} := ⟨hx.1.1, hx.2⟩
    have hmx : m x = m v := le_antisymm (hm_le x hx.1.1) (hx.1.2 v hvP)
    have hbx : b x = β := by
      have : m x = b x + μ * c := by rw [hm_apply, hx.2]
      linarith [hmv, hmx]
    rw [hGb]
    exact ⟨hxQ, fun y hy => (hβmax y hy).trans_eq hbx.symm⟩
  · intro hx
    refine ⟨⟨(hG.subset hx).1, fun y hy => ?_⟩, (hG.subset hx).2⟩
    have hmG : m x = m v := by
      have hlc : l x = c := (hG.subset hx).2
      rw [hm_apply, hlc, hβ x hx, hmv]
    exact (hm_le y hy).trans_eq hmG.symm

/-- The face of `P` over a nonempty face of a vertex figure, cut out by a functional tight at
the vertex. -/
private theorem exists_face_of_nonempty_inter_hyperplane
    (hP : IsConvexPolytope P) (hv : v ∈ P.extremePoints ℝ) (hlv : c < l v)
    (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {G : Set E}
    (hG : IsExposed ℝ (P ∩ {x | l x = c}) G) (hGne : G.Nonempty) :
    ∃ F, IsExposed ℝ P F ∧ v ∈ F ∧ F ∩ {x | l x = c} = G := by
  let Q := P ∩ {x | l x = c}
  obtain ⟨b, hGb⟩ := hG hGne
  obtain ⟨x0, hx0⟩ := hGne
  let β : ℝ := b x0
  have hβ : ∀ x ∈ G, b x = β := fun x hx =>
    le_antisymm ((hGb ▸ hx0).2 x (hG.subset hx)) ((hGb ▸ hx).2 x0 (hG.subset hx0))
  have hβmax : ∀ x ∈ Q, b x ≤ β := fun x hx => (hGb ▸ hx0).2 x hx
  let μ : ℝ := (β - b v) / (l v - c)
  let m : StrongDual ℝ E := b + μ • l
  have hlvc : l v - c ≠ 0 := sub_ne_zero.2 hlv.ne'
  have hm_apply (x : E) : m x = b x + μ * l x := by simp [m]
  have hmv : m v = β + μ * c := by
    rw [hm_apply]
    simp only [μ]
    field_simp [hlvc]
    ring
  have hm_le_vertex : ∀ w ∈ P.extremePoints ℝ, m w ≤ m v := by
    intro w hw
    rcases eq_or_ne w v with rfl | hwv
    · exact le_rfl
    · obtain ⟨t, ht, hpc⟩ := exists_lineMap_hyperplane hlv (hlt w hw hwv)
      have hpQ : lineMap v w t ∈ Q :=
        ⟨hP.convex.segment_subset hv.1 hw.1
          (lineMap_mem_segment (𝕜 := ℝ) v w ⟨ht.1.le, ht.2.le⟩), hpc⟩
      refine apply_le_of_lineMap_le ht ?_
      rw [hm_apply, hpc, hmv]
      linarith [hβmax _ hpQ]
  have hm_le : ∀ x ∈ P, m x ≤ m v := by
    intro x hx
    have hxHull : x ∈ convexHull ℝ (P.extremePoints ℝ) := by
      rwa [hP.convexHull_extremePoints]
    exact convexHull_min (fun w hw => hm_le_vertex w hw)
      (convex_halfSpace_le m.toLinearMap.isLinear (m v)) hxHull
  refine ⟨m.toExposed P, ContinuousLinearMap.toExposed.isExposed,
    ⟨hv.1, fun y hy => hm_le y hy⟩, ?_⟩
  exact inter_hyperplane_eq_of_toExposed hG hGb hm_apply hmv hβ hβmax hm_le hv.1

/-- Every face of a vertex figure comes from a unique face through the vertex. -/
theorem existsUnique_face_of_inter_hyperplane [FiniteDimensional ℝ E] (hP : IsConvexPolytope P)
    (hv : v ∈ P.extremePoints ℝ) (hlv : c < l v)
    (hlt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → l w < c) {G : Set E}
    (hG : IsExposed ℝ (P ∩ {x | l x = c}) G) :
    ∃! F, IsExposed ℝ P F ∧ v ∈ F ∧ F ∩ {x | l x = c} = G := by
  have huniq : ∀ F₁ F₂, IsExposed ℝ P F₁ → v ∈ F₁ → F₁ ∩ {x | l x = c} = G →
      IsExposed ℝ P F₂ → v ∈ F₂ → F₂ ∩ {x | l x = c} = G → F₁ = F₂ := by
    intro F₁ F₂ hF₁ hv₁ hsec₁ hF₂ hv₂ hsec₂
    rw [face_eq_inter_affineSpan_insert hP hlv hlt hF₁ hv₁, hsec₁,
      face_eq_inter_affineSpan_insert hP hlv hlt hF₂ hv₂, hsec₂]
  rcases G.eq_empty_or_nonempty with rfl | hGne
  · refine ⟨{v}, ⟨hP.isConvexPolyhedron.isExposed_singleton hv, mem_singleton v, ?_⟩, ?_⟩
    · ext x
      constructor
      · rintro ⟨hx, hxc⟩
        exact (hlv.ne' ((mem_singleton_iff.1 hx) ▸ hxc)).elim
      · intro hx
        exact hx.elim
    · intro F hF
      exact eq_singleton_of_inter_hyperplane_empty hP hlv hlt hF.1 hF.2.1 hF.2.2
  · obtain ⟨F, hF⟩ := exists_face_of_nonempty_inter_hyperplane hP hv hlv hlt hG hGne
    exact ⟨F, hF, fun F' hF' => huniq F' F hF'.1 hF'.2.1 hF'.2.2 hF.1 hF.2.1 hF.2.2⟩

/-- **Vertex figures.** A vertex of a convex polytope is separated from the other vertices by a
hyperplane; every such section is a polytope whose faces are the sections of the faces through
the vertex, with rank dropping by one, and every face of the section arises uniquely. -/
theorem vertexFigure_faces [FiniteDimensional ℝ E] (hP : IsConvexPolytope P)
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
    ⟨isConvexPolytope_inter_hyperplane hP l c,
      fun F hF hvF =>
        ⟨by
            have heq : F ∩ (P ∩ {x | l x = c}) = F ∩ {x | l x = c} := by
              ext x
              exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hF.subset hx.1, hx.2⟩⟩
            rw [← heq]
            exact hF.inter_of_subset inter_subset_left,
          faceRank_inter_hyperplane hP hlv hlt hF hvF⟩,
      fun _ hG => existsUnique_face_of_inter_hyperplane hP hv hlv hlt hG⟩⟩

end IsConvexPolytope

end Set
