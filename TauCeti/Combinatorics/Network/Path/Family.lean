/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Walk

/-!
# Families of directed paths

This file packages two operations on indexed families of directed walks. `ArrowWalk.extractPath`
chooses a simple path with the same endpoints and using only arrows of the original walk, leaving an
already simple path unchanged. Memberwise extraction therefore preserves arrow-disjointness,
vertex-disjointness and internal disjointness. Memberwise composition preserves arrow-disjointness
when every constituent in the first family is compatible with every constituent in the second.

Subfamilies need no special API: restriction along an injective map is the general theorem
`Pairwise.comp_of_injective`. Trimming families between terminal sets is developed in
`TauCeti.Combinatorics.Network.Path.Trimming`.

## Main results

* `TauCeti.ArrowWalk.extractPath`: extract a simple path without introducing arrows or vertices.
* `TauCeti.ArrowWalk.pairwise_disjoint_arrows_extractPath` and
  `TauCeti.ArrowWalk.pairwise_internallyDisjoint_extractPath`: extraction preserves disjointness.
* `TauCeti.ArrowWalk.isPath_comp`: the criterion for a composition to remain a path.
* `TauCeti.ArrowWalk.pairwise_disjoint_arrows_comp`: compatible arrow-disjoint families may be
  composed memberwise.
-/

public section

open Function

namespace TauCeti.ArrowWalk

universe u v w

variable {V : Type u} {Q : V → V → Type v}
variable {s t x s' t' x' : V}

private noncomputable def extractionData (p : ArrowWalk Q s t) :
    {q : ArrowWalk Q s t // q.IsPath ∧ q.arrows ⊆ p.arrows} := by
  classical
  by_cases hp : p.IsPath
  · exact ⟨p, hp, fun _ ↦ id⟩
  · let h := p.exists_isPath_arrows_subset
    exact ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

/-- Choose a simple path with the same endpoints as `p`, using only arrows traversed by `p`.
An already simple path is left unchanged. -/
noncomputable def extractPath (p : ArrowWalk Q s t) : ArrowWalk Q s t :=
  (extractionData p).val

/-- The path extracted from a directed walk is simple. -/
@[simp]
theorem extractPath_isPath (p : ArrowWalk Q s t) : p.extractPath.IsPath :=
  (extractionData p).property.1

/-- Extracting a path introduces no arrows. -/
theorem arrows_extractPath_subset (p : ArrowWalk Q s t) : p.extractPath.arrows ⊆ p.arrows :=
  (extractionData p).property.2

/-- Extracting a path introduces no vertices. -/
theorem vertices_extractPath_subset (p : ArrowWalk Q s t) : p.extractPath.vertices ⊆ p.vertices :=
  vertices_subset_of_arrows_subset p.arrows_extractPath_subset

/-- Extracting a path from an already simple path leaves it unchanged. -/
@[simp]
theorem IsPath.extractPath_eq_self {p : ArrowWalk Q s t} (hp : p.IsPath) : p.extractPath = p := by
  classical
  simp [extractPath, extractionData, hp]

/-- Extracting paths from two arrow-disjoint walks preserves arrow-disjointness. -/
theorem disjoint_arrows_extractPath {p : ArrowWalk Q s t} {q : ArrowWalk Q s' t'}
    (h : p.arrows.Disjoint q.arrows) : p.extractPath.arrows.Disjoint q.extractPath.arrows := by
  rw [List.disjoint_left] at h ⊢
  exact fun _ hp hq ↦ h (p.arrows_extractPath_subset hp) (q.arrows_extractPath_subset hq)

/-- Extracting paths from two vertex-disjoint walks preserves vertex-disjointness. -/
theorem disjoint_vertices_extractPath {p : ArrowWalk Q s t} {q : ArrowWalk Q s' t'}
    (h : p.vertices.Disjoint q.vertices) :
    p.extractPath.vertices.Disjoint q.extractPath.vertices := by
  rw [List.disjoint_left] at h ⊢
  exact fun _ hp hq ↦ h (p.vertices_extractPath_subset hp) (q.vertices_extractPath_subset hq)

/-- Extracting paths from two internally disjoint walks preserves internal disjointness. -/
theorem InternallyDisjoint.extractPath {p q : ArrowWalk Q s t} (h : p.InternallyDisjoint q) :
    p.extractPath.InternallyDisjoint q.extractPath := by
  rw [internallyDisjoint_def] at h ⊢
  exact fun a ha hb ↦ h a (p.vertices_extractPath_subset ha)
    (q.vertices_extractPath_subset hb)

/-- Extracting paths memberwise preserves pairwise arrow-disjointness. -/
theorem pairwise_disjoint_arrows_extractPath {ι : Type w} {a b : ι → V}
    {P : ∀ i, ArrowWalk Q (a i) (b i)}
    (h : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    Pairwise fun i j ↦ (P i).extractPath.arrows.Disjoint (P j).extractPath.arrows :=
  fun _ _ hij ↦ disjoint_arrows_extractPath (h hij)

/-- Extracting paths memberwise preserves pairwise vertex-disjointness. -/
theorem pairwise_disjoint_vertices_extractPath {ι : Type w} {a b : ι → V}
    {P : ∀ i, ArrowWalk Q (a i) (b i)}
    (h : Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices) :
    Pairwise fun i j ↦ (P i).extractPath.vertices.Disjoint (P j).extractPath.vertices :=
  fun _ _ hij ↦ disjoint_vertices_extractPath (h hij)

/-- Extracting paths memberwise preserves pairwise internal disjointness. -/
theorem pairwise_internallyDisjoint_extractPath {ι : Type w} {P : ι → ArrowWalk Q s t}
    (h : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Pairwise fun i j ↦ (P i).extractPath.InternallyDisjoint (P j).extractPath :=
  fun _ _ hij ↦ InternallyDisjoint.extractPath (h hij)

/-- Extracting an arrow-disjoint family between distinct endpoints leaves its members distinct. -/
theorem injective_extractPath_of_pairwise_disjoint_arrows (hst : s ≠ t) {ι : Type w}
    {P : ι → ArrowWalk Q s t}
    (h : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    Injective fun i ↦ (P i).extractPath :=
  injective_of_pairwise_disjoint_arrows hst (pairwise_disjoint_arrows_extractPath h)

/-- Extracting an internally disjoint family between distinct nonadjacent endpoints leaves its
members distinct. -/
theorem injective_extractPath_of_pairwise_internallyDisjoint (hst : s ≠ t)
    (hadj : IsEmpty (Q s t)) {ι : Type w} {P : ι → ArrowWalk Q s t}
    (h : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Injective fun i ↦ (P i).extractPath :=
  injective_of_pairwise_internallyDisjoint (pairwise_internallyDisjoint_extractPath h)
    fun i ↦ (P i).extractPath.exists_mem_vertices_ne_ne hst hadj

/-- A composition is a path exactly when both constituents are paths and no vertex before the
joining point in the first constituent occurs in the second. -/
theorem isPath_comp (p : ArrowWalk Q s t) (q : ArrowWalk Q t x) :
    (p.comp q).IsPath ↔
      p.IsPath ∧ q.IsPath ∧ p.vertices.dropLast.Disjoint q.vertices := by
  constructor
  · intro h
    refine ⟨h.of_comp_left, h.of_comp_right, ?_⟩
    rw [isPath_def, vertices_comp] at h
    exact List.disjoint_of_nodup_append h
  · rintro ⟨hp, hq, hdisj⟩
    rw [isPath_def, vertices_comp]
    exact List.Nodup.append (List.dropLast_sublist p.vertices |>.nodup ((isPath_def p).mp hp))
      ((isPath_def q).mp hq) hdisj

/-- Two composed directed walks are arrow-disjoint exactly when every constituent on the left is
arrow-disjoint from every constituent on the right. -/
theorem disjoint_arrows_comp_iff (p : ArrowWalk Q s t) (q : ArrowWalk Q t x)
    (r : ArrowWalk Q s' t') (r' : ArrowWalk Q t' x') :
    (p.comp q).arrows.Disjoint (r.comp r').arrows ↔
      (p.arrows.Disjoint r.arrows ∧ p.arrows.Disjoint r'.arrows) ∧
        q.arrows.Disjoint r.arrows ∧ q.arrows.Disjoint r'.arrows := by
  simp only [arrows_comp, List.disjoint_append_left, List.disjoint_append_right]
  tauto

/-- Memberwise composition preserves pairwise arrow-disjointness when the two families are
pairwise arrow-disjoint and every member of the first is arrow-disjoint from every member of the
second. -/
theorem pairwise_disjoint_arrows_comp {ι : Type w} {m : ι → V}
    {P : ∀ i, ArrowWalk Q s (m i)} {R : ∀ i, ArrowWalk Q (m i) x}
    (hP : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows)
    (hR : Pairwise fun i j ↦ (R i).arrows.Disjoint (R j).arrows)
    (hPR : ∀ i j, (P i).arrows.Disjoint (R j).arrows) :
    Pairwise fun i j ↦ ((P i).comp (R i)).arrows.Disjoint
      ((P j).comp (R j)).arrows := by
  intro i j hij
  rw [disjoint_arrows_comp_iff]
  exact ⟨⟨hP hij, hPR i j⟩, (hPR j i).symm, hR hij⟩

end TauCeti.ArrowWalk
