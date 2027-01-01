/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocalTopology.Ball
import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge.Genus
import TauCeti.Dynamics.Ergodic.InducedMap.Perm

/-!
# Planarity and vertex counts of rooted balls

The ball of a planar rooted map inherits the planar orientation, as in N. Curien,
*Peeling random planar maps*, §2.1.2, p. 32. More generally, any finite rooted submap of
a finite planar map is planar. This uses monotonicity of total genus under edge deletion
and the connectedness built into a rooted class.

* `TauCeti.RootedMap.IsPlanar.ball` gives planarity at every radius. Conversely,
  planarity of all balls detects planarity of a finite rooted map, so the local
  criterion agrees with the Euler characteristic criterion on finite maps.
* `TauCeti.CombinatorialMap.IsRootedSubmap.vertexCount_eq` counts the vertices met by
  the retained darts, including the root vertex even when there are no darts.
  In particular, the vertex counts of successive balls increase weakly with radius.
-/

open Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D} {S : Set D} {ρ : D} {b : RootedMap} {r : ℕ}

/-- A rooted submap of a finite planar map is planar, including the vertex map on the
empty set of darts. -/
theorem IsRootedSubmap.isPlanar [Finite D] (h : M.IsRootedSubmap S ρ b) (hM : M.IsPlanar) :
    b.IsPlanar := by
  cases b with
  | vertexMap => exact RootedMap.isPlanar_vertexMap
  | ofClass c =>
    obtain ⟨e, he, -⟩ := isRootedSubmap_ofClass.1 h
    exact RootedMap.isPlanar_ofClass_iff.2 (he.isPlanar hM c.isConnected_rep)

/-- A ball about any dart of a finite planar map is planar. -/
theorem IsBall.isPlanar [Finite D] (h : M.IsBall ρ r b) (hM : M.IsPlanar) : b.IsPlanar :=
  (isBall_iff.1 h).isPlanar hM

/-- The vertices of a rooted submap are counted by the vertices incident to retained
darts together with the root vertex. For a nonempty submap the latter is already counted. -/
theorem IsRootedSubmap.vertexCount_eq (h : M.IsRootedSubmap S ρ b) :
    b.vertexCount = (insert (M.vertexOf ρ) (M.vertexOf '' S)).ncard := by
  cases b with
  | vertexMap => simp [isRootedSubmap_vertexMap.1 h]
  | ofClass c =>
    obtain ⟨e, he, rfl⟩ := isRootedSubmap_ofClass.1 h
    have hρ : e (rootDart _) ∈ S := he.range_eq ▸ mem_range_self _
    rw [ncard_insert_of_mem (mem_image_of_mem _ hρ), RootedMap.vertexCount_ofClass,
      vertexCount_def, funext M.vertexOf_def]
    exact Function.Semiconj.orbitCount_eq_ncard_of_inducedMap he.apply_σ he.injective he.range_eq

/-- A rooted submap cannot have more vertices than the ambient map when the latter
has finitely many vertices. -/
theorem IsRootedSubmap.vertexCount_le [Finite M.Vertex] (h : M.IsRootedSubmap S ρ b) :
    b.vertexCount ≤ M.vertexCount := by
  rw [h.vertexCount_eq, ← M.natCard_vertex]
  exact ncard_le_card _

end CombinatorialMap

namespace RootedMap

variable {b : RootedMap}

/-- **Every ball of a planar finite rooted map is planar.** -/
theorem IsPlanar.ball (h : b.IsPlanar) (r : ℕ) : (ball r b).IsPlanar := by
  cases b with
  | vertexMap => simp
  | ofClass c =>
    exact (ball_ofClass_eq_iff.1 rfl).isPlanar (isPlanar_ofClass_iff.1 h)

/-- A finite rooted map is planar iff all its balls are planar. -/
theorem isPlanar_iff_forall_ball : b.IsPlanar ↔ ∀ r, (ball r b).IsPlanar := by
  refine ⟨IsPlanar.ball, fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := (eventually_ball_eq_self b).exists
  exact hr ▸ h r

/-- Taking a ball cannot increase the number of vertices. -/
theorem vertexCount_ball_le (r : ℕ) (b : RootedMap) : (ball r b).vertexCount ≤ b.vertexCount := by
  cases b with
  | vertexMap => simp
  | ofClass c =>
    rw [vertexCount_ofClass]
    exact (CombinatorialMap.isBall_iff.1 (ball_ofClass_eq_iff.1 rfl)).vertexCount_le

/-- The number of vertices in a ball is nondecreasing in the radius. -/
theorem monotone_vertexCount_ball (b : RootedMap) : Monotone fun r ↦ (ball r b).vertexCount := by
  intro r R hr
  simpa only [ball_ball hr] using vertexCount_ball_le r (ball R b)

end RootedMap

end TauCeti
