/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.Incidence.Basic
public import TauCeti.Geometry.Sphere.Intersection

/-!
# Degrees of freedom for circles

In a Euclidean plane, two distinct circles share at most two points. Thus three points
determine at most one circle. For a prescribed radius, even two distinct points leave at
most two possible circles, since the centres lie on both circles of that radius around
the two points.

These are the Pach–Sharir degrees of freedom conditions for counting point-circle
incidences and, by taking unit circles, pairs of points at distance one. See H. Kaplan,
J. Matoušek and M. Sharir, *Simple proofs of classical theorems in discrete geometry via
the Guth–Katz polynomial partitioning technique*, arXiv:1102.5391v1, Theorem 1.2 and §7.
-/

public section

namespace Finset

open Metric

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace E]
  [NormedAddTorsor V E]

/-- A finite family of circles in a Euclidean plane has three degrees of freedom with
multiplicity two. The circles are counted as sets of points, allowing arbitrary radii. -/
theorem hasDegreesOfFreedom_three_two_of_sphere (Γ : Finset (Set E))
    (hd : Module.finrank ℝ V = 2) (hΓ : ∀ γ ∈ Γ, ∃ c r, γ = sphere c r) :
    HasDegreesOfFreedom Γ 3 2 := by
  refine (hasDegreesOfFreedom_iff_of_lt (by decide) (by decide)).2 ?_
  intro γ hγ δ hδ hne
  obtain ⟨c, r, rfl⟩ := hΓ γ hγ
  obtain ⟨d, s, rfl⟩ := hΓ δ hδ
  rw [← Set.inter_def, Nat.cast_ofNat]
  exact encard_sphere_inter_sphere_le_two_of_finrank_eq_two hd (by grind)

/-- A finite family of circles of one fixed radius in a Euclidean plane has two degrees of
freedom with multiplicity two. In particular this applies to unit circles. -/
theorem hasDegreesOfFreedom_two_two_of_sphere_fixed_radius (Γ : Finset (Set E))
    (hd : Module.finrank ℝ V = 2) {r : ℝ} (hΓ : ∀ γ ∈ Γ, ∃ c, γ = sphere c r) :
    HasDegreesOfFreedom Γ 2 2 := by
  classical
  have h := Γ.hasDegreesOfFreedom_three_two_of_sphere hd fun γ hγ ↦
    (hΓ γ hγ).imp fun _ heq ↦ ⟨r, heq⟩
  refine ⟨h.encard_setOf_mem_and_mem_le, fun T hT ↦ ?_⟩
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hT
  -- Sending each possible centre to its circle covers the family through both points.
  have hsub : {γ : Set E | γ ∈ Γ ∧ ∀ x ∈ ({p, q} : Finset E), x ∈ γ} ⊆
      (fun c ↦ sphere c r) '' (sphere p r ∩ sphere q r) := by
    rintro γ ⟨hγ, hmem⟩
    obtain ⟨c, rfl⟩ := hΓ γ hγ
    simp only [forall_mem_insert, mem_singleton, forall_eq] at hmem
    exact ⟨c, ⟨mem_sphere_comm.1 hmem.1, mem_sphere_comm.1 hmem.2⟩, rfl⟩
  rw [Nat.cast_ofNat]
  exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans
    (encard_sphere_inter_sphere_le_two_of_finrank_eq_two hd (.inl hpq)))

end Finset
