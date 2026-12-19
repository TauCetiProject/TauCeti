/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Escape
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Sum
public import TauCeti.Geometry.ScatteringDiagram.Path.Escape

/-!
# Escape from outgoing directed walls

An outgoing directed wall lies in a closed half-space whose defining linear functional
is strictly positive in its projected degree direction. Consequently every compact set
eventually misses the wall under translation along that direction, uniformly over the
compact set and for every actual degree on the wall's supported ray. Conversely,
uniform compact escape characterizes outgoing walls.

For a finite family of directed walls, if every wall carrying a nonidentity label (or
nonzero additive coefficient) is outgoing with a common degree `n` on its supported ray,
any two off-wall points can be joined by an admissible polygonal path with trivial
transport. When every admissible loop at the basepoint has trivial transport, the path
product or signed crossing sum vanishes along every admissible path from that basepoint.
Walls with trivial label remain unrestricted and may still constrain admissibility.

This is the geometric escape step in the uniqueness argument of Travis Mandel,
*Scattering diagrams, theta functions, and refined tropical curve counts*, Theorem 2.6,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5).

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedWall/Escape.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0, original copyright 2026
Mei contributors, original author Codex).
-/

public section

open Filter Set TauCeti.WallComplement

namespace TauCeti.DirectedWall

variable {Γ Λ R V L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

section SingleWall

variable {W : DirectedWall (d := d) h H}

/-- A wall is outgoing precisely when its projected primitive degree lies outside the
recession cone of its support. -/
theorem outgoing_iff_notMem_recessionCone :
    W.Outgoing ↔ i (ρ W.ray.generator) ∉ recessionCone ℝ W.support := by
  rw [W.outgoing_iff, mem_recessionCone]
  push Not
  rfl

/-- An outgoing wall admits a continuous linear functional positive on its projected
primitive degree and bounded above on its support. -/
theorem Outgoing.exists_pos_bound (hW : W.Outgoing) :
    ∃ (f : V →L[ℝ] ℝ) (c : ℝ),
      0 < f (i (ρ W.ray.generator)) ∧ ∀ x ∈ W.support, f x ≤ c :=
  W.isConvexPolyhedron.exists_pos_bound_of_notMem_recessionCone
    (W.outgoing_iff_notMem_recessionCone.mp hW)

/-- An outgoing wall admits a continuous linear functional positive on the projected
direction of any actual degree on its ray and bounded above on its support. -/
theorem Outgoing.exists_pos_bound_of_mem_rayDegrees (hW : W.Outgoing)
    {n : Γ} (hn : n ∈ W.ray.rayDegrees) :
    ∃ (f : V →L[ℝ] ℝ) (c : ℝ), 0 < f (i (ρ n)) ∧ ∀ x ∈ W.support, f x ≤ c :=
  W.isConvexPolyhedron.exists_pos_bound_of_notMem_recessionCone (hW.notMem_recessionCone hn)

/-- Far translates of a compact set along the projected primitive degree uniformly miss
an outgoing wall. -/
theorem Outgoing.eventually_forall_notMem_support (hW : W.Outgoing)
    {K : Set V} (hK : IsCompact K) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ K, x + t • i (ρ W.ray.generator) ∉ W.support :=
  W.isConvexPolyhedron.eventually_forall_notMem_add_smul
    (W.outgoing_iff_notMem_recessionCone.mp hW) hK

/-- Far translates of a compact set along any actual degree on the ray of an outgoing
wall uniformly miss the wall. -/
theorem Outgoing.eventually_forall_notMem_support_of_mem_rayDegrees (hW : W.Outgoing)
    {n : Γ} (hn : n ∈ W.ray.rayDegrees) {K : Set V} (hK : IsCompact K) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ K, x + t • i (ρ n) ∉ W.support :=
  W.isConvexPolyhedron.eventually_forall_notMem_add_smul (hW.notMem_recessionCone hn) hK

/-- Uniform compact escape along the projected primitive degree characterizes outgoing
walls, including walls with zero projected degree. -/
theorem outgoing_iff_eventually_forall_notMem_support :
    W.Outgoing ↔
      ∀ K : Set V, IsCompact K →
        ∀ᶠ t : ℝ in atTop, ∀ x ∈ K, x + t • i (ρ W.ray.generator) ∉ W.support := by
  refine ⟨fun hW _ hK => hW.eventually_forall_notMem_support hK, fun hesc => ?_⟩
  obtain ⟨x, hx⟩ := W.support_nonempty
  obtain ⟨t, ht, hnot⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hesc {x} isCompact_singleton)).exists
  exact W.outgoing_iff.mpr ⟨x, hx, t, ht, hnot x (mem_singleton x)⟩

/-- Uniform compact escape along any actual degree on the supported ray characterizes
outgoing walls. -/
theorem outgoing_iff_eventually_forall_notMem_support_of_mem_rayDegrees
    {n : Γ} (hn : n ∈ W.ray.rayDegrees) :
    W.Outgoing ↔
      ∀ K : Set V, IsCompact K →
        ∀ᶠ t : ℝ in atTop, ∀ x ∈ K, x + t • i (ρ n) ∉ W.support := by
  refine ⟨fun hW _ hK => hW.eventually_forall_notMem_support_of_mem_rayDegrees hn hK,
    fun hesc => W.outgoing_iff_notMem_recessionCone.mpr fun hrec => ?_⟩
  obtain ⟨x, hx⟩ := W.support_nonempty
  obtain ⟨t, ht, hnot⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hesc {x} isCompact_singleton)).exists
  have hrec' :=
    (W.incoming_iff_of_mem_rayDegrees hn).mp (W.incoming_iff.mpr (mem_recessionCone.mp hrec))
  exact hnot x (mem_singleton x) (mem_recessionCone.mp hrec' x hx t ht)

end SingleWall

section FiniteFamily

/-- Far translates of a compact set along a common ray degree uniformly miss every wall
in a finite family of outgoing walls carrying that degree. -/
theorem eventually_forall_notMem_support_of_outgoing {ι : Type*} [Finite ι]
    (W : ι → DirectedWall (d := d) h H) {n : Γ}
    (hout : ∀ j, (W j).Outgoing ∧ n ∈ (W j).ray.rayDegrees)
    {K : Set V} (hK : IsCompact K) :
    ∀ᶠ t : ℝ in atTop, ∀ j, ∀ x ∈ K, x + t • i (ρ n) ∉ (W j).support :=
  eventually_all.mpr fun j =>
    (hout j).1.eventually_forall_notMem_support_of_mem_rayDegrees (hout j).2 hK

/-- If every wall with nonidentity label is outgoing with a common degree `n` on its ray,
any two off-wall points admit an admissible polygonal path with identity transport. -/
theorem exists_wallPathProduct_eq_one_of_outgoing {ι G : Type*} [Finite ι] [Group G]
    (W : ι → DirectedWall (d := d) h H) (label : ι → G)
    (hcomm : ∀ j k, affineSpan ℝ (W j).support = affineSpan ℝ (W k).support →
      Commute (label j) (label k))
    {n : Γ} (hout : ∀ j, label j ≠ 1 → (W j).Outgoing ∧ n ∈ (W j).ray.rayDegrees)
    (x y : WallComplement fun j => (W j).support) :
    ∃ q : AdmissiblePLPath x y,
      q.wallPathProduct (fun j => h.realCharacter (W j).normal) label hcomm = 1 := by
  refine AdmissiblePLPath.exists_wallPathProduct_eq_one_of_notMem_recessionCone
    (fun j => (W j).isConvexPolyhedron) (fun j => (W j).finrank_direction_add_one)
    (v := i (ρ n)) (fun j hj => ?_) (fun j hj => ?_) x y
  · obtain ⟨-, a, -, hn⟩ := SupportedRay.mem_rayDegrees.mp (hout j hj).2
    exact (W j).geometricDirection_mem_direction_support_of_eq_zsmul hn
  · exact (hout j hj).1.notMem_recessionCone (hout j hj).2

/-- A wall path product that is trivial on all admissible loops at `x` is trivial on every
admissible path from `x`, if each wall with nonidentity label is outgoing with `n` on its
supported ray. -/
theorem wallPathProduct_eq_one_of_outgoing {ι G : Type*} [Finite ι] [Group G]
    (W : ι → DirectedWall (d := d) h H) (label : ι → G)
    (hcomm : ∀ j k, affineSpan ℝ (W j).support = affineSpan ℝ (W k).support →
      Commute (label j) (label k))
    {n : Γ} (hout : ∀ j, label j ≠ 1 → (W j).Outgoing ∧ n ∈ (W j).ray.rayDegrees)
    {x y : WallComplement fun j => (W j).support}
    (hloop : ∀ q : AdmissiblePLPath x x,
      q.wallPathProduct (fun j => h.realCharacter (W j).normal) label hcomm = 1)
    (p : AdmissiblePLPath x y) :
    p.wallPathProduct (fun j => h.realCharacter (W j).normal) label hcomm = 1 := by
  have hcons : WallComplement.IsConsistent (W := fun j => (W j).support)
      (fun j => h.realCharacter (W j).normal) label hcomm :=
    (WallComplement.isConsistent_iff_wallPathProduct_eq_one_at
      (fun j => (W j).isConvexPolyhedron) (fun j => (W j).finrank_direction_add_one) x).mpr hloop
  obtain ⟨q, hq⟩ := exists_wallPathProduct_eq_one_of_outgoing W label hcomm hout x y
  exact (hcons.wallPathProduct_eq p q).trans hq

/-- If homomorphisms jointly detect the identity, the common ray degree of the outgoing
walls may be chosen separately for each component. -/
theorem wallPathProduct_eq_one_of_outgoing_of_maps {ι G κ : Type*} {K : κ → Type*}
    [Finite ι] [Group G] [∀ a, Group (K a)]
    (W : ι → DirectedWall (d := d) h H) (label : ι → G)
    (hcomm : ∀ j k, affineSpan ℝ (W j).support = affineSpan ℝ (W k).support →
      Commute (label j) (label k))
    (f : ∀ a, G →* K a) (hf : ∀ g, (∀ a, f a g = 1) → g = 1) (n : κ → Γ)
    (hout : ∀ a j, f a (label j) ≠ 1 → (W j).Outgoing ∧ n a ∈ (W j).ray.rayDegrees)
    {x y : WallComplement fun j => (W j).support}
    (hloop : ∀ q : AdmissiblePLPath x x,
      q.wallPathProduct (fun j => h.realCharacter (W j).normal) label hcomm = 1)
    (p : AdmissiblePLPath x y) :
    p.wallPathProduct (fun j => h.realCharacter (W j).normal) label hcomm = 1 := by
  apply hf
  intro a
  rw [Quiver.Path.map_wallPathProduct]
  refine wallPathProduct_eq_one_of_outgoing W (fun j => f a (label j))
    (fun j k hjk => (hcomm j k hjk).map (f a)) (hout a) (fun q => ?_) p
  rw [← Quiver.Path.map_wallPathProduct (hcomm := hcomm), hloop q, map_one]

/-- If every wall with nonzero additive coefficient is outgoing with a common degree `n`
on its ray, any two off-wall points admit an admissible polygonal path with zero crossing
sum. -/
theorem exists_wallCrossingSum_eq_zero_of_outgoing {ι E : Type*} [Finite ι] [AddCommGroup E]
    (W : ι → DirectedWall (d := d) h H) (c : ι → E) {n : Γ}
    (hout : ∀ j, c j ≠ 0 → (W j).Outgoing ∧ n ∈ (W j).ray.rayDegrees)
    (x y : WallComplement fun j => (W j).support) :
    ∃ q : AdmissiblePLPath x y,
      q.wallCrossingSum (fun j => h.realCharacter (W j).normal) c = 0 := by
  obtain ⟨q, hq⟩ := exists_wallPathProduct_eq_one_of_outgoing W (Multiplicative.ofAdd ∘ c)
    (fun _ _ _ => Commute.all _ _) (fun j hj => hout j (by simpa using hj)) x y
  exact ⟨q, by simp [Quiver.Path.wallCrossingSum_eq_toAdd_wallPathProduct, hq]⟩

/-- A signed crossing sum vanishing around all admissible loops at `x` vanishes along all
admissible paths from `x`, if each wall with nonzero coefficient is outgoing with `n` on
its supported ray. -/
theorem wallCrossingSum_eq_zero_of_outgoing {ι E : Type*} [Finite ι] [AddCommGroup E]
    (W : ι → DirectedWall (d := d) h H) (c : ι → E) {n : Γ}
    (hout : ∀ j, c j ≠ 0 → (W j).Outgoing ∧ n ∈ (W j).ray.rayDegrees)
    {x y : WallComplement fun j => (W j).support}
    (hloop : ∀ q : AdmissiblePLPath x x,
      q.wallCrossingSum (fun j => h.realCharacter (W j).normal) c = 0)
    (p : AdmissiblePLPath x y) :
    p.wallCrossingSum (fun j => h.realCharacter (W j).normal) c = 0 := by
  have hprod := wallPathProduct_eq_one_of_outgoing W (Multiplicative.ofAdd ∘ c)
    (fun _ _ _ => Commute.all _ _) (fun j hj => hout j (by simpa using hj))
    (fun q => by
      have hq := hloop q
      rw [Quiver.Path.wallCrossingSum_eq_toAdd_wallPathProduct] at hq
      exact Multiplicative.toAdd.injective (by simpa using hq)) p
  simp [Quiver.Path.wallCrossingSum_eq_toAdd_wallPathProduct, hprod]

end FiniteFamily

end TauCeti.DirectedWall
