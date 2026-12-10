/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Sum

/-!
# Crossing words in regular neighbourhoods

In a convex region containing a single wall that agrees there with its supporting
hyperplane, the free-group crossing word is a power of that wall's generator determined
by the endpoint sides. Each point outside singular support has a ball where crossing words
are endpoint-independent. This supplies the trivial local loop relations away from joints.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/RegularTransport.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set TauCeti TauCeti.WallComplement

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C : FinitePolyhedralComplex h}
  {x y : WallComplement (fun P : C.walls => (P : Set V))}

namespace TauCeti.FinitePolyhedralComplex

/-- In a convex region where the only wall is the hyperplane slice at height `b`,
the segment word is the generator to the drop in the positive side indicator. -/
theorem segmentCrossingWord_eq_zpow_of_single_wall
    (ν : C.walls → V →ₗ[ℝ] ℝ) (P : C.walls) (b : ℝ) (e : x ⟶ y)
    {U : Set V} (hU : Convex ℝ U) (hx : x.val ∈ U) (hy : y.val ∈ U)
    (hwall : ∀ z ∈ U, z ∈ (P : Set V) ↔ ν P z = b)
    (hother : ∀ Q : C.walls, Q ≠ P → Disjoint U (Q : Set V)) :
    C.segmentCrossingWord ν e = FreeGroup.of P ^
      ((if b < ν P x.val then 1 else 0 : ℤ) - (if b < ν P y.val then 1 else 0)) := by
  classical
  have hseg := hU.segment_subset hx hy
  have hcross {Q : C.walls} {s : ℝ} (hs : (Q, s) ∈ crossings x y) : Q = P := by
    exact not_ne_iff.mp fun hne =>
      notMem_crossings_of_disjoint hU hx hy (hother Q hne) hs
  rw [← crossingExponent_eq_side_sub x y (ν P) b P (fun z hz => hwall z (hseg hz))]
  by_cases hex : ∃ t, (P, t) ∈ crossings x y
  · rw [ite_eq_left hex]
    obtain ⟨t, ht⟩ := hex
    have hlist : C.orderedCrossings e = [(P, t)] := by
      refine (C.orderedCrossings_eq_iff e _).mpr ⟨by simp, fun a => ?_⟩
      rcases a with ⟨Q, s⟩
      refine List.mem_singleton.trans ⟨fun he => he ▸ ht, fun hs => ?_⟩
      have hQP := hcross hs
      subst Q
      exact Prod.ext rfl (e.down.subsingleton_crossing P
        ((mem_crossings x y P s).mp hs) ((mem_crossings x y P t).mp ht))
    simp only [segmentCrossingWord_def, hlist, List.reverse_singleton, List.map_singleton,
      List.prod_singleton, crossingLetter_eq_zpow]
  · have hempty : crossings x y = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro ⟨Q, t⟩ ht
      have hQP := hcross ht
      subst Q
      exact hex ⟨t, ht⟩
    rw [C.segmentCrossingWord_eq_one_of_crossings_eq_empty ν e hempty, ite_eq_right hex, zpow_zero]

end TauCeti.FinitePolyhedralComplex

namespace Quiver.Path

/-- A path in a convex region disjoint from every wall has trivial crossing word. -/
theorem crossingWord_eq_one_of_forall_disjoint (p : AdmissiblePLPath x y)
    (ν : C.walls → V →ₗ[ℝ] ℝ) {U : Set V} (hU : Convex ℝ U)
    (hmiss : ∀ P : C.walls, Disjoint U (P : Set V))
    (hp : ∀ z ∈ p.vertices, z.val ∈ U) :
    p.crossingWord ν = 1 := by
  induction p with
  | nil => simp
  | @cons u v p e ih =>
    have hp' : ∀ z ∈ p.vertices, z.val ∈ U :=
      fun z hz => hp z ((p.mem_vertices_cons e).mpr (.inl hz))
    have he : crossings u v = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro ⟨P, t⟩
      exact notMem_crossings_of_disjoint hU (hp' u p.end_mem_vertices)
        (hp v (p.cons e).end_mem_vertices) (hmiss P)
    rw [crossingWord_cons, C.segmentCrossingWord_eq_one_of_crossings_eq_empty ν e he, ih hp',
      one_mul]

/-- All paths with vertices in a convex region with one hyperplane slice have crossing
word determined by the drop in the endpoint side indicator of that wall. -/
theorem crossingWord_eq_zpow_of_single_wall (p : AdmissiblePLPath x y)
    (ν : C.walls → V →ₗ[ℝ] ℝ) (P : C.walls) (b : ℝ)
    {U : Set V} (hU : Convex ℝ U)
    (hwall : ∀ z ∈ U, z ∈ (P : Set V) ↔ ν P z = b)
    (hother : ∀ Q : C.walls, Q ≠ P → Disjoint U (Q : Set V))
    (hp : ∀ z ∈ p.vertices, z.val ∈ U) :
    p.crossingWord ν = FreeGroup.of P ^
      ((if b < ν P x.val then 1 else 0 : ℤ) - (if b < ν P y.val then 1 else 0)) := by
  induction p with
  | nil => simp
  | @cons u v p e ih =>
    have hp' : ∀ z ∈ p.vertices, z.val ∈ U :=
      fun z hz => hp z ((p.mem_vertices_cons e).mpr (.inl hz))
    rw [crossingWord_cons, C.segmentCrossingWord_eq_zpow_of_single_wall ν P b e hU
      (hp' u p.end_mem_vertices) (hp v (p.cons e).end_mem_vertices) hwall hother, ih hp',
      ← zpow_add]
    congr 1
    omega

end Quiver.Path

namespace TauCeti.FinitePolyhedralComplex

/-- At any point off the singular support of the walls there is a ball in which crossing
words of admissible polygonal paths depend only on their endpoints. -/
theorem exists_ball_crossingWord_eq (C : FinitePolyhedralComplex h)
    (ν : C.walls → V →ₗ[ℝ] ℝ)
    (hν : ∀ P, LinearMap.ker (ν P) ≤ (affineSpan ℝ (P : Set V)).direction)
    {q : V} (hq : q ∉ singularSupport (fun P : C.walls => (P : Set V))) :
    ∃ r > 0, ∀ {x y : WallComplement (fun P : C.walls => (P : Set V))}
      (p p' : AdmissiblePLPath x y),
      (∀ z ∈ p.vertices, z.val ∈ Metric.ball q r) →
      (∀ z ∈ p'.vertices, z.val ∈ Metric.ball q r) → p.crossingWord ν = p'.crossingWord ν := by
  let := h.finiteDimensional
  obtain ⟨r, hr, _, havoid⟩ := exists_ball_subset_compl_singularSupport_and_walls C.isClosed_wall hq
  by_cases hwall : ∃ P : C.walls, q ∈ (P : Set V)
  · obtain ⟨P, hP⟩ := hwall
    have hint := mem_intrinsicInterior_of_notMem_singularSupport (i := P) hP hq
    obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp (mem_intrinsicInterior_iff_eventually.mp hint).2
    have hker := ker_eq_wall_direction_of_le (hν P)
    have hplane (z : V) : z ∈ affineSpan ℝ (P : Set V) ↔ ν P z = ν P q := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ _ hP),
        ← hker, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]
    let ρ := min r s
    have hlocal (z : V) (hz : z ∈ Metric.ball q ρ) : z ∈ (P : Set V) ↔ ν P z = ν P q :=
      ⟨fun hzP => (hplane z).mp (subset_affineSpan ℝ _ hzP), fun he =>
        hball (Metric.ball_subset_ball (min_le_right r s) hz) ((hplane z).mpr he)⟩
    have hother (Q : C.walls) (hne : Q ≠ P) : Disjoint (Metric.ball q ρ) (Q : Set V) := by
      have hqQ : q ∉ (Q : Set V) := fun hqQ =>
        hne (C.eq_of_mem_wall_of_notMem_singularSupport hqQ hP hq)
      exact (subset_compl_iff_disjoint_right.mp (havoid Q hqQ)).mono_left
        (Metric.ball_subset_ball (min_le_left r s))
    exact ⟨ρ, lt_min hr hs, fun p p' hp hp' =>
      (p.crossingWord_eq_zpow_of_single_wall ν P (ν P q) (convex_ball q ρ) hlocal hother hp).trans
      (p'.crossingWord_eq_zpow_of_single_wall ν P (ν P q) (convex_ball q ρ) hlocal hother hp').symm⟩
  · have hmiss (P : C.walls) : Disjoint (Metric.ball q r) (P : Set V) :=
      subset_compl_iff_disjoint_right.mp (havoid P fun hP => hwall ⟨P, hP⟩)
    exact ⟨r, hr, fun p p' hp hp' =>
      (p.crossingWord_eq_one_of_forall_disjoint ν (convex_ball q r) hmiss hp).trans
      (p'.crossingWord_eq_one_of_forall_disjoint ν (convex_ball q r) hmiss hp').symm⟩

/-- Every point outside singular support has a ball in which admissible loops have
trivial crossing word. -/
theorem exists_ball_crossingWord_loop_eq_one (C : FinitePolyhedralComplex h)
    (ν : C.walls → V →ₗ[ℝ] ℝ)
    (hν : ∀ P, LinearMap.ker (ν P) ≤ (affineSpan ℝ (P : Set V)).direction)
    {q : V} (hq : q ∉ singularSupport (fun P : C.walls => (P : Set V))) :
    ∃ r > 0, ∀ {x : WallComplement (fun P : C.walls => (P : Set V))}
      (p : AdmissiblePLPath x x), (∀ z ∈ p.vertices, z.val ∈ Metric.ball q r) →
        p.crossingWord ν = 1 := by
  obtain ⟨r, hr, hword⟩ := C.exists_ball_crossingWord_eq ν hν hq
  refine ⟨r, hr, fun p hp => ?_⟩
  simpa only [Quiver.Path.crossingWord_nil] using
    hword p .nil hp (by
      simpa only [Quiver.Path.vertices_nil, List.mem_singleton, forall_eq] using
        hp _ p.start_mem_vertices)

end TauCeti.FinitePolyhedralComplex
