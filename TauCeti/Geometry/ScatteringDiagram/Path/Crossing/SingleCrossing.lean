/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import TauCeti.Combinatorics.Quiver.Vertices
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Single-wall subdivisions in finite polyhedral complexes

On an admissible segment in a polyhedral complex, each crossing time determines
a unique wall cell. Subdividing at allowed vertices reduces an admissible polygonal
path to segments that each meet at most one wall of the complex.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/SingleCrossing.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author Codex. The split between
successive crossings is adapted from `Mei/Geometry/ScatteringDiagram/LocalProduct.lean`
at the same commit and under the same license. Original author Claude.
-/

public section

open Set TauCeti.WallComplement

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)
  {x y : WallComplement (fun Q : C.walls => (Q : Set V))}

/-- If an admissible segment crosses two walls at different times, it can be split
at an allowed vertex between those times, with fewer crossings on each piece. -/
theorem exists_subdivide_orderedCrossings_length_lt (e : x ⟶ y)
    {P Q : C.walls} {s t : ℝ} (hs : (P, s) ∈ crossings x y) (ht : (Q, t) ∈ crossings x y)
    (hst : s < t) :
    ∃ (r : ℝ) (z : WallComplement (fun P : C.walls => (P : Set V))) (e₁ : x ⟶ z) (e₂ : z ⟶ y),
      r ∈ Ioo s t ∧ z.val = AffineMap.lineMap x.val y.val r ∧
        (C.orderedCrossings e₁).length < (C.orderedCrossings e).length ∧
        (C.orderedCrossings e₂).length < (C.orderedCrossings e).length := by
  let T := Prod.snd '' crossings x y
  have hd : Dense Tᶜ := (e.down.finite_crossings.image Prod.snd).countable.dense_compl ℝ
  obtain ⟨r, hrT, hr⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hst)
  have hrI : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨(mem_Ioo_of_mem_crossings hs).1.trans hr.1, hr.2.trans (mem_Ioo_of_mem_crossings ht).2⟩
  let z : WallComplement (fun P : C.walls => (P : Set V)) :=
    ⟨AffineMap.lineMap x.val y.val r, fun W hW =>
      hrT ⟨(W, r), (mem_crossings x y W r).mpr ⟨Ioo_subset_Icc_self hrI, hW⟩, rfl⟩⟩
  let e₁ : x ⟶ z := ⟨e.down.subdivide_left ⟨hrI.1, hrI.2.le⟩ rfl⟩
  let e₂ : z ⟶ y := ⟨e.down.subdivide_right ⟨hrI.1.le, hrI.2⟩ rfl⟩
  have hs₁ : (P, s / r) ∈ C.orderedCrossings e₁ := by
    rw [C.mem_orderedCrossings, mem_crossings_subdivide_left rfl ⟨hrI.1, hrI.2.le⟩]
    exact ⟨by simpa only [div_mul_cancel₀ _ hrI.1.ne'] using hs,
      (div_le_one hrI.1).mpr hr.1.le⟩
  have ht₂ : (Q, (t - r) / (1 - r)) ∈ C.orderedCrossings e₂ := by
    have hr' : 0 < 1 - r := sub_pos.mpr hrI.2
    have htime : 1 - (1 - (t - r) / (1 - r)) * (1 - r) = t := by
      field_simp [hr'.ne']
      ring
    rw [C.mem_orderedCrossings, mem_crossings_subdivide_right rfl ⟨hrI.1.le, hrI.2⟩, htime]
    exact ⟨ht, div_nonneg (sub_nonneg.mpr hr.2.le) hr'.le⟩
  have hlen : (C.orderedCrossings e).length =
      (C.orderedCrossings e₁).length + (C.orderedCrossings e₂).length := by
    rw [C.orderedCrossings_subdivide e e₁ e₂ hrI rfl, List.length_append, List.length_map,
      List.length_map]
  have hl₁ := List.length_pos_of_mem hs₁
  have hl₂ := List.length_pos_of_mem ht₂
  exact ⟨r, z, e₁, e₂, hr, rfl, by omega, by omega⟩

/-- Split an admissible segment at allowed interior points until each piece
crosses at most one wall of the complex. -/
theorem exists_segment_subdivision_subsingleton_crossings (e : x ⟶ y) :
    ∃ q : AdmissiblePLPath x y, e.toPath.IsSubdivision q ∧
      q.vertices.IsChain (fun u v => (crossings (V := V) u v).Subsingleton) := by
  generalize hn : (C.orderedCrossings e).length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    cases hc : C.orderedCrossings e with
    | nil =>
      refine ⟨e.toPath, .refl _, ?_⟩
      simp only [Quiver.Path.vertices_toPath, List.isChain_pair]
      intro a ha
      exact (List.not_mem_nil (hc ▸ (C.mem_orderedCrossings e a).mpr ha)).elim
    | cons a l =>
      cases l with
      | nil =>
        refine ⟨e.toPath, .refl _, ?_⟩
        simp only [Quiver.Path.vertices_toPath, List.isChain_pair]
        intro b hb c hc'
        have hb' := hc ▸ (C.mem_orderedCrossings e b).mpr hb
        have hc'' := hc ▸ (C.mem_orderedCrossings e c).mpr hc'
        exact (List.mem_singleton.mp hb').trans (List.mem_singleton.mp hc'').symm
      | cons b l =>
        obtain ⟨P, s⟩ := a
        obtain ⟨Q, t⟩ := b
        have hpair := C.pairwise_orderedCrossings e
        rw [hc, List.pairwise_cons] at hpair
        have hs := (C.mem_orderedCrossings e (P, s)).mp (by simp [hc])
        have ht := (C.mem_orderedCrossings e (Q, t)).mp (by simp [hc])
        obtain ⟨r, z, e₁, e₂, hr, hz, h₁, h₂⟩ := C.exists_subdivide_orderedCrossings_length_lt
          e hs ht (hpair.1 _ List.mem_cons_self)
        have hrI : r ∈ Ioo (0 : ℝ) 1 :=
          ⟨(mem_Ioo_of_mem_crossings hs).1.trans hr.1, hr.2.trans (mem_Ioo_of_mem_crossings ht).2⟩
        obtain ⟨p, hp, hp₁⟩ := ih _ (hn ▸ h₁) e₁ rfl
        obtain ⟨q, hq, hq₁⟩ := ih _ (hn ▸ h₂) e₂ rfl
        exact ⟨p.comp q, (Quiver.Path.IsSubdivision.split e e₁ e₂ hrI hz).trans (hp.comp hq),
          (Quiver.Path.isChain_vertices_comp p q).mpr ⟨hp₁, hq₁⟩⟩

/-- A polygonal path in a finite polyhedral complex has a subdivision in which
each segment meets at most one wall of the complex. -/
theorem exists_subdivision_subsingleton_crossings (p : AdmissiblePLPath x y) :
    ∃ q : AdmissiblePLPath x y, p.IsSubdivision q ∧
      q.vertices.IsChain (fun u v => (crossings (V := V) u v).Subsingleton) := by
  induction p with
  | nil => exact ⟨.nil, .refl _, by simp⟩
  | cons p e ih =>
    obtain ⟨q, hq, hsmall⟩ := ih
    obtain ⟨r, hr, hrsmall⟩ := C.exists_segment_subdivision_subsingleton_crossings e
    exact ⟨q.comp r, .comp hq hr, (Quiver.Path.isChain_vertices_comp q r).mpr ⟨hsmall, hrsmall⟩⟩

end TauCeti.FinitePolyhedralComplex
