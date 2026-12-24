/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.Analysis.SierpinskiGasket.CellSeparation
public import TauCeti.Analysis.SierpinskiGasket.LevelGraph

/-!
# Disjoint decomposition of the Sierpiński gasket edges

Each edge belongs to exactly one solid cell of its level. Although two cells can share a
vertex, their intersection cannot contain the two distinct endpoints of an edge.

Consequently the successor edge set is the disjoint union of the three images of the previous
edge set. `sum_edges_succ` splits a sum over these unordered edges without multiplicities;
this is the combinatorial identity used to decompose graph energies into cell energies.
The same decomposition gives `card_edges`, the exact count `3^(m+1)`.

The images of the three side midpoints under the words of level `m` are distinct points outside
`V_m` (`wordMap_midpoint_injective`, `wordMap_midpoint_notMem_vertices`), because a point of a cell
other than its corners lies in no other cell of that level. So prescribing values at these points
never conflicts with values given on `V_m`, nor with each other.

See J. Kigami, *Harmonic calculus on p.c.f. self-similar sets* (1993), Definition 1.6
and Example 8.2.
-/

public section

noncomputable section

open Set

namespace TauCeti.SierpinskiGasket

/-- The two endpoints of a side lie in the solid cell containing that side. -/
private theorem mem_wordMap_image_convexHull_of_mem_side (w : List (Fin 3)) (i : Fin 3)
    {x : Plane}
    (hx : x ∈ s(sierpinskiIFS.wordMap w (corner i),
      sierpinskiIFS.wordMap w (corner (i + 1)))) :
    x ∈ sierpinskiIFS.wordMap w '' convexHull ℝ (range corner) := by
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
    exact mem_image_of_mem _ (subset_convexHull ℝ _ (mem_range_self _))

/-- Two sides with the same endpoints at the same level must have the same cell address. -/
theorem word_eq_of_side_eq {m : ℕ} {w v : Fin m → Fin 3}
    {i j : Fin 3}
    (h : s(sierpinskiIFS.wordMap (List.ofFn w) (corner i),
        sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) =
      s(sierpinskiIFS.wordMap (List.ofFn v) (corner j),
        sierpinskiIFS.wordMap (List.ofFn v) (corner (j + 1)))) :
    w = v := by
  apply List.ofFn_injective
  by_contra hne
  have hs := subsingleton_inter_wordMap_image_convexHull (by simp) hne
  have hmem (x : Plane)
      (hx : x ∈ s(sierpinskiIFS.wordMap (List.ofFn w) (corner i),
        sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1)))) :
      x ∈ sierpinskiIFS.wordMap (List.ofFn w) '' convexHull ℝ (range corner) ∩
        sierpinskiIFS.wordMap (List.ofFn v) '' convexHull ℝ (range corner) :=
    ⟨mem_wordMap_image_convexHull_of_mem_side _ i hx,
      mem_wordMap_image_convexHull_of_mem_side _ j (h ▸ hx)⟩
  have he := hs (hmem _ (Sym2.mem_mk_left _ _)) (hmem _ (Sym2.mem_mk_right _ _))
  exact not_isDiag_of_mem_edges (mk_wordMap_corner_mem_edges (List.ofFn w) i)
    (Sym2.mk_isDiag_iff.mpr he)

/-- Every edge has exactly one cell address of its level. Junction vertices do not cause
edges to be counted twice. -/
theorem existsUnique_word_of_mem_edges {m : ℕ} {e : Sym2 Plane} (he : e ∈ edges m) :
    ∃! w : Fin m → Fin 3, ∃ i : Fin 3,
      s(sierpinskiIFS.wordMap (List.ofFn w) (corner i),
        sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) = e := by
  obtain ⟨w, i, hi⟩ := mem_edges.mp he
  refine ⟨w, ⟨i, hi⟩, ?_⟩
  rintro v ⟨j, hj⟩
  exact word_eq_of_side_eq (hj.trans hi.symm)

/-- The images of the level edges in the three first-level cells are pairwise disjoint. -/
theorem pairwiseDisjoint_image_edges (m : ℕ) :
    Pairwise fun i j : Fin 3 ↦ Disjoint
      ((edges m).image (Sym2.map (cellMap i)))
      ((edges m).image (Sym2.map (cellMap j))) := by
  classical
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro e hei hej
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hei
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hej
  obtain ⟨w, k, rfl⟩ := mem_edges.mp ha
  obtain ⟨v, l, rfl⟩ := mem_edges.mp hb
  have hw : (Fin.cons j v : Fin (m + 1) → Fin 3) = Fin.cons i w := by
    apply word_eq_of_side_eq (i := l) (j := k)
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, IFS.wordMap_cons,
      Function.comp_apply, sierpinskiIFS_apply, Sym2.map_mk] using he
  exact hij (congrFun hw 0).symm

/-- Split an edge sum into its three cell sums. Each unordered edge occurs exactly once. -/
theorem sum_edges_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : Sym2 Plane → M) :
    ∑ e ∈ edges (m + 1), f e =
      ∑ i : Fin 3, ∑ e ∈ edges m, f (e.map (cellMap i)) := by
  classical
  have he : edges (m + 1) = Finset.univ.biUnion
      (fun i : Fin 3 ↦ (edges m).image (Sym2.map (cellMap i))) := by
    apply Finset.coe_injective
    simpa using coe_edges_succ m
  rw [he, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_image fun _ _ _ _ h ↦ Sym2.map.injective (cellMap_injective i) h
  · intro i _ j _ hij
    exact pairwiseDisjoint_image_edges m hij

/-- The level-`m` graph has `3^(m+1)` unordered edges. -/
@[simp]
theorem card_edges (m : ℕ) : (edges m).card = 3 ^ (m + 1) := by
  classical
  induction m with
  | zero =>
    have he : edges 0 = Finset.univ.image (fun i : Fin 3 ↦ s(corner i, corner (i + 1))) := by
      ext e
      simp
    have hinj : Function.Injective (fun i : Fin 3 ↦ s(corner i, corner (i + 1))) := by
      intro i j h
      have hcoord := congrArg (Sym2.map (fun x : Plane ↦ x 0)) h
      fin_cases i <;> fin_cases j <;> norm_num [Sym2.eq_iff, corner_apply_zero] at hcoord <;> rfl
    rw [he, Finset.card_image_of_injective _ hinj]
    simp
  | succ m ih =>
    have h := sum_edges_succ m (fun _ ↦ (1 : ℕ))
    simpa [ih, pow_succ, Nat.mul_comm] using h

/-! ### The images of the side midpoints -/

/-- The midpoint of a side of the triangle lies in the solid triangle. -/
private theorem midpoint_corner_mem_convexHull (i : Fin 3) :
    midpoint ℝ (corner (i + 1)) (corner (i + 2)) ∈ convexHull ℝ (range corner) :=
  (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ (mem_range_self _))
    (subset_convexHull ℝ _ (mem_range_self _))

/-- The images `F_w(midpoint(pᵢ₊₁, pᵢ₊₂))` of the side midpoints under the words of one level are
pairwise distinct: each determines its word and its side. -/
theorem wordMap_midpoint_injective (m : ℕ) :
    Function.Injective fun p : (Fin m → Fin 3) × Fin 3 ↦
      sierpinskiIFS.wordMap (List.ofFn p.1) (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2))) := by
  rintro ⟨w, i⟩ ⟨v, j⟩ h
  obtain rfl : w = v := List.ofFn_injective <| eq_of_wordMap_eq_wordMap (by simp)
    (midpoint_corner_mem_convexHull i) (midpoint_corner_mem_convexHull j)
    (fun ⟨k, hk⟩ ↦ midpoint_corner_ne_corner i k hk.symm) h
  obtain rfl : i = j := midpoint_corner_injective (isSimilarity_sierpinskiIFS.injective_wordMap _ h)
  rfl

/-- The image `F_w(midpoint(pᵢ₊₁, pᵢ₊₂))` of a side midpoint under a word of length `m` is not a
vertex of level `m`. -/
theorem wordMap_midpoint_notMem_vertices {m : ℕ} (w : Fin m → Fin 3) (i : Fin 3) :
    sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2))) ∉
      vertices m := by
  intro hx
  obtain ⟨v, k, hv⟩ := mem_vertices.1 hx
  obtain rfl : w = v := List.ofFn_injective <| eq_of_wordMap_eq_wordMap (by simp)
    (midpoint_corner_mem_convexHull i) (subset_convexHull ℝ _ (mem_range_self k))
    (fun ⟨k, hk⟩ ↦ midpoint_corner_ne_corner i k hk.symm) hv.symm
  exact midpoint_corner_ne_corner i k (isSimilarity_sierpinskiIFS.injective_wordMap _ hv.symm)

end TauCeti.SierpinskiGasket
