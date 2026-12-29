/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Dissection.Tree
public import TauCeti.Combinatorics.Tree.Plane.STree.Binary
import TauCeti.Logic.Equiv.Set

/-!
# Triangulations of a convex polygon and binary trees

For `n ≥ 1`, a triangulation of the convex `(n + 2)`-gon is a dissection into triangles. Every
internal vertex of its plane tree has two children, so the tree comes from a binary tree. The
triangles correspond to the `n` internal nodes, and the sides other than the root side correspond
to the `n + 1` empty subtrees. For `n = 0`, the empty triangulation of the two-vertex polygon
corresponds to the empty binary tree. Together these give the bijection for all `n`.

## Main definitions

* `TauCeti.Polygon.triangulationEquivBinaryTree n`: the bijection.

## Main results

* `TauCeti.Polygon.bijOn_dissectionTree_isTriangulation`: the tree of a triangulation is a bijection
  from the triangulations of the `(n + 2)`-gon onto the plane `{2}`-trees with `2n + 1` vertices and
  `n + 1` leaves.
* `TauCeti.Polygon.toPlaneTree_triangulationEquivBinaryTree`: the binary tree and the triangulation
  have the same plane tree.

## References

* R. P. Stanley, *Catalan Numbers*, Cambridge University Press (2015), Theorem 1.5.1 (i), (ii),
  p. 8.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  §I.5.3, pp. 73–74.
-/

public section

open Finset TauCeti.PlaneTree

namespace TauCeti

namespace Polygon

/-- **Trees of triangulations** (Stanley, *Catalan Numbers*, Theorem 1.5.1). The tree of a
triangulation is a bijection from the triangulations of the convex `(n + 2)`-gon onto the plane
`{2}`-trees with `2n + 1` vertices and `n + 1` leaves. For `n = 0` the polygon has two vertices and
only the empty triangulation, whose tree is a leaf. -/
theorem bijOn_dissectionTree_isTriangulation (n : ℕ) :
    Set.BijOn (fun T ↦ dissectionTree T 0 (0, Fin.last (n + 1)))
      {T : Finset (Fin (n + 2) × Fin (n + 2)) | IsTriangulation (n + 2) T}
      (sTrees {2} (2 * n + 1) (n + 1)) := by
  rcases n with _ | n
  · have h0 : ∀ d : Fin 2 × Fin 2, ¬IsDiagonal 2 d := by decide
    have hleaf : ∀ T, dissectionTree T 0 ((0, Fin.last 1) : Fin 2 × Fin 2) = leaf () := fun T ↦ by
      rw [dissectionTree_of_isSide (isSide_iff.2 rfl), zero_apply, Function.iterate_zero_apply]
    refine ⟨fun T _ ↦ ?_, fun T hT T' hT' _ ↦ ?_, fun t ht ↦ ⟨∅, ?_, ?_⟩⟩
    · have hmem : (leaf () : PlaneTree Unit) ∈ sTrees {2} 1 1 :=
        mem_sTrees_iff.2 ⟨by simp, by simp, by simp⟩
      exact Set.mem_of_eq_of_mem (hleaf T) hmem
    · rw [eq_empty_of_forall_notMem fun d hd ↦ h0 d (hT.isDissection.isDiagonal hd),
        eq_empty_of_forall_notMem fun d hd ↦ h0 d (hT'.isDissection.isDiagonal hd)]
    · exact isTriangulation_iff_isDissection.2 ⟨isDissection_empty, fun d hd ↦ (h0 d hd).elim⟩
    · obtain ⟨-, hn, -⟩ := mem_sTrees_iff.1 ht
      obtain ⟨u, _ | ⟨s, ts⟩⟩ := t
      · exact (hleaf ∅).trans (leaf_def _)
      · have := s.size_pos
        simp at hn
        omega
  · have h := bijOn_dissectionTree {2} (show 2 ≤ n + 2 by omega) (n + 1)
    rw [show n + 2 + (n + 1) = 2 * (n + 1) + 1 by omega] at h
    have hiff : ∀ T : Finset (Fin (n + 3) × Fin (n + 3)), IsTriangulation (n + 3) T ↔
        IsSDissection {2} (n + 3) T 0 ∧ regionCount T 0 = n + 1 := fun T ↦ by
      rw [← isTriangulation_iff_isSDissection (by omega), regionCount_zero, iff_self_and]
      intro hT
      have := hT.card_add_three (by omega)
      omega
    refine ⟨fun T hT ↦ h.mapsTo (x := (T, 0)) ((hiff T).1 hT), fun T hT T' hT' hTT' ↦ ?_,
      fun t ht ↦ ?_⟩
    · exact congrArg Prod.fst (h.injOn (x₁ := (T, 0)) (x₂ := (T', 0)) ((hiff T).1 hT)
        ((hiff T').1 hT') hTT')
    · obtain ⟨⟨T, μ⟩, hT, rfl⟩ := h.surjOn ht
      obtain rfl : μ = 0 := by
        by_contra hμ
        simpa using hT.1.one_mem hμ
      exact ⟨T, (hiff T).2 hT, rfl⟩

/-- The triangulations of the convex `(n + 2)`-gon correspond to the binary trees with `n` internal
nodes: a triangulation and its binary tree have the same plane tree. -/
noncomputable def triangulationEquivBinaryTree (n : ℕ) :
    {T : Finset (Fin (n + 2) × Fin (n + 2)) // IsTriangulation (n + 2) T} ≃
      {t : BinaryTree Unit // t.numNodes = n} :=
  (bijOn_dissectionTree_isTriangulation n).equiv.trans (BinaryTree.bijOn_toPlaneTree n).equiv.symm

/-- The plane tree of the binary tree of a triangulation is the tree of the triangulation. -/
@[simp]
theorem toPlaneTree_triangulationEquivBinaryTree {n : ℕ}
    (T : {T : Finset (Fin (n + 2) × Fin (n + 2)) // IsTriangulation (n + 2) T}) :
    (triangulationEquivBinaryTree n T).val.toPlaneTree =
      dissectionTree T.val 0 (0, Fin.last (n + 1)) := by
  rw [triangulationEquivBinaryTree, Equiv.trans_apply,
    ← (BinaryTree.bijOn_toPlaneTree n).equiv_apply, Equiv.apply_symm_apply,
    Set.BijOn.equiv_apply]

end Polygon

end TauCeti
