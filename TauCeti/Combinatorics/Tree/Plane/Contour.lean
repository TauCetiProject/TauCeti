/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Address
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.List.Chain

/-!
# The discrete contour of a plane tree or forest

The contour records heights during the complete depth-first traversal, starting and ending at the
root. Each child contributes its own contour raised by one, followed by a return to height zero. A
forest contour concatenates its component contours; it does not add a root. Labels do not affect
the traversal. The root-only tree has contour `[0]`, and a tree with `n` vertices has contour length
`2 * n - 1`.

The main results give the defining equations, the two zero endpoints and unit steps, and identify
the maximum contour height with `PlaneTree.height`. This file contains only the discrete sequence,
not interpolation, address-valued walks, first visits, mirrors or the Dyck bijection.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1, p. 249.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean,
  revision `3fe0ebb65a83f140bcdc288df6a00d659476cba3`, module `BGW.Tree.Contour`: the source
  of the contour recursion and of the endpoint, chain and addition-only length arguments adapted
  here to `TauCeti.PlaneTree` and `List.flatMap`.
-/

public section

namespace TauCeti

variable {α : Type*}

namespace PlaneTree

/-- Heights along the complete depth-first traversal of a labelled plane tree, including both
endpoint visits. Each child contributes its contour raised by one, followed by a return to zero. -/
def contour : PlaneTree α → List ℕ
  | .node _ ts => 0 :: ts.flatMap fun t ↦ t.contour.map Nat.succ ++ [0]

/-- The contour equation at a node, exposing the left-to-right order of child blocks. -/
@[simp] theorem contour_node (a : α) (ts : PlaneForest α) :
    (node a ts).contour = 0 :: ts.flatMap fun t ↦ t.contour.map Nat.succ ++ [0] := by
  simp [contour]

/-- The root-only tree has exactly one contour visit, at height zero. -/
@[simp] theorem contour_leaf (a : α) : (leaf a).contour = [0] := by
  simp [leaf_def]

/-- The contour begins at the root, at height zero. -/
@[simp] theorem head?_contour (t : PlaneTree α) : t.contour.head? = some 0 := by
  cases t
  simp

/-- The contour ends back at the root, at height zero. -/
@[simp] theorem getLast?_contour (t : PlaneTree α) : t.contour.getLast? = some 0 := by
  obtain ⟨a, ts⟩ := t
  rw [contour_node]
  induction ts with
  | nil => simp
  | cons s ts ih =>
    simp only [List.flatMap_cons]
    rw [List.append_assoc, List.singleton_append, ← List.cons_append, List.getLast?_append_cons]
    exact ih

private theorem length_contour_add_one (t : PlaneTree α) :
    t.contour.length + 1 = 2 * t.size := by
  induction t with
  | step a ts ih =>
    have hmap : ts.map (fun t : PlaneTree α ↦ t.contour.length + 1) =
        ts.map (fun t : PlaneTree α ↦ 2 * t.size) := by
      apply List.map_congr_left
      intro s hs
      exact ih s hs
    rw [contour_node, List.length_cons, List.length_flatMap]
    simp only [List.length_append, List.length_map, List.length_singleton]
    rw [hmap, List.sum_map_mul_left (l := ts) (f := size) (r := (2 : ℕ)), size_node]
    omega

/-- A tree with `n` vertices has `2 * n - 1` contour visits. -/
@[simp] theorem length_contour (t : PlaneTree α) :
    t.contour.length = 2 * t.size - 1 := by
  have hlength := length_contour_add_one t
  omega

private theorem isChain_contour_blocks (cs : List (List ℕ))
    (hcs : ∀ c ∈ cs, c.IsChain (fun a b : ℕ ↦ a + 1 = b ∨ b + 1 = a) ∧
      c.head? = some 0 ∧ c.getLast? = some 0) :
    (0 :: cs.flatMap fun c ↦ c.map Nat.succ ++ [0]).IsChain
      (fun a b : ℕ ↦ a + 1 = b ∨ b + 1 = a) := by
  induction cs with
  | nil => exact List.IsChain.singleton 0
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    have htail := ih fun d hd ↦ hcs d (List.mem_cons_of_mem c hd)
    obtain ⟨hchain, hhead, hlast⟩ := hc
    have hup : (c.map Nat.succ).IsChain (fun a b : ℕ ↦ a + 1 = b ∨ b + 1 = a) := by
      apply List.isChain_map_of_isChain Nat.succ ?_ hchain
      intro a b hab
      omega
    have hprefix : (0 :: c.map Nat.succ).IsChain
        (fun a b : ℕ ↦ a + 1 = b ∨ b + 1 = a) := by
      apply hup.cons
      intro y hy
      have hy' : 1 = y := by simpa [hhead] using hy
      subst y
      exact Or.inl rfl
    simp only [List.flatMap_cons]
    rw [List.append_assoc, List.singleton_append, ← List.cons_append]
    apply hprefix.append htail
    intro x hx y hy
    have hx' : 1 = x := by simpa [List.getLast?_cons, hlast] using hx
    have hy' : 0 = y := by simpa using hy
    subst x
    subst y
    exact Or.inr rfl

/-- Every successive pair of contour heights differs by exactly one; a leaf has no step. -/
theorem isChain_contour (t : PlaneTree α) :
    t.contour.IsChain (fun a b : ℕ ↦ a + 1 = b ∨ b + 1 = a) := by
  induction t with
  | step a ts ih =>
    rw [contour_node]
    have hcs : ∀ c ∈ ts.map contour,
        c.IsChain (fun a b : ℕ ↦ a + 1 = b ∨ b + 1 = a) ∧
          c.head? = some 0 ∧ c.getLast? = some 0 := by
      intro c hc
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
      exact ⟨ih s hs, head?_contour s, getLast?_contour s⟩
    simpa only [List.flatMap_map, Function.comp_def] using isChain_contour_blocks _ hcs

private theorem max_child_contour (t : PlaneTree α) :
    (t.contour.map Nat.succ ++ [0]).foldr max 0 = t.contour.foldr max 0 + 1 := by
  obtain ⟨depths, hdepths⟩ := List.head?_eq_some_iff.mp (head?_contour t)
  rw [hdepths]
  simp only [List.map_cons, List.foldr_append, List.foldr_cons, List.foldr_nil,
    Nat.max_self, Nat.zero_max]
  rw [max_comm 1]
  rw [← List.foldr_assoc (op := max) (a₁ := (0 : ℕ)), Nat.zero_max, List.foldr_map]
  exact List.foldr_hom Nat.succ (g₁ := max) (g₂ := fun a b ↦ max a.succ b)
    (l := depths) (init := 0) Nat.succ_max_succ

/-- The largest height reached by the contour is the scalar height of the tree. -/
@[simp] theorem foldr_max_contour (t : PlaneTree α) :
    t.contour.foldr max 0 = t.height := by
  induction t with
  | step a ts ih =>
    rw [contour_node, List.foldr_cons, Nat.zero_max, height_node]
    induction ts with
    | nil => rfl
    | cons s ts hts =>
      have htail := hts (fun t ht ↦ ih t (List.mem_cons_of_mem _ ht))
      simp only [List.flatMap_cons, List.map_cons, List.foldr_cons]
      rw [List.foldr_append]
      let tail := (ts.flatMap (fun t ↦ t.contour.map Nat.succ ++ [0])).foldr max 0
      calc
        (s.contour.map Nat.succ ++ [0]).foldr max tail =
            max ((s.contour.map Nat.succ ++ [0]).foldr max 0) tail := by
          simpa only [Nat.zero_max] using
            (List.foldr_assoc (op := max) (l := s.contour.map Nat.succ ++ [0])
              (a₁ := 0) (a₂ := tail))
        _ = _ := by
          rw [max_child_contour, ih s List.mem_cons_self]
          dsimp [tail]
          rw [htail]

end PlaneTree

namespace PlaneForest

/-- The concatenation of the contours of the trees of a forest, in their given order. This is
not the contour of excursions joined under a new root: adjacent components retain their zero
endpoints. -/
def contour (f : PlaneForest α) : List ℕ := f.flatMap PlaneTree.contour

/-- The forest contour is the flat-mapped concatenation of the tree contours. -/
theorem contour_eq_flatMap (f : PlaneForest α) :
    f.contour = f.flatMap PlaneTree.contour := by
  rw [contour]

/-- The empty forest has empty contour. -/
@[simp] theorem contour_nil : contour ([] : PlaneForest α) = [] := by
  simp [contour]

/-- A forest contour starts with the complete contour of its first tree. -/
@[simp] theorem contour_cons (t : PlaneTree α) (f : PlaneForest α) :
    contour (t :: f) = t.contour ++ contour f := by
  simp [contour]

/-- Appending forests concatenates their contours. -/
@[simp] theorem contour_append (f g : PlaneForest α) :
    contour (f ++ g) = contour f ++ contour g := by
  simp only [contour_eq_flatMap, List.flatMap_append]

end PlaneForest

end TauCeti
