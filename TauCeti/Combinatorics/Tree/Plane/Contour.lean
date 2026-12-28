/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Address
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.List.SplitBy
import TauCeti.Data.List.AppendCons
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.GetD

/-!
# The discrete contour of a plane tree or forest

The contour records heights during the complete depth-first traversal, starting and ending at the
root. Each child contributes its own contour raised by one, followed by a return to height zero. A
forest contour concatenates its component contours; it does not add a root. Labels do not affect
the traversal. The root-only tree has contour `[0]`, and a tree with `n` vertices has contour length
`2 * n - 1`. The padded traversal `paddedForestContour` adds one zero after each tree,
so each vertex accounts for two ticks.

The main results give the defining equations, the two zero endpoints and unit steps, and identify
the maximum contour height with `PlaneTree.height`. Read with `List.getD` and the default `0`, two
successive heights differ by at most one, also past the end
(`PlaneTree.abs_contour_getD_succ_sub_le_one`), and the height at a time `i ≤ 2 * (n - 1)` has the
parity of `i` (`PlaneTree.contour_getD_mod_two`). The contour determines an unlabelled plane tree
(`PlaneTree.contour_injective`), and so do its heights at the times `0, …, 2 * (n - 1)` when the
size `n` is known (`PlaneTree.eq_of_contour_getD_eq`). A forest contour splits into the contours of
its trees at the steps from `0` to `0` (`PlaneForest.splitBy_contour`), so it determines an
unlabelled plane forest (`PlaneForest.contour_injective`). This file contains only the discrete
sequence, not interpolation, address-valued walks, first visits, mirrors or the Dyck bijection.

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

/-- The contour has at least the visit of the root. -/
@[simp] theorem contour_ne_nil (t : PlaneTree α) : t.contour ≠ [] := fun h ↦ by
  simpa [h] using t.head?_contour

private theorem zero_cons_contour_block (depths rest : List ℕ) :
    0 :: ((depths.map Nat.succ ++ [0]) ++ rest) = (0 :: depths.map Nat.succ) ++ 0 :: rest := by
  rw [List.append_assoc, List.singleton_append, List.cons_append]

/-- The contour ends back at the root, at height zero. -/
@[simp] theorem getLast?_contour (t : PlaneTree α) : t.contour.getLast? = some 0 := by
  obtain ⟨a, ts⟩ := t
  rw [contour_node]
  induction ts with
  | nil => simp
  | cons s ts ih =>
    simp only [List.flatMap_cons]
    rw [zero_cons_contour_block, List.getLast?_append_cons]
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
    rw [zero_cons_contour_block]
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

/-- From its last step `2 * (n - 1)` on, the contour of a tree with `n` vertices is at height zero;
past the end the heights are read as zero. -/
theorem contour_getD_of_le {t : PlaneTree α} {k : ℕ} (hk : 2 * (t.size - 1) ≤ k) :
    t.contour.getD k 0 = 0 := by
  have ht := t.size_pos
  rcases hk.eq_or_lt with rfl | hk
  · have h := t.getLast?_contour
    rw [List.getLast?_eq_getElem?, length_contour,
      show 2 * t.size - 1 - 1 = 2 * (t.size - 1) by omega] at h
    simp [List.getD_eq_getElem?_getD, h]
  · exact List.getD_eq_default _ _ (by rw [length_contour]; omega)

/-- Two successive contour heights differ by at most one. Past the end of the contour, which is at
height zero, the heights are read as zero. -/
theorem abs_contour_getD_succ_sub_le_one (t : PlaneTree α) (k : ℕ) :
    |(t.contour.getD (k + 1) 0 : ℤ) - t.contour.getD k 0| ≤ 1 := by
  rcases lt_or_ge (k + 1) t.contour.length with hk | hk
  · have := List.isChain_iff_getElem.1 t.isChain_contour k hk
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk), abs_le]
    omega
  · rw [length_contour] at hk
    rw [contour_getD_of_le (by omega), contour_getD_of_le (by omega)]
    simp

/-- After `i` steps, the contour of a plane tree is at a height of the same parity as `i`, for each
of the times `i ≤ 2 * (t.size - 1)` of the walk. -/
theorem contour_getD_mod_two (t : PlaneTree α) {i : ℕ} (hi : i ≤ 2 * (t.size - 1)) :
    t.contour.getD i 0 % 2 = i % 2 := by
  have hsize := t.size_pos
  induction i with
  | zero => simp [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?]
  | succ i ih =>
    have hlen : i + 1 < t.contour.length := by
      rw [length_contour]
      omega
    have hstep := List.isChain_iff_getElem.1 t.isChain_contour i hlen
    have := ih (by omega)
    rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hlen)] at this
    rw [List.getD_eq_getElem _ _ hlen]
    omega

/-- The simp normal form of `PlaneTree.contour_getD_mod_two`: `simp` rewrites `l.getD i 0` as
`l[i]?.getD 0`. -/
@[simp]
theorem contour_getElem?_getD_mod_two (t : PlaneTree α) {i : ℕ} (hi : i ≤ 2 * (t.size - 1)) :
    t.contour[i]?.getD 0 % 2 = i % 2 := by
  rw [← List.getD_eq_getElem?_getD, contour_getD_mod_two t hi]

private theorem le_height_of_contour_mem (t : PlaneTree α) {n : ℕ}
    (hn : n ∈ t.contour) : n ≤ t.height := by
  induction t generalizing n with
  | step a ts ih =>
    rw [contour_node] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact Nat.zero_le _
    · obtain ⟨s, hs, hn⟩ := List.mem_flatMap.mp hn
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
        rw [height_node]
        exact List.le_max_of_le' 0 (List.mem_map_of_mem (f := fun t ↦ t.height + 1) hs)
          (Nat.succ_le_succ (ih s hs hd))
      · obtain rfl : n = 0 := by simpa using hn
        exact Nat.zero_le _

private theorem vertex_depth_mem_contour (t : PlaneTree α) {u : List ℕ}
    (hu : u ∈ t.vertices) : u.length ∈ t.contour := by
  induction t generalizing u with
  | step a ts ih =>
    rcases u with _ | ⟨_ | j, u⟩
    · simp
    · exact absurd hu (zero_cons_notMem_vertices _ _)
    · obtain ⟨s, hs, hu⟩ := (succ_cons_mem_vertices_node).1 hu
      have hsm := List.mem_of_getElem? hs
      rw [contour_node, List.length_cons]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s, hsm, List.mem_append_left _
        (List.mem_map_of_mem (f := Nat.succ) (ih s hsm hu))⟩)

/-- The largest height reached by the contour is the scalar height of the tree. -/
@[simp] theorem foldr_max_contour (t : PlaneTree α) :
    t.contour.foldr max 0 = t.height := by
  rw [← Nat.bot_eq_zero]
  obtain ⟨u, hu, hlen⟩ := exists_mem_vertices_length_eq_height t
  exact le_antisymm
    (List.max_le_of_forall_le t.contour t.height fun _ hn ↦ le_height_of_contour_mem t hn)
    (List.le_max_of_le (vertex_depth_mem_contour t hu) hlen.ge)

/-- **The contour determines an unlabelled plane tree**, that is, a plane tree whose labels are in a
type with at most one element. -/
theorem contour_injective [Subsingleton α] :
    Function.Injective (contour : PlaneTree α → List ℕ) := by
  intro t
  induction t with
  | step a ts ih =>
    rintro ⟨b, ts'⟩ h
    rw [contour_node, contour_node, List.cons_inj_right] at h
    have hts : ts = ts' := List.eq_of_flatMap_append_singleton_eq (by simp)
      (fun t ht t' _ h' ↦ ih t ht (List.map_injective_iff.2 Nat.succ_injective h')) h
    rw [hts, Subsingleton.elim a b]

/-- Two unlabelled plane trees with `n` vertices whose contours agree at the times
`0, …, 2 * (n - 1)` are equal. -/
theorem eq_of_contour_getD_eq [Subsingleton α] {t u : PlaneTree α} (hsize : t.size = u.size)
    (h : ∀ k ≤ 2 * (t.size - 1), t.contour.getD k 0 = u.contour.getD k 0) : t = u := by
  have hlen : t.contour.length = u.contour.length := by
    rw [length_contour, length_contour, hsize]
  refine contour_injective (List.ext_getElem hlen fun k hk hk' ↦ ?_)
  have hle : k ≤ 2 * (t.size - 1) := by
    rw [length_contour] at hk
    omega
  simpa only [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] using h k hle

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

/-- **A forest contour splits into the contours of its trees at the steps from `0` to `0`**: these
are its only steps between equal heights, since the contour of a tree moves by one at each step. -/
theorem splitBy_contour (f : PlaneForest α) :
    f.contour.splitBy (· != ·) = f.map PlaneTree.contour := by
  rw [contour_eq_flatMap, List.flatMap_def]
  refine List.splitBy_flatten ?_ ?_ ?_
  · simp
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun t _ ↦ t.isChain_contour.imp fun a b hab ↦ by simp only [bne_iff_ne]; omega
  · have hhead (t : PlaneTree α) : t.contour.head t.contour_ne_nil = 0 :=
      List.head_of_mem_head? t.head?_contour
    have hlast (t : PlaneTree α) : t.contour.getLast t.contour_ne_nil = 0 :=
      List.getLast_of_mem_getLast? t.getLast?_contour
    exact (List.isChain_map _).2 <| List.Pairwise.isChain <| List.pairwise_of_forall fun s t ↦
      ⟨s.contour_ne_nil, t.contour_ne_nil, by rw [hlast, hhead, bne_self_eq_false]⟩

/-- **The forest contour determines an unlabelled plane forest**, that is, a plane forest whose
labels are in a type with at most one element. -/
theorem contour_injective [Subsingleton α] :
    Function.Injective (contour : PlaneForest α → List ℕ) := fun f g h ↦
  List.map_injective_iff.2 PlaneTree.contour_injective <| by
    rw [← splitBy_contour, ← splitBy_contour, h]

end PlaneForest

/-! ## The padded forest contour -/

/-- Concatenate the contours of the trees, inserting one extra zero after each tree.
A tree of size `n` occupies `2 * n` ticks, including the return and the extra zero. -/
def paddedForestContour (f : PlaneForest α) : List ℕ :=
  f.flatMap fun t ↦ t.contour ++ [0]

theorem paddedForestContour_def (f : PlaneForest α) :
    paddedForestContour f = f.flatMap fun t ↦ t.contour ++ [0] := (rfl)

@[simp] theorem paddedForestContour_nil :
    paddedForestContour ([] : PlaneForest α) = [] := by
  simp [paddedForestContour_def]

@[simp] theorem paddedForestContour_cons (t : PlaneTree α) (f : PlaneForest α) :
    paddedForestContour (t :: f) = t.contour ++ 0 :: paddedForestContour f := by
  simp [paddedForestContour_def]

@[simp] theorem paddedForestContour_append (f g : PlaneForest α) :
    paddedForestContour (f ++ g) = paddedForestContour f ++ paddedForestContour g := by
  simp only [paddedForestContour_def, List.flatMap_append]

@[simp] theorem length_paddedForestContour (f : PlaneForest α) :
    (paddedForestContour f).length = 2 * f.size := by
  induction f with
  | nil => simp
  | cons t f ih =>
    simp only [paddedForestContour_cons, List.length_append, PlaneTree.length_contour,
      List.length_cons, ih, PlaneForest.size_cons]
    have := t.size_pos
    omega

-- The extra zero moves the first visit of the second root from tick three to tick four.
example : paddedForestContour [.node () [.leaf ()], .leaf ()] = [0, 1, 0, 0, 0, 0] := by
  simp

example : PlaneForest.contour [.node () [.leaf ()], .leaf ()] = [0, 1, 0, 0] := by
  simp

end TauCeti
