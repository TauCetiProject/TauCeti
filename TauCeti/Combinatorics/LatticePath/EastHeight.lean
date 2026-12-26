/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.LatticePath.Quiver
import Mathlib.Data.Set.Monotone
import TauCeti.Combinatorics.Quiver.Vertices

/-!
# The heights of the east steps of a lattice path

A north-east lattice path from `u` to `v` takes exactly one east step out of each column `x` with
`u.x ≤ x < v.x`; `Quiver.Path.eastHeight p x` is the height of that step, the common
`y`-coordinate of its two endpoints `(x, p.eastHeight x)` and `(x + 1, p.eastHeight x)`
(`Quiver.Path.mem_vertices_eastHeight`, `Quiver.Path.mem_vertices_eastHeight_add_one`).
The heights of a composite `p.comp q` are those of `q` in the columns of `q` and those of `p`
elsewhere (`Quiver.Path.eastHeight_comp`).

Along the path the heights increase weakly and stay between `u.y` and `v.y`
(`Quiver.Path.eastHeight_mono`, `Quiver.Path.eastHeight_mem_Icc`). A vertex of the path in the
column `x` lies weakly above the east step entering the column and weakly below the east step
leaving it (`Quiver.Path.eastHeight_le_of_mem_vertices`,
`Quiver.Path.le_eastHeight_of_mem_vertices`). The last arrow of a path can be read off its
heights: after an east step into `v` the height out of the column `v.x - 1` is `v.y`, and after a
north step into `v` every height is below `v.y` (`Quiver.Path.eastHeight_cons_sub_one_of_east`,
`Quiver.Path.eastHeight_cons_lt_of_north`). So the heights describe the path completely: two paths
with the same heights are equal (`Quiver.Path.eq_of_eastHeight_eq`), and every weakly increasing
choice of heights between `u.y` and `v.y` is the height function of a path
(`Quiver.Path.exists_eastHeight_eq`).

This is the dictionary between lattice paths and rows of tableaux: a weakly increasing row of a
semistandard tableau, read as the heights of the east steps, is a lattice path. Under it,
strictness of the columns of a tableau becomes vertex-disjointness of the paths of its rows: a path
`q` starting weakly west and weakly north of `p` and ending strictly west of it avoids `p`
exactly when, column by column, the east steps of `p` lie strictly below those of `q` one column
to the west (`Quiver.Path.disjoint_vertices_iff_eastHeight_lt`). The proof of one direction is
the crossing lemma `TauCeti.LatticeQuiver.exists_mem_vertices_of_crossing`.
-/

public section

namespace Quiver.Path

open TauCeti TauCeti.LatticeQuiver

variable {u v : LatticeQuiver}

/-- The height of the east step of the lattice path `p` leaving the column `x`, for
`u.x ≤ x < v.x`: the common `y`-coordinate of the vertices `(x, p.eastHeight x)` and
`(x + 1, p.eastHeight x)` of `p`. Outside these columns it is the junk value `u.y`. -/
def eastHeight : ∀ {v : LatticeQuiver}, Path u v → ℤ → ℤ
  | _, .nil, _ => u.y
  | v, @Path.cons _ _ _ w _ p _, x => if x = w.x ∧ w.x < v.x then w.y else p.eastHeight x

/-- The trivial path has no east steps; its height function is the junk value `u.y`. -/
@[simp]
theorem eastHeight_nil (x : ℤ) : (Path.nil : Path u u).eastHeight x = u.y :=
  (rfl)

/-- Appending an arrow `e : w ⟶ v` to a path adds the east step out of the column `w.x` when `e`
is an east step, at the height `w.y`, and changes no other height. -/
@[simp]
theorem eastHeight_cons {w : LatticeQuiver} (p : Path u w) (e : w ⟶ v) (x : ℤ) :
    (p.cons e).eastHeight x = if x = w.x ∧ w.x < v.x then w.y else p.eastHeight x :=
  (rfl)

/-- The east steps of the composite of `p : Path u w` and `q : Path w v` are those of `q` in the
columns `w.x ≤ x < v.x` and those of `p` elsewhere; outside the columns `u.x ≤ x < v.x` both sides
are the junk value `u.y`. -/
@[simp]
theorem eastHeight_comp {w : LatticeQuiver} (p : Path u w) (q : Path w v) (x : ℤ) :
    (p.comp q).eastHeight x = if w.x ≤ x ∧ x < v.x then q.eastHeight x else p.eastHeight x := by
  induction q with
  | nil => rw [comp_nil, ite_eq_right (by omega)]
  | @cons v' v q e ih =>
    have := e.down
    have := le_of_path q
    rw [comp_cons, eastHeight_cons, eastHeight_cons, ih]
    split_ifs <;> first | rfl | omega

/-- Outside the columns `u.x ≤ x < v.x` of its east steps, the height function of a path takes
the junk value `u.y`. -/
theorem eastHeight_of_notMem_Ico (p : Path u v) {x : ℤ} (hx : x ∉ Set.Ico u.x v.x) :
    p.eastHeight x = u.y := by
  induction p with
  | nil => rfl
  | @cons w v p e ih =>
    have := e.down
    have := le_of_path p
    rw [Set.mem_Ico] at hx ih
    rw [eastHeight_cons, ite_eq_right (by omega), ih (by omega)]


/-- The east step out of a column `x` with `u.x ≤ x < v.x` leaves from the vertex
`(x, p.eastHeight x)` of `p`. -/
theorem mem_vertices_eastHeight (p : Path u v) {x : ℤ} (hux : u.x ≤ x) (hxv : x < v.x) :
    (⟨x, p.eastHeight x⟩ : LatticeQuiver) ∈ p.vertices := by
  induction p with
  | nil => omega
  | @cons w v p e ih =>
    have := e.down
    rw [vertices_cons, List.concat_eq_append, List.mem_append, eastHeight_cons]
    split_ifs with h
    · exact .inl (h.1 ▸ p.end_mem_vertices)
    · exact .inl (ih (by omega))

/-- The east step out of a column `x` with `u.x ≤ x < v.x` arrives at the vertex
`(x + 1, p.eastHeight x)` of `p`. -/
theorem mem_vertices_eastHeight_add_one (p : Path u v) {x : ℤ} (hux : u.x ≤ x) (hxv : x < v.x) :
    (⟨x + 1, p.eastHeight x⟩ : LatticeQuiver) ∈ p.vertices := by
  induction p with
  | nil => omega
  | @cons w v p e ih =>
    have := e.down
    rw [vertices_cons, List.concat_eq_append, List.mem_append, eastHeight_cons]
    split_ifs with h
    · exact .inr (List.mem_singleton.2
        (LatticeQuiver.ext (by dsimp only; omega) (by dsimp only; omega)))
    · exact .inl (ih (by omega))

/-- A vertex `w` of a path lies weakly below the east steps out of the columns `x` with
`w.x ≤ x < v.x`. -/
theorem le_eastHeight_of_mem_vertices (p : Path u v) {w : LatticeQuiver} (hw : w ∈ p.vertices)
    {x : ℤ} (hwx : w.x ≤ x) (hxv : x < v.x) : w.y ≤ p.eastHeight x := by
  induction p with
  | nil =>
    rw [vertices_nil, List.mem_singleton] at hw
    subst hw
    omega
  | @cons w' v p e ih =>
    have := e.down
    rw [vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · have := le_of_mem_vertices p hw
      rw [eastHeight_cons]
      split_ifs with h
      · omega
      · exact ih hw (by omega)
    · omega

/-- A vertex `w` of a path lies weakly above the east steps out of the columns `x < w.x`. -/
theorem eastHeight_le_of_mem_vertices (p : Path u v) {w : LatticeQuiver} (hw : w ∈ p.vertices)
    {x : ℤ} (hxw : x < w.x) : p.eastHeight x ≤ w.y := by
  induction p generalizing w with
  | nil =>
    rw [vertices_nil, List.mem_singleton] at hw
    rw [hw, eastHeight_nil]
  | @cons w' v p e ih =>
    have := e.down
    rw [vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hw
    rw [eastHeight_cons]
    rcases hw with hw | rfl
    · have := le_of_mem_vertices p hw
      rw [ite_eq_right (by omega)]
      exact ih hw hxw
    · split_ifs with h
      · omega
      · have := ih p.end_mem_vertices (by omega)
        omega

/-- The heights of the east steps of a path lie between the heights of its endpoints. -/
theorem eastHeight_mem_Icc (p : Path u v) (x : ℤ) : p.eastHeight x ∈ Set.Icc u.y v.y := by
  by_cases hx : x ∈ Set.Ico u.x v.x
  · have := le_of_mem_vertices p (p.mem_vertices_eastHeight hx.1 hx.2)
    exact ⟨this.2.1, this.2.2.2⟩
  · rw [p.eastHeight_of_notMem_Ico hx]
    exact ⟨le_rfl, (le_of_path p).2⟩

/-- The heights of the east steps of a path increase weakly from west to east. -/
theorem eastHeight_mono (p : Path u v) {x x' : ℤ} (hxx' : x ≤ x') (hx'v : x' < v.x) :
    p.eastHeight x ≤ p.eastHeight x' := by
  by_cases hux : u.x ≤ x
  · exact p.le_eastHeight_of_mem_vertices (p.mem_vertices_eastHeight hux (by omega)) hxx' hx'v
  · rw [p.eastHeight_of_notMem_Ico fun hx ↦ hux hx.1]
    exact (p.eastHeight_mem_Icc x').1

/-- A path whose last step is the east step into `v` takes this step out of the column `v.x - 1`,
at the height `v.y`. -/
theorem eastHeight_cons_sub_one_of_east (p : Path u ⟨v.x - 1, v.y⟩) (e : ⟨v.x - 1, v.y⟩ ⟶ v) :
    (p.cons e).eastHeight (v.x - 1) = v.y := by
  rw [eastHeight_cons, ite_eq_left ⟨rfl, by dsimp only; omega⟩]

/-- After a last north step into `v`, every east step of a path lies strictly below `v`. -/
theorem eastHeight_cons_lt_of_north (p : Path u ⟨v.x, v.y - 1⟩) (e : ⟨v.x, v.y - 1⟩ ⟶ v)
    (x : ℤ) : (p.cons e).eastHeight x < v.y := by
  have := (p.eastHeight_mem_Icc x).2
  rw [eastHeight_cons, ite_eq_right (by dsimp only; omega)]
  dsimp only at this
  omega

/-- **A lattice path is determined by the heights of its east steps.** -/
theorem eq_of_eastHeight_eq {p q : Path u v}
    (h : ∀ x, u.x ≤ x → x < v.x → p.eastHeight x = q.eastHeight x) : p = q := by
  induction p with
  | nil => exact Subsingleton.elim _ _
  | @cons w v p e ih =>
    cases q with
    | nil => exact Subsingleton.elim _ _
    | @cons w' _ q e' =>
      -- The last arrows enter `v` from the same vertex: an east step into `v` has height `v.y`,
      -- while after a north step into `v` every height is below `v.y`.
      have hp := le_of_path p
      have hq := le_of_path q
      have hw : w' = w := by
        rcases eq_or_eq_of_hom e with rfl | rfl <;> rcases eq_or_eq_of_hom e' with rfl | rfl
        · rfl
        · have h₁ := h (v.x - 1) (by dsimp only at hp; omega) (by omega)
          rw [eastHeight_cons_sub_one_of_east] at h₁
          exact absurd h₁ (q.eastHeight_cons_lt_of_north e' _).ne'
        · have h₁ := h (v.x - 1) (by dsimp only at hq; omega) (by omega)
          rw [eastHeight_cons_sub_one_of_east] at h₁
          exact absurd h₁ (p.eastHeight_cons_lt_of_north e _).ne
        · rfl
      subst hw
      rw [Subsingleton.elim e' e, ih fun x hux hxw ↦ ?_]
      have := h x hux (by have := e.down; omega)
      rwa [eastHeight_cons, eastHeight_cons, ite_eq_right (by omega),
        ite_eq_right (by omega)] at this

/-- **Lattice paths from heights of east steps.** Every weakly increasing choice of heights
between `u.y` and `v.y` for the columns `x` with `u.x ≤ x < v.x` is the height function of a path
from `u` to `v`, provided `v` is weakly north-east of `u`. -/
theorem exists_eastHeight_eq (hx : u.x ≤ v.x) (hy : u.y ≤ v.y) {f : ℤ → ℤ}
    (hf : MonotoneOn f (Set.Ico u.x v.x)) (hfu : ∀ x ∈ Set.Ico u.x v.x, u.y ≤ f x)
    (hfv : ∀ x ∈ Set.Ico u.x v.x, f x ≤ v.y) :
    ∃ p : Path u v, ∀ x ∈ Set.Ico u.x v.x, p.eastHeight x = f x := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = v.x - u.x + (v.y - u.y) := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  induction n generalizing v with
  | zero =>
    obtain rfl : v = u := LatticeQuiver.ext (by omega) (by omega)
    exact ⟨.nil, fun x hx ↦ by have := hx.2; have := hx.1; omega⟩
  | succ n ih =>
    by_cases hxv : v.x = u.x
    · -- No east step remains: end with a north step.
      obtain ⟨p, -⟩ := ih (v := ⟨v.x, v.y - 1⟩) (by omega) (by dsimp only; omega)
        (hf.mono (by simp [hxv])) (by simp [hxv]) (by simp [hxv]) (by dsimp only; omega)
      exact ⟨p.cons ⟨by dsimp only; omega⟩, fun x hx ↦ by have := hx.2; have := hx.1; omega⟩
    have hlast : v.x - 1 ∈ Set.Ico u.x v.x := ⟨by omega, by omega⟩
    have hsub : Set.Ico u.x (v.x - 1) ⊆ Set.Ico u.x v.x := Set.Ico_subset_Ico_right (by omega)
    rcases (hfv _ hlast).eq_or_lt with hfl | hfl
    · -- The last east step is at height `v.y`: end with it.
      obtain ⟨p, hp⟩ := ih (v := ⟨v.x - 1, v.y⟩) (by dsimp only; omega) hy (hf.mono hsub)
        (fun x hx ↦ hfu x (hsub hx)) (fun x hx ↦ hfv x (hsub hx)) (by dsimp only; omega)
      refine ⟨p.cons ⟨by dsimp only; omega⟩, fun x hx ↦ ?_⟩
      rw [eastHeight_cons]
      split_ifs with h
      · rw [← hfl, h.1]
      · exact hp x ⟨hx.1, by dsimp only at h ⊢; have := hx.2; omega⟩
    · -- The last east step is below `v.y`: end with a north step.
      have hle : ∀ x ∈ Set.Ico u.x v.x, f x ≤ v.y - 1 := fun x hx ↦
        (hf hx hlast (by have := hx.2; omega)).trans (by omega)
      obtain ⟨p, hp⟩ := ih (v := ⟨v.x, v.y - 1⟩) (by omega)
        ((hfu _ hlast).trans (hle _ hlast)) hf hfu hle (by dsimp only; omega)
      refine ⟨p.cons ⟨by dsimp only; omega⟩, fun x hx ↦ ?_⟩
      rw [eastHeight_cons, ite_eq_right (by dsimp only; omega)]
      exact hp x hx

variable {u' v' : LatticeQuiver}

/-- **Disjoint lattice paths, column by column.** Let `q` start weakly west and weakly north of
the start of `p`, and end strictly west of the end of `p`. Then `p` and `q` share no vertex exactly
when, in every column `x` that `p` starts in or after and `q` ends in or before, the east step of
`p` out of `x` lies strictly below the east step of `q` into `x`. In the column where `q` starts,
the east step into it is read as the junk height `u'.y` of `q`, the height of its start. -/
theorem disjoint_vertices_iff_eastHeight_lt (p : Path u v) (q : Path u' v') (hx : u'.x ≤ u.x)
    (hy : u.y ≤ u'.y) (hv : v'.x < v.x) :
    p.vertices.Disjoint q.vertices ↔
      ∀ x, u.x ≤ x → x ≤ v'.x → p.eastHeight x < q.eastHeight (x - 1) := by
  constructor
  · -- If the east step of `q` into `x` (or the start of `q`) is not above the east step of `p` out
    -- of `x`, the initial parts of `p` and `q` up to these points cross, so they share a vertex.
    intro hd x hux hxv
    by_contra! hge
    obtain ⟨p₁, p₂, hp⟩ := p.exists_eq_comp_of_mem_vertices
      (p.mem_vertices_eastHeight hux (by omega))
    have hwp (w : LatticeQuiver) (hw : w ∈ p₁.vertices) : w ∈ p.vertices :=
      hp ▸ (mem_vertices_comp _ _).2 (.inl hw)
    by_cases hqx : u'.x ≤ x - 1
    · obtain ⟨q₁, q₂, hq⟩ := q.exists_eq_comp_of_mem_vertices
        (q.mem_vertices_eastHeight_add_one hqx (by omega))
      obtain ⟨w, hw₁, hw₂⟩ := exists_mem_vertices_of_crossing p₁ q₁ hx hy
        (by dsimp only; omega) hge
      exact hd (hwp w hw₁) (hq ▸ (mem_vertices_comp _ _).2 (.inl hw₂))
    · -- Here `x = u'.x`, and `p` passes through the start of `q`.
      rw [q.eastHeight_of_notMem_Ico fun h ↦ hqx h.1] at hge
      obtain ⟨w, hw₁, hw₂⟩ := exists_mem_vertices_of_crossing p₁ (Path.nil : Path u' u') hx hy
        (by dsimp only; omega) hge
      rw [vertices_nil, List.mem_singleton] at hw₂
      exact hd (hwp w hw₁) (hw₂ ▸ q.start_mem_vertices)
  · -- A common vertex `w` lies weakly below the east step of `p` out of its column and weakly
    -- above the east step of `q` into it.
    intro h w hwp hwq
    have := le_of_mem_vertices p hwp
    have := le_of_mem_vertices q hwq
    have h₁ := p.le_eastHeight_of_mem_vertices hwp le_rfl (by omega)
    have h₂ := q.eastHeight_le_of_mem_vertices hwq (x := w.x - 1) (by omega)
    have := h w.x (by omega) (by omega)
    omega

end Quiver.Path
