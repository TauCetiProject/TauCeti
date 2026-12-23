/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.LatticePath.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.ChainOfFn
import TauCeti.Combinatorics.LatticePath.Crossing
import TauCeti.Combinatorics.Network.Walk
import TauCeti.Combinatorics.Quiver.BoundedPaths
import TauCeti.Combinatorics.Quiver.CyclicLabeling
import TauCeti.Combinatorics.Quiver.Vertices

/-!
# The north-east lattice quiver

`TauCeti.LatticeQuiver` is the quiver on the points of `ℤ × ℤ` with an arrow from each point to its
east neighbour `(x + 1, y)` and to its north neighbour `(x, y + 1)`; its paths are the north-east
lattice paths of enumerative combinatorics. The arrows are `TauCeti.LatticeQuiver.east` and
`TauCeti.LatticeQuiver.north`; there is at most one arrow between two points, and
`TauCeti.LatticeQuiver.equivProd` identifies the points of the quiver with those of `ℤ × ℤ`.

Each arrow raises the level `x + y` of a point by one, so a path from `u` to `v` has length equal
to the difference of their levels (`TauCeti.LatticeQuiver.level_eq_add_length`), and both
coordinates increase weakly along it, so every vertex of the path lies between its endpoints
(`TauCeti.LatticeQuiver.le_of_mem_vertices`). Hence there are only finitely many paths between two
points, and the number of paths with `h` east and `k` north steps is the binomial coefficient
`(h + k).choose h` (`TauCeti.LatticeQuiver.card_path`). For arbitrary endpoints the count is
`TauCeti.latticePathCount` of the two coordinate differences, which is `0` when either is negative
(`TauCeti.LatticeQuiver.card_path_eq_latticePathCount`). Pascal's recursion, which sorts the paths
by their last step, holds for the total weight of the paths under any arrow weights
(`TauCeti.LatticeQuiver.finsum_weight_eq_add`).
A path from `u` to `v` exists exactly when `v` is weakly north-east of `u`
(`TauCeti.LatticeQuiver.nonempty_path_iff`), and one of them is the hook running east along the row
of `u` and then north along the column of `v` (`TauCeti.LatticeQuiver.exists_path_hook`).

`Quiver.Path.toLatticePath` reads a path of the quiver as a `TauCeti.LatticePath`, a vertex on each
level. This is a bijection from the paths between two points to the lattice paths between them, and
it preserves the vertices (`TauCeti.LatticeQuiver.latticePathEquiv`,
`TauCeti.LatticeQuiver.mem_vertices_iff_exists_latticePathEquiv_vertex`). Through it the crossing
lemma `TauCeti.LatticePath.exists_common_vertex_of_crossing` applies
to quiver paths: a path that starts weakly south-east of another and finishes weakly north-west of
it shares a vertex with it (`TauCeti.LatticeQuiver.exists_mem_vertices_of_crossing`). This is the
form in which families of lattice paths enter the Lindström–Gessel–Viennot lemma.
-/

public section

namespace TauCeti

open _root_.Quiver

/-- The number of north-east lattice paths with `h` east and `v` north unit steps: the binomial
coefficient `(h + v).choose h` when `h` and `v` are nonnegative, and `0` otherwise. It counts the
paths between two points of the lattice quiver
(`TauCeti.LatticeQuiver.card_path_eq_latticePathCount`), for coordinate differences of either
sign. -/
def latticePathCount (h v : ℤ) : ℕ :=
  if 0 ≤ h ∧ 0 ≤ v then (h + v).toNat.choose h.toNat else 0

/-- For nonnegative step counts, `latticePathCount` is a binomial coefficient. -/
theorem latticePathCount_of_nonneg {h v : ℤ} (hh : 0 ≤ h) (hv : 0 ≤ v) :
    latticePathCount h v = (h + v).toNat.choose h.toNat := by
  simp [latticePathCount, hh, hv]

/-- For natural step counts `h` and `v`, `latticePathCount` is `(h + v).choose h`. -/
@[simp]
theorem latticePathCount_natCast (h v : ℕ) : latticePathCount h v = (h + v).choose h := by
  rw [latticePathCount_of_nonneg (Int.natCast_nonneg h) (Int.natCast_nonneg v)]
  simp only [← Int.natCast_add, Int.toNat_natCast]

/-- There are no lattice paths with a negative number of east steps. -/
theorem latticePathCount_of_neg_left {h : ℤ} (hh : h < 0) (v : ℤ) : latticePathCount h v = 0 := by
  simp [latticePathCount, hh.not_ge]

/-- There are no lattice paths with a negative number of north steps. -/
theorem latticePathCount_of_neg_right (h : ℤ) {v : ℤ} (hv : v < 0) : latticePathCount h v = 0 := by
  simp [latticePathCount, hv.not_ge]

/-- A vertex of the north-east lattice quiver: a point `(x, y)` of the integer plane. The arrows
of the quiver are the unit east steps `(x, y) ⟶ (x + 1, y)` and the unit north steps
`(x, y) ⟶ (x, y + 1)`. -/
@[ext] structure LatticeQuiver where
  /-- The horizontal coordinate. -/
  x : ℤ
  /-- The vertical coordinate. -/
  y : ℤ

namespace LatticeQuiver

/-- The points of the lattice quiver are the points of `ℤ × ℤ`. -/
def equivProd : LatticeQuiver ≃ ℤ × ℤ where
  toFun w := (w.x, w.y)
  invFun w := ⟨w.1, w.2⟩

/-- A point of the lattice quiver corresponds to the pair of its coordinates. -/
@[simp]
theorem equivProd_apply (w : LatticeQuiver) : equivProd w = (w.x, w.y) :=
  (rfl)

/-- A pair of integers corresponds to the point with those coordinates. -/
@[simp]
theorem equivProd_symm_apply (w : ℤ × ℤ) : equivProd.symm w = ⟨w.1, w.2⟩ :=
  (rfl)

/-- An arrow `u ⟶ v` is a unit east or north step: `v` is weakly north-east of `u` and its level
`v.x + v.y` is one more than that of `u`. -/
instance : Quiver LatticeQuiver where
  Hom u v := PLift (u.x ≤ v.x ∧ u.y ≤ v.y ∧ v.x + v.y = u.x + u.y + 1)

instance (u v : LatticeQuiver) : Subsingleton (u ⟶ v) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- There is an arrow `u ⟶ v` exactly when `v` is the east or the north neighbour of `u`. -/
@[simp]
theorem nonempty_hom_iff (u v : LatticeQuiver) :
    Nonempty (u ⟶ v) ↔ v.x = u.x + 1 ∧ v.y = u.y ∨ v.x = u.x ∧ v.y = u.y + 1 :=
  ⟨fun ⟨⟨h⟩⟩ ↦ by omega, fun h ↦ ⟨⟨by omega⟩⟩⟩

/-- The unit east step from `u` to `⟨u.x + 1, u.y⟩`. -/
def east (u : LatticeQuiver) : u ⟶ ⟨u.x + 1, u.y⟩ :=
  ⟨by dsimp only; omega⟩

/-- The unit north step from `u` to `⟨u.x, u.y + 1⟩`. -/
def north (u : LatticeQuiver) : u ⟶ ⟨u.x, u.y + 1⟩ :=
  ⟨by dsimp only; omega⟩

variable {u v : LatticeQuiver}

/-- An arrow into `v` is an east step from `⟨v.x - 1, v.y⟩` or a north step from
`⟨v.x, v.y - 1⟩`. -/
theorem eq_or_eq_of_hom (e : u ⟶ v) : u = ⟨v.x - 1, v.y⟩ ∨ u = ⟨v.x, v.y - 1⟩ := by
  have := e.down
  rcases (by omega : u.x = v.x - 1 ∧ u.y = v.y ∨ u.x = v.x ∧ u.y = v.y - 1) with h | h
  · exact .inl (LatticeQuiver.ext h.1 h.2)
  · exact .inr (LatticeQuiver.ext h.1 h.2)

/-- The length of a path is the difference of the levels of its endpoints. -/
theorem level_eq_add_length (p : Path u v) : v.x + v.y = u.x + u.y + p.length :=
  p.eq_add_length_of_forall_arrow (c := fun w ↦ w.x + w.y) fun _ _ e ↦ e.down.2.2

/-- Both coordinates increase weakly along a path. -/
theorem le_of_path (p : Path u v) : u.x ≤ v.x ∧ u.y ≤ v.y := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons _ e ih =>
    have := e.down
    omega

/-- Every vertex of a path lies weakly north-east of its start and weakly south-west of its
end. -/
theorem le_of_mem_vertices (p : Path u v) {w : LatticeQuiver} (hw : w ∈ p.vertices) :
    u.x ≤ w.x ∧ u.y ≤ w.y ∧ w.x ≤ v.x ∧ w.y ≤ v.y := by
  obtain ⟨p₁, p₂, -⟩ := p.exists_eq_comp_of_mem_vertices hw
  have := le_of_path p₁
  have := le_of_path p₂
  omega

/-- The `k`-th vertex of a path lies on the `k`-th level after its start. -/
theorem level_getElem_vertices (p : Path u v) (k : ℕ) (hk : k < p.vertices.length) :
    p.vertices[k].x + p.vertices[k].y = u.x + u.y + k := by
  induction k with
  | zero => simp [Path.getElem_vertices_zero]
  | succ k ih =>
    obtain ⟨⟨e⟩⟩ := p.isChain_vertices.getElem k hk
    have := e.2.2
    have := ih (by omega)
    push_cast
    omega

/-- At most one path joins a point to itself: the trivial one. -/
instance (u : LatticeQuiver) : Subsingleton (Path u u) :=
  ⟨fun p q ↦ by
    have hp := level_eq_add_length p
    have hq := level_eq_add_length q
    rw [p.eq_nil_of_length_zero (by omega), q.eq_nil_of_length_zero (by omega)]⟩

/-- There are only finitely many paths between two points. -/
instance (u v : LatticeQuiver) : Finite (Path u v) := by
  have (b : LatticeQuiver) : Finite (Σ c : LatticeQuiver, c ⟶ b) := by
    refine Finite.of_injective
      (β := ({⟨b.x - 1, b.y⟩, ⟨b.x, b.y - 1⟩} : Set LatticeQuiver))
      (fun c ↦ ⟨c.1, eq_or_eq_of_hom c.2⟩) fun c d hcd ↦ ?_
    have h : c.1 = d.1 := congrArg Subtype.val hcd
    exact Sigma.ext h (Subsingleton.helim (congrArg (· ⟶ b) h) _ _)
  have := Quiver.finite_boundedPaths (v.x + v.y - (u.x + u.y)).toNat u v
  refine Finite.of_injective (β := Path.BoundedPaths u v (v.x + v.y - (u.x + u.y)).toNat)
    (fun p ↦ ⟨p, ?_⟩) fun p q h ↦ congrArg Subtype.val h
  have := level_eq_add_length p
  omega

/-- There is no path from `u` to `v` unless `v` is weakly north-east of `u`. -/
theorem isEmpty_path (h : v.x < u.x ∨ v.y < u.y) : IsEmpty (Path u v) :=
  ⟨fun p ↦ by have := le_of_path p; omega⟩

/-- A path to a point `v` other than its start is, in exactly one way, a path to `⟨v.x - 1, v.y⟩`
followed by the east step or a path to `⟨v.x, v.y - 1⟩` followed by the north step into `v`. -/
private theorem bijective_sumElim_cons (hne : u ≠ v) (he : (⟨v.x - 1, v.y⟩ : LatticeQuiver) ⟶ v)
    (hn : (⟨v.x, v.y - 1⟩ : LatticeQuiver) ⟶ v) :
    Function.Bijective (Sum.elim (fun p : Path u ⟨v.x - 1, v.y⟩ ↦ p.cons he)
      fun p : Path u ⟨v.x, v.y - 1⟩ ↦ p.cons hn) := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rintro (p | p) (q | q) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (eq_of_heq (Path.heq_of_cons_eq_cons h))
    · have := congrArg LatticeQuiver.x (Path.obj_eq_of_cons_eq_cons h)
      dsimp only at this
      omega
    · have := congrArg LatticeQuiver.x (Path.obj_eq_of_cons_eq_cons h)
      dsimp only at this
      omega
    · exact congrArg Sum.inr (eq_of_heq (Path.heq_of_cons_eq_cons h))
  · cases p with
    | nil => exact absurd rfl hne
    | cons q e =>
      rcases eq_or_eq_of_hom e with rfl | rfl
      · exact ⟨.inl q, congrArg q.cons (Subsingleton.elim _ _)⟩
      · exact ⟨.inr q, congrArg q.cons (Subsingleton.elim _ _)⟩

/-- **Pascal's recursion for lattice paths.** A path to a point `v` other than its start ends
with an east step from `⟨v.x - 1, v.y⟩` or a north step from `⟨v.x, v.y - 1⟩`. -/
theorem card_path_eq_add (hne : u ≠ v) :
    Nat.card (Path u v) = Nat.card (Path u ⟨v.x - 1, v.y⟩) + Nat.card (Path u ⟨v.x, v.y - 1⟩) := by
  have he : (⟨v.x - 1, v.y⟩ : LatticeQuiver) ⟶ v := homOfEq (east _) rfl (by ext <;> simp)
  have hn : (⟨v.x, v.y - 1⟩ : LatticeQuiver) ⟶ v := homOfEq (north _) rfl (by ext <;> simp)
  rw [← Nat.card_sum]
  exact (Nat.card_eq_of_bijective _ (bijective_sumElim_cons hne he hn)).symm

/-- **The weighted recursion for lattice paths.** For arrow weights `w`, the total weight of the
paths to a point `v` other than their start is the sum over the two arrows into `v`, east from
`⟨v.x - 1, v.y⟩` and north from `⟨v.x, v.y - 1⟩`, of the total weight of the paths to the source of
the arrow times the weight of the arrow. -/
theorem finsum_weight_eq_add {R : Type*} [Semiring R] (w : ∀ {x y : LatticeQuiver}, (x ⟶ y) → R)
    (hne : u ≠ v) (he : (⟨v.x - 1, v.y⟩ : LatticeQuiver) ⟶ v)
    (hn : (⟨v.x, v.y - 1⟩ : LatticeQuiver) ⟶ v) :
    ∑ᶠ p : Path u v, p.weight w =
      (∑ᶠ p : Path u ⟨v.x - 1, v.y⟩, p.weight w) * w he +
        (∑ᶠ p : Path u ⟨v.x, v.y - 1⟩, p.weight w) * w hn := by
  have (a b : LatticeQuiver) : Fintype (Path a b) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul]
  rw [← (bijective_sumElim_cons hne he hn).sum_comp, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Path.weight_cons]

/-- **Lattice paths are counted by binomial coefficients.** If `v` lies `h` steps east and `k`
steps north of `u`, there are `(h + k).choose h` paths from `u` to `v`. -/
theorem card_path (u v : LatticeQuiver) (h k : ℕ) (hx : v.x = u.x + h) (hy : v.y = u.y + k) :
    Nat.card (Path u v) = (h + k).choose h := by
  obtain ⟨n, hn⟩ : ∃ n, h + k = n := ⟨_, rfl⟩
  induction n generalizing v h k with
  | zero =>
    obtain ⟨rfl, rfl⟩ : h = 0 ∧ k = 0 := by omega
    obtain rfl : v = u := LatticeQuiver.ext (by simpa using hx) (by simpa using hy)
    have : Nonempty (Path v v) := ⟨.nil⟩
    simp [Nat.card_unique]
  | succ n ih =>
    rw [card_path_eq_add fun huv ↦ by subst huv; omega]
    rcases h with _ | h <;> rcases k with _ | k
    · omega
    · have := isEmpty_path (u := u) (v := ⟨v.x - 1, v.y⟩) (.inl (by dsimp only; omega))
      rw [Nat.card_of_isEmpty, ih _ 0 k (by simpa using hx) (by dsimp only; omega) (by omega)]
      simp
    · have := isEmpty_path (u := u) (v := ⟨v.x, v.y - 1⟩) (.inr (by dsimp only; omega))
      rw [ih _ h 0 (by dsimp only; omega) (by simpa using hy) (by omega), Nat.card_of_isEmpty]
      simp
    · rw [ih _ h (k + 1) (by dsimp only; omega) (by simpa using hy) (by omega),
        ih _ (h + 1) k (by simpa using hx) (by dsimp only; omega) (by omega),
        show h + 1 + (k + 1) = h + (k + 1) + 1 by omega, Nat.choose_succ_succ,
        show h + 1 + k = h + (k + 1) by omega]

/-- **Lattice paths are counted by `latticePathCount`.** The number of paths from `u` to `v` is
the number of lattice paths with `v.x - u.x` east and `v.y - u.y` north steps, which is `0` unless
both step counts are nonnegative. -/
theorem card_path_eq_latticePathCount (u v : LatticeQuiver) :
    Nat.card (Path u v) = latticePathCount (v.x - u.x) (v.y - u.y) := by
  by_cases h : u.x ≤ v.x ∧ u.y ≤ v.y
  · rw [card_path u v (v.x - u.x).toNat (v.y - u.y).toNat (by omega) (by omega),
      latticePathCount_of_nonneg (by omega) (by omega), Int.toNat_add (by omega) (by omega)]
  · have := isEmpty_path (u := u) (v := v) (by omega)
    rw [Nat.card_of_isEmpty]
    rcases not_and_or.mp h with h | h
    · exact (latticePathCount_of_neg_left (by omega) _).symm
    · exact (latticePathCount_of_neg_right _ (by omega)).symm

/-- There is a path from `u` to `v` exactly when `v` is weakly north-east of `u`. -/
@[simp]
theorem nonempty_path_iff : Nonempty (Path u v) ↔ u.x ≤ v.x ∧ u.y ≤ v.y := by
  refine ⟨fun ⟨p⟩ ↦ le_of_path p, fun h ↦ ?_⟩
  have hc := card_path u v (v.x - u.x).toNat (v.y - u.y).toNat (by omega) (by omega)
  exact (Nat.card_pos_iff.mp (hc ▸ Nat.choose_pos (Nat.le_add_right _ _))).1

/-- **The east-then-north hook.** If `v` is weakly north-east of `u`, some path from `u` to `v`
has all its vertices on the horizontal segment from `u` to `⟨v.x, u.y⟩` or on the vertical
segment from `⟨v.x, u.y⟩` to `v`. -/
theorem exists_path_hook (hx : u.x ≤ v.x) (hy : u.y ≤ v.y) :
    ∃ p : Path u v, ∀ w ∈ p.vertices,
      w.y = u.y ∧ u.x ≤ w.x ∧ w.x ≤ v.x ∨ w.x = v.x ∧ u.y ≤ w.y ∧ w.y ≤ v.y := by
  obtain ⟨p⟩ := (nonempty_path_iff (u := u) (v := ⟨v.x, u.y⟩)).2 ⟨hx, le_rfl⟩
  obtain ⟨q⟩ := (nonempty_path_iff (u := ⟨v.x, u.y⟩) (v := v)).2 ⟨le_rfl, hy⟩
  refine ⟨p.comp q, fun w hw ↦ ?_⟩
  rcases (Path.mem_vertices_comp p q).1 hw with hw | hw
  · obtain ⟨p₁, p₂, -⟩ := p.exists_eq_comp_of_mem_vertices hw
    exact .inl ⟨le_antisymm (le_of_path p₂).2 (le_of_path p₁).2, (le_of_path p₁).1,
      (le_of_path p₂).1⟩
  · obtain ⟨q₁, q₂, -⟩ := q.exists_eq_comp_of_mem_vertices hw
    exact .inr ⟨le_antisymm (le_of_path q₂).1 (le_of_path q₁).1, (le_of_path q₁).2,
      (le_of_path q₂).2⟩

/-- The position on a path of its vertex on a given level lies within its vertex list. -/
private theorem toNat_sub_lt_length_vertices (p : Path u v)
    (t : Set.Icc (u.x + u.y) (v.x + v.y)) : (t - (u.x + u.y)).toNat < p.vertices.length := by
  have := level_eq_add_length p
  have := t.property.2
  rw [Path.vertices_length]
  omega

end LatticeQuiver

open LatticeQuiver

/-- The north-east lattice path traced by a path `p` of the lattice quiver: its vertex on level `t`
is the vertex of `p` at position `t - (u.x + u.y)`. -/
def _root_.Quiver.Path.toLatticePath {u v : LatticeQuiver} (p : Path u v) :
    LatticePath (u.x + u.y) (v.x + v.y) where
  le := by have := level_eq_add_length p; omega
  vertex t :=
    have := toNat_sub_lt_length_vertices p t
    (p.vertices[(t - (u.x + u.y)).toNat].x, p.vertices[(t - (u.x + u.y)).toNat].y)
  level t := by
    have := level_getElem_vertices p _ (toNat_sub_lt_length_vertices p t)
    have := t.property.1
    dsimp only
    omega
  step i j h := by
    have hj : (j - (u.x + u.y)).toNat = (i - (u.x + u.y)).toNat + 1 := by
      have := i.property.1
      omega
    obtain ⟨⟨e⟩⟩ := p.isChain_vertices.getElem _ (hj ▸ toNat_sub_lt_length_vertices p j)
    simp only [hj]
    omega

variable {u v : LatticeQuiver}

/-- The vertex on level `u.x + u.y + k` of the lattice path traced by `p` is the `k`-th vertex
of `p`. -/
theorem _root_.Quiver.Path.toLatticePath_vertex (p : Path u v) (k : ℕ)
    (hk : k < p.vertices.length) (t : Set.Icc (u.x + u.y) (v.x + v.y))
    (ht : (t : ℤ) = u.x + u.y + k) :
    p.toLatticePath.vertex t = equivProd p.vertices[k] := by
  obtain rfl : (t - (u.x + u.y)).toNat = k := by omega
  rfl

/-- Every vertex of the lattice path traced by `p` is a vertex of `p`. -/
theorem _root_.Quiver.Path.exists_mem_vertices_toLatticePath_vertex (p : Path u v)
    (t : Set.Icc (u.x + u.y) (v.x + v.y)) :
    ∃ w ∈ p.vertices, p.toLatticePath.vertex t = equivProd w :=
  ⟨_, List.getElem_mem (toNat_sub_lt_length_vertices p t),
    p.toLatticePath_vertex _ (toNat_sub_lt_length_vertices p t) t (by have := t.property.1; omega)⟩

/-- The lattice path traced by `p` starts at the start of `p`. -/
@[simp] theorem _root_.Quiver.Path.toLatticePath_start (p : Path u v) :
    p.toLatticePath.start = equivProd u := by
  rw [← LatticePath.vertex_left _ ⟨le_rfl, p.toLatticePath.le⟩,
    p.toLatticePath_vertex 0 p.length_vertices_pos _ (by simp), Path.getElem_vertices_zero]

/-- The lattice path traced by `p` finishes at the end of `p`. -/
@[simp] theorem _root_.Quiver.Path.toLatticePath_finish (p : Path u v) :
    p.toLatticePath.finish = equivProd v := by
  have := level_eq_add_length p
  rw [← LatticePath.vertex_right _ ⟨p.toLatticePath.le, le_rfl⟩,
    p.toLatticePath_vertex (p.vertices.length - 1) (by rw [Path.vertices_length]; omega) _
      (by rw [Path.vertices_length]; push_cast; omega),
    ← List.getLast_eq_getElem p.vertices_ne_nil, Path.vertices_getLast]

/-- The vertices of `p` are the vertices of the lattice path traced by `p`. -/
theorem _root_.Quiver.Path.mem_vertices_iff_exists_toLatticePath_vertex (p : Path u v)
    {w : LatticeQuiver} : w ∈ p.vertices ↔ ∃ t, p.toLatticePath.vertex t = equivProd w := by
  constructor
  · intro hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    have := level_eq_add_length p
    have := p.vertices_length
    exact ⟨⟨u.x + u.y + k, by omega, by omega⟩, p.toLatticePath_vertex k hk _ rfl⟩
  · rintro ⟨t, ht⟩
    obtain ⟨w', hw', h⟩ := p.exists_mem_vertices_toLatticePath_vertex t
    rwa [equivProd.injective (ht.symm.trans h)]

/-- A path of the lattice quiver is determined by the lattice path it traces. -/
theorem _root_.Quiver.Path.toLatticePath_injective :
    Function.Injective (Path.toLatticePath : Path u v → _) := by
  intro p q h
  have hp := level_eq_add_length p
  have hq := level_eq_add_length q
  have hpv := p.vertices_length
  have hqv := q.vertices_length
  have hpq : p.vertices = q.vertices := List.ext_getElem (by omega) fun k hkp hkq ↦ ?_
  · exact ArrowWalk.vertices_injective (Q := fun a b : LatticeQuiver ↦ a ⟶ b) hpq
  refine equivProd.injective ?_
  have ht : u.x + u.y + k ∈ Set.Icc (u.x + u.y) (v.x + v.y) := ⟨by omega, by omega⟩
  rw [← p.toLatticePath_vertex k hkp ⟨_, ht⟩ rfl, h, q.toLatticePath_vertex k hkq ⟨_, ht⟩ rfl]

/-- Every north-east lattice path from `u` to `v` is traced by a path of the lattice quiver. -/
theorem LatticePath.exists_toLatticePath_eq (p : LatticePath (u.x + u.y) (v.x + v.y))
    (hs : p.start = equivProd u) (hf : p.finish = equivProd v) :
    ∃ q : Path u v, q.toLatticePath = p := by
  have hle := p.le
  -- List the vertices of `p` level by level; consecutive ones are joined by a unit step.
  let f : Fin ((v.x + v.y - (u.x + u.y)).toNat + 1) → LatticeQuiver := fun i ↦
    equivProd.symm (p.vertex ⟨u.x + u.y + i, by omega, by omega⟩)
  have hchain : (List.ofFn f).IsChain fun a b ↦ Nonempty (a ⟶ b) := by
    rw [List.isChain_ofFn]
    intro i hi
    have h₁ := p.level ⟨u.x + u.y + i, by omega, by omega⟩
    have h₂ := p.level ⟨u.x + u.y + (i + 1 : ℕ), by omega, by omega⟩
    have h₃ := p.step ⟨u.x + u.y + i, by omega, by omega⟩
      ⟨u.x + u.y + (i + 1 : ℕ), by omega, by omega⟩ (by dsimp only; omega)
    dsimp only at h₁ h₂
    simp only [f, nonempty_hom_iff, equivProd_symm_apply]
    omega
  have hf0 : f 0 = u := by
    rw [Equiv.symm_apply_eq, ← hs, ← p.vertex_left ⟨le_rfl, hle⟩]
    simp
  have hfl : f (Fin.last _) = v := by
    rw [Equiv.symm_apply_eq, ← hf, ← p.vertex_right ⟨hle, le_rfl⟩]
    congr 2
    simp [hle]
  obtain ⟨q, hq⟩ := ArrowWalk.exists_vertices_eq_of_isChain (Q := fun a b : LatticeQuiver ↦ a ⟶ b)
    hchain (s := u) (t := v) (by simp [List.ofFn_succ, hf0])
    (by rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn_succ, hfl])
  have hq' : q.vertices = List.ofFn f := hq
  refine ⟨q, LatticePath.ext (funext fun t ↦ ?_)⟩
  have ht₁ := t.property.1
  have ht₂ := t.property.2
  rw [q.toLatticePath_vertex (t - (u.x + u.y)).toNat (by simp only [hq', List.length_ofFn]; omega) t
    (by omega)]
  simp only [hq', List.getElem_ofFn, f, Equiv.apply_symm_apply]
  congr 1
  exact Subtype.ext (by dsimp only; omega)

namespace LatticeQuiver

/-- **Paths of the lattice quiver are north-east lattice paths.** The paths from `u` to `v` are in
bijection with the lattice paths from level `a` to level `b` that start at `u` and finish at `v`,
where `a` and `b` are the levels of `u` and `v`. They are variables, so that they may be written in
any form. -/
noncomputable def latticePathEquiv (u v : LatticeQuiver) {a b : ℤ} (ha : u.x + u.y = a)
    (hb : v.x + v.y = b) :
    Path u v ≃ {p : LatticePath a b // p.start = equivProd u ∧ p.finish = equivProd v} :=
  match a, b, ha, hb with
  | _, _, rfl, rfl =>
    Equiv.ofBijective (fun p ↦ ⟨p.toLatticePath, p.toLatticePath_start, p.toLatticePath_finish⟩)
      ⟨fun _ _ h ↦ Path.toLatticePath_injective (congrArg Subtype.val h), fun p ↦
        (p.val.exists_toLatticePath_eq p.property.1 p.property.2).imp fun _ h ↦ Subtype.ext h⟩

/-- When the levels are written as sums of coordinates, `latticePathEquiv` sends a path to the
lattice path it traces. -/
@[simp]
theorem coe_latticePathEquiv_apply (u v : LatticeQuiver) (p : Path u v) :
    (latticePathEquiv u v rfl rfl p).val = p.toLatticePath :=
  (rfl)

/-- The bijection `latticePathEquiv` preserves the vertices of a path. -/
theorem mem_vertices_iff_exists_latticePathEquiv_vertex (u v : LatticeQuiver) {a b : ℤ}
    (ha : u.x + u.y = a) (hb : v.x + v.y = b) (p : Path u v) {w : LatticeQuiver} :
    w ∈ p.vertices ↔ ∃ t, (latticePathEquiv u v ha hb p).val.vertex t = equivProd w := by
  subst ha hb
  exact p.mem_vertices_iff_exists_toLatticePath_vertex

/-- **Crossing lattice paths meet.** A path `p` of the lattice quiver that starts weakly
south-east of the start of a path `q` and finishes weakly north-west of the end of `q` shares a
vertex with `q`. -/
theorem exists_mem_vertices_of_crossing {u' v' : LatticeQuiver} (p : Path u v) (q : Path u' v')
    (hstartX : u'.x ≤ u.x) (hstartY : u.y ≤ u'.y) (hfinishX : v.x ≤ v'.x)
    (hfinishY : v'.y ≤ v.y) : ∃ w ∈ p.vertices, w ∈ q.vertices := by
  obtain ⟨i, j, h⟩ := p.toLatticePath.exists_common_vertex_of_crossing q.toLatticePath
    (by simpa using hstartX) (by simpa using hstartY) (by simpa using hfinishX)
    (by simpa using hfinishY)
  obtain ⟨w, hw, hwi⟩ := p.exists_mem_vertices_toLatticePath_vertex i
  obtain ⟨w', hw', hwj⟩ := q.exists_mem_vertices_toLatticePath_vertex j
  obtain rfl : w = w' := equivProd.injective (hwi.symm.trans (h.trans hwj))
  exact ⟨w, hw, hw'⟩

end LatticeQuiver

end TauCeti
