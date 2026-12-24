/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path.Weight
public import TauCeti.Combinatorics.LatticePath.Quiver
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Rename
import TauCeti.Combinatorics.LatticePath.EastHeight
import TauCeti.Combinatorics.Network.Walk
import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# The grid of right and down steps

`TauCeti.RightDownGrid` is the quiver on the points of `ℕ × ℕ` with an arrow from each point to its
right neighbour, `(x, y) ⟶ (x + 1, y)`, and from each point of positive height to its lower
neighbour, `(x, y + 1) ⟶ (x, y)`. A right step at height `y` carries the weight `X y` of the
polynomial ring `MvPolynomial ℕ R`, and a down step the weight `1`
(`TauCeti.RightDownGrid.stepWeight`). These are the weighted lattice paths of Stanley's form of
the Lindström–Gessel–Viennot lemma.

The reflection `(x, y) ↦ (x, -y)` (`TauCeti.RightDownGrid.reflect`) turns right steps into east
steps and down steps into north steps, and the level `x - y` of a point
(`TauCeti.RightDownGrid.level`) into the sum of the coordinates of its image. It is a prefunctor
into the north-east lattice quiver (`TauCeti.RightDownGrid.toLatticeQuiver`), and the paths of the
grid from `u` to `v` are exactly the paths of the lattice quiver between the reflected points
(`TauCeti.RightDownGrid.pathEquivLatticeQuiver`): a path of the lattice quiver starting at the
reflection of a point of `ℕ × ℕ` and ending at another such reflection stays in the quadrant where
the reflection is invertible. Composing with `TauCeti.LatticeQuiver.pathEquivLatticePath`, the
paths of the grid are the north-east lattice paths between the reflected endpoints, with the
reflected vertices (`TauCeti.RightDownGrid.exists_equiv_latticePath`). Hence there are finitely many
paths between two points, and their number is `TauCeti.latticePathCount (v.x - u.x) (u.y - v.y)`
(`TauCeti.RightDownGrid.card_path_eq_latticePathCount`).

A path from `u` to `v` is determined by the heights `u.y ≥ k₁ ≥ ⋯ ≥ k_m ≥ v.y` of its
`m = v.x - u.x` right steps, read from left to right, and its weight is `X k₁ ⋯ X k_m`. These are
the monomials of degree `m` in `X v.y, …, X u.y`, each once, so the total weight of the paths from
`u` to `v` is the complete homogeneous symmetric polynomial
`TauCeti.intervalHsymm R (v.x - u.x) u.y v.y` in these variables
(`TauCeti.RightDownGrid.finsum_weight_eq_intervalHsymm`). The heights are read off the heights of
the east steps of the reflected path, `Quiver.Path.eastHeight`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012),
  §2.7, (2.35) and (2.36).
* C. Krattenthaler, *Lattice path enumeration*, in *Handbook of Enumerative Combinatorics*, CRC
  Press (2015), §10.13.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit `21382f1`,
  `EnumerativeCombinatorics/LatticePath/RightDownPath.lean`: a prior formalization of the
  right-down grid, its reflection and its path generating function, with paths as sequences of
  points rather than quiver paths.
-/

public section

namespace TauCeti

open _root_.Quiver LatticeQuiver MvPolynomial

/-- `h(m; c, d)`: the complete homogeneous symmetric polynomial of degree `m` in the variables
`X d, …, X c` of `MvPolynomial ℕ R` when `d ≤ c`, which is `0` in negative degree, and `0` when
`c < d`. For `c < d` this is `0` even in degree `0`, where the complete homogeneous polynomial in
no variables would be `1`; with this convention it is the total weight of the paths of the grid
of right and down steps (`TauCeti.RightDownGrid.finsum_weight_eq_intervalHsymm`). -/
noncomputable def intervalHsymm (R : Type*) [CommSemiring R] (m : ℤ) (c d : ℕ) :
    MvPolynomial ℕ R :=
  if d ≤ c then rename Subtype.val (hsymmInt (Finset.Icc d c) R m) else 0

section intervalHsymm

variable (R : Type*) [CommSemiring R]

/-- `h(m; c, d)` vanishes when `c < d`. -/
theorem intervalHsymm_of_lt (m : ℤ) {c d : ℕ} (h : c < d) : intervalHsymm R m c d = 0 := by
  simp [intervalHsymm, Nat.not_le.2 h]

/-- `h(m; c, d)` vanishes in negative degree. -/
theorem intervalHsymm_of_neg {m : ℤ} (hm : m < 0) (c d : ℕ) : intervalHsymm R m c d = 0 := by
  simp [intervalHsymm, hm]

/-- In a natural-number degree `n` and for `d ≤ c`, `h(n; c, d)` is `MvPolynomial.hsymm` in the
variables indexed by `Finset.Icc d c`, renamed into `MvPolynomial ℕ R`. -/
theorem intervalHsymm_natCast {c d : ℕ} (n : ℕ) (h : d ≤ c) :
    intervalHsymm R n c d = rename Subtype.val (hsymm (Finset.Icc d c) R n) := by
  simp [intervalHsymm, h]

/-- `h(0; c, d) = 1` for `d ≤ c`. -/
@[simp]
theorem intervalHsymm_zero {c d : ℕ} (h : d ≤ c) : intervalHsymm R 0 c d = 1 := by
  simpa using intervalHsymm_natCast R 0 h

/-- **`h(n; c, d)` as a sum over weakly increasing words**: for `d ≤ c` it is the sum of the
monomials `X (f 0) ⋯ X (f (n - 1))` over the weakly increasing words `f` of length `n` in
`d, …, c`. -/
theorem intervalHsymm_natCast_eq_sum_monotone {c d : ℕ} (n : ℕ) (h : d ≤ c)
    [DecidablePred (Monotone : (Fin n → Finset.Icc d c) → Prop)] :
    intervalHsymm R n c d =
      ∑ f : Fin n → Finset.Icc d c with Monotone f, ∏ i, X (f i : ℕ) := by
  rw [intervalHsymm_natCast R n h]
  convert congrArg (rename Subtype.val) (hsymm_eq_sum_monotone (Finset.Icc d c) R n) using 3
  simp_rw [map_sum, map_prod, rename_X]

end intervalHsymm

/-- A point of `ℕ × ℕ`, a vertex of the grid of right and down unit steps: the arrows are the right
steps `(x, y) ⟶ (x + 1, y)` and the down steps `(x, y + 1) ⟶ (x, y)`. It is a structure of its own,
so that no other quiver structure on `ℕ × ℕ` interferes. -/
@[ext] structure RightDownGrid where
  /-- The horizontal coordinate. -/
  x : ℕ
  /-- The height. -/
  y : ℕ
  deriving DecidableEq

namespace RightDownGrid

/-- An arrow `u ⟶ v` is a unit step to the right, `v = (u.x + 1, u.y)`, or down,
`u = (v.x, v.y + 1)`. -/
instance : Quiver RightDownGrid where
  Hom u v := PLift (v.x = u.x + 1 ∧ v.y = u.y ∨ v.x = u.x ∧ u.y = v.y + 1)

instance (u v : RightDownGrid) : Subsingleton (u ⟶ v) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- There is an arrow `u ⟶ v` exactly when `v` is the right neighbour of `u` or the lower
neighbour of `u`. -/
@[simp]
theorem nonempty_hom_iff (u v : RightDownGrid) :
    Nonempty (u ⟶ v) ↔ v.x = u.x + 1 ∧ v.y = u.y ∨ v.x = u.x ∧ u.y = v.y + 1 :=
  ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩

/-- The right step from `(i, j)` to `(i + 1, j)`. -/
def right (i j : ℕ) : (⟨i, j⟩ : RightDownGrid) ⟶ ⟨i + 1, j⟩ :=
  ⟨.inl ⟨rfl, rfl⟩⟩

/-- The down step from `(i, j + 1)` to `(i, j)`. -/
def down (i j : ℕ) : (⟨i, j + 1⟩ : RightDownGrid) ⟶ ⟨i, j⟩ :=
  ⟨.inr ⟨rfl, rfl⟩⟩

/-- The reflection `(x, y) ↦ (x, -y)` into the integer plane, which turns right steps into east
steps and down steps into north steps. -/
def reflect (u : RightDownGrid) : ℤ × ℤ :=
  (u.x, -u.y)

/-- The level `x - y` of a point, the sum of the coordinates of its reflection. Each step raises
it by one. -/
def level (u : RightDownGrid) : ℤ :=
  u.x - u.y

/-- The reflection keeps the horizontal coordinate. -/
@[simp]
theorem reflect_fst (u : RightDownGrid) : u.reflect.1 = u.x :=
  (rfl)

/-- The reflection negates the height. -/
@[simp]
theorem reflect_snd (u : RightDownGrid) : u.reflect.2 = -u.y :=
  (rfl)

/-- The level of a point is its horizontal coordinate minus its height. -/
theorem level_eq_sub (u : RightDownGrid) : u.level = (u.x : ℤ) - u.y :=
  (rfl)

/-- The reflection `(x, y) ↦ (x, -y)` as a prefunctor into the north-east lattice quiver: a right
step becomes an east step and a down step a north step. -/
def toLatticeQuiver : RightDownGrid ⥤q LatticeQuiver where
  obj u := ⟨u.x, -u.y⟩
  map e := ⟨by have := e.down; dsimp only; omega⟩

/-- The reflection keeps the horizontal coordinate. -/
@[simp]
theorem toLatticeQuiver_obj_x (u : RightDownGrid) : (toLatticeQuiver.obj u).x = u.x :=
  (rfl)

/-- The reflection negates the height. -/
@[simp]
theorem toLatticeQuiver_obj_y (u : RightDownGrid) : (toLatticeQuiver.obj u).y = -u.y :=
  (rfl)

/-- The point of `ℤ × ℤ` underlying the image of `u` in the lattice quiver is the reflection of
`u`. -/
theorem equivProd_toLatticeQuiver_obj (u : RightDownGrid) :
    equivProd (toLatticeQuiver.obj u) = u.reflect := by
  simp [reflect]

/-- The level of a point is the sum of the coordinates of its image in the lattice quiver. -/
theorem level_eq_toLatticeQuiver_obj_x_add_y (u : RightDownGrid) :
    u.level = (toLatticeQuiver.obj u).x + (toLatticeQuiver.obj u).y := by
  simp [level, sub_eq_add_neg]

/-- The reflection is injective on points. -/
theorem toLatticeQuiver_obj_injective : Function.Injective toLatticeQuiver.obj := fun u v h ↦ by
  have hx := congrArg LatticeQuiver.x h
  have hy := congrArg LatticeQuiver.y h
  simp only [toLatticeQuiver_obj_x, toLatticeQuiver_obj_y, Nat.cast_inj, neg_inj] at hx hy
  exact RightDownGrid.ext hx hy

/-- The point `(w.x, -w.y)` of the grid, read back from a point `w` of the lattice quiver; it is a
preimage of `w` under the reflection when `0 ≤ w.x` and `w.y ≤ 0`. -/
private def ofLatticeQuiver (w : LatticeQuiver) : RightDownGrid :=
  ⟨w.x.toNat, (-w.y).toNat⟩

private theorem ofLatticeQuiver_toLatticeQuiver_obj (u : RightDownGrid) :
    ofLatticeQuiver (toLatticeQuiver.obj u) = u :=
  RightDownGrid.ext (by simp [ofLatticeQuiver]) (by simp [ofLatticeQuiver])

private theorem toLatticeQuiver_obj_ofLatticeQuiver {w : LatticeQuiver} (hx : 0 ≤ w.x)
    (hy : w.y ≤ 0) : toLatticeQuiver.obj (ofLatticeQuiver w) = w :=
  LatticeQuiver.ext (by simp [ofLatticeQuiver, hx]) (by simp [ofLatticeQuiver]; omega)

variable {u v : RightDownGrid}

/-- Reflection is injective on paths: a path of the grid is determined by its vertices. -/
private theorem mapPath_injective (u v : RightDownGrid) :
    Function.Injective (toLatticeQuiver.mapPath : Path u v → Path _ _) := fun p q h ↦ by
  have h' := congrArg Path.vertices h
  rw [Prefunctor.vertices_mapPath, Prefunctor.vertices_mapPath] at h'
  exact ArrowWalk.vertices_injective (Q := fun a b : RightDownGrid ↦ a ⟶ b)
    (List.map_injective_iff.2 toLatticeQuiver_obj_injective h')

/-- Every path of the lattice quiver between reflected points is the reflection of a path of the
grid. -/
private theorem mapPath_surjective (u v : RightDownGrid) :
    Function.Surjective (toLatticeQuiver.mapPath : Path u v → Path _ _) := fun q ↦ by
  -- Every vertex of `q` lies in the quadrant `0 ≤ x`, `y ≤ 0`, where reflection is invertible.
  have hq (w : LatticeQuiver) (hw : w ∈ q.vertices) : 0 ≤ w.x ∧ w.y ≤ 0 := by
    have := le_of_mem_vertices q hw
    simp only [toLatticeQuiver_obj_x, toLatticeQuiver_obj_y] at this
    omega
  have hchain : (q.vertices.map ofLatticeQuiver).IsChain fun a b ↦ Nonempty (a ⟶ b) := by
    rw [List.isChain_map]
    refine List.IsChain.imp (fun a b ⟨ha, hb, ⟨⟨h⟩⟩⟩ ↦ ?_)
      (List.IsChain.iff_mem.1 q.isChain_vertices)
    have := hq a ha
    have := hq b hb
    simp only [nonempty_hom_iff, ofLatticeQuiver]
    omega
  obtain ⟨p, hp⟩ : ∃ p : Path u v, p.vertices = q.vertices.map ofLatticeQuiver :=
    ArrowWalk.exists_vertices_eq_of_isChain (Q := fun a b : RightDownGrid ↦ a ⟶ b) hchain
      (by rw [List.head?_map, q.vertices_head?, Option.map_some,
        ofLatticeQuiver_toLatticeQuiver_obj])
      (by rw [List.getLast?_map, List.getLast?_eq_some_getLast q.vertices_ne_nil,
        q.vertices_getLast, Option.map_some, ofLatticeQuiver_toLatticeQuiver_obj])
  have hv : (toLatticeQuiver.mapPath p).vertices = q.vertices := by
    rw [Prefunctor.vertices_mapPath, hp, List.map_map]
    exact (List.map_congr_left fun w hw ↦
      toLatticeQuiver_obj_ofLatticeQuiver (hq w hw).1 (hq w hw).2).trans (List.map_id _)
  exact ⟨p, ArrowWalk.vertices_injective (Q := fun a b : LatticeQuiver ↦ a ⟶ b) hv⟩

/-- **The reflection on paths.** The paths of the grid from `u` to `v` correspond, by reflection,
to the paths of the north-east lattice quiver between the reflections of `u` and `v`. -/
noncomputable def pathEquivLatticeQuiver (u v : RightDownGrid) :
    Path u v ≃ Path (toLatticeQuiver.obj u) (toLatticeQuiver.obj v) :=
  Equiv.ofBijective toLatticeQuiver.mapPath ⟨mapPath_injective u v, mapPath_surjective u v⟩

/-- `TauCeti.RightDownGrid.pathEquivLatticeQuiver` reflects a path arrow by arrow. -/
@[simp]
theorem pathEquivLatticeQuiver_apply (p : Path u v) :
    pathEquivLatticeQuiver u v p = toLatticeQuiver.mapPath p :=
  (rfl)

/-- A point lies on a path of the grid exactly when its reflection lies on the reflected path. -/
theorem mem_vertices_iff_mem_vertices_mapPath (p : Path u v) {z : RightDownGrid} :
    z ∈ p.vertices ↔ toLatticeQuiver.obj z ∈ (toLatticeQuiver.mapPath p).vertices := by
  rw [Prefunctor.vertices_mapPath, List.mem_map_of_injective toLatticeQuiver_obj_injective]

/-- **The reflection to lattice paths.** The paths of the grid from `u` to `v` correspond to the
north-east lattice paths that start at the reflection of `u` and finish at the reflection of `v`,
and the vertices of the lattice path are the reflections of the vertices of the path. -/
theorem exists_equiv_latticePath (u v : RightDownGrid) :
    ∃ e : Path u v ≃ {p : LatticePath u.level v.level //
        p.start = u.reflect ∧ p.finish = v.reflect},
      ∀ (P : Path u v) (z : RightDownGrid),
        z ∈ P.vertices ↔ ∃ i, (e P).val.vertex i = z.reflect := by
  rw [level_eq_toLatticeQuiver_obj_x_add_y, level_eq_toLatticeQuiver_obj_x_add_y,
    ← equivProd_toLatticeQuiver_obj u, ← equivProd_toLatticeQuiver_obj v]
  refine ⟨(pathEquivLatticeQuiver u v).trans (pathEquivLatticePath _ _), fun P z ↦ ?_⟩
  rw [Equiv.trans_apply, coe_pathEquivLatticePath_apply, pathEquivLatticeQuiver_apply,
    mem_vertices_iff_mem_vertices_mapPath, Path.mem_vertices_iff_exists_toLatticePath_vertex,
    equivProd_toLatticeQuiver_obj]

/-- Along a path of the grid the horizontal coordinate increases weakly and the height decreases
weakly. -/
theorem le_of_path (p : Path u v) : u.x ≤ v.x ∧ v.y ≤ u.y := by
  have := LatticeQuiver.le_of_path (toLatticeQuiver.mapPath p)
  simp only [toLatticeQuiver_obj_x, toLatticeQuiver_obj_y] at this
  omega

/-- There are only finitely many paths between two points of the grid. -/
instance (u v : RightDownGrid) : Finite (Path u v) :=
  Finite.of_equiv _ (pathEquivLatticeQuiver u v).symm

/-- **Paths of the grid are counted by `latticePathCount`.** The number of paths from `u` to `v` is
the number of lattice paths with `v.x - u.x` steps right and `u.y - v.y` steps down, which is `0`
unless both are nonnegative. -/
theorem card_path_eq_latticePathCount (u v : RightDownGrid) :
    Nat.card (Path u v) = latticePathCount ((v.x : ℤ) - u.x) ((u.y : ℤ) - v.y) := by
  rw [Nat.card_congr (pathEquivLatticeQuiver u v), LatticeQuiver.card_path_eq_latticePathCount]
  simp only [toLatticeQuiver_obj_x, toLatticeQuiver_obj_y, sub_neg_eq_add, neg_add_eq_sub]

/-- The weight of a step of the grid: `X j` for a right step at height `j`, and `1` for a down
step. The weight of a path, `Quiver.Path.weight (stepWeight R)`, is the product of the variables
indexed by the heights of its right steps. -/
noncomputable def stepWeight (R : Type*) [CommSemiring R] {u v : RightDownGrid} (_ : u ⟶ v) :
    MvPolynomial ℕ R :=
  if v.x = u.x + 1 then X u.y else 1

section stepWeight

variable (R : Type*) [CommSemiring R]

/-- The weight of a step `u ⟶ v` is `X u.y` if it is a right step, and `1` otherwise. -/
theorem stepWeight_eq_ite {u v : RightDownGrid} (e : u ⟶ v) :
    stepWeight R e = if v.x = u.x + 1 then X u.y else 1 :=
  (rfl)

/-- A right step at height `j` has weight `X j`. -/
@[simp]
theorem stepWeight_right (i j : ℕ) : stepWeight R (right i j) = X j := by
  simp [stepWeight]

/-- A down step has weight `1`. -/
@[simp]
theorem stepWeight_down (i j : ℕ) : stepWeight R (down i j) = 1 := by
  simp [stepWeight]

end stepWeight

/-- The heights of the right steps of a path from `u` to `v`, read from right to left: the `k`-th
is the height of the right step leaving the column `v.x - 1 - k`, read off the east step of the
reflected path. -/
private def rightHeight (p : Path u v) (k : Fin (v.x - u.x)) : Finset.Icc v.y u.y :=
  ⟨(-(toLatticeQuiver.mapPath p).eastHeight ((v.x - 1 - k : ℕ) : ℤ)).toNat, by
    have := (toLatticeQuiver.mapPath p).eastHeight_mem_Icc ((v.x - 1 - k : ℕ) : ℤ)
    simp only [Set.mem_Icc, toLatticeQuiver_obj_y] at this
    rw [Finset.mem_Icc]
    omega⟩

/-- The heights of the right steps, read from right to left, increase weakly. -/
private theorem rightHeight_monotone (p : Path u v) : Monotone (rightHeight p) := fun k k' hkk' ↦ by
  have := Fin.le_iff_val_le_val.1 hkk'
  have := k'.isLt
  have := le_of_path p
  have hmono := (toLatticeQuiver.mapPath p).eastHeight_mono
    (x := ((v.x - 1 - k' : ℕ) : ℤ)) (x' := ((v.x - 1 - k : ℕ) : ℤ)) (by omega) (by simp; omega)
  have hle := (toLatticeQuiver.mapPath p).eastHeight_mem_Icc ((v.x - 1 - k : ℕ) : ℤ)
  simp only [Set.mem_Icc, toLatticeQuiver_obj_y] at hle
  rw [← Subtype.coe_le_coe]
  simp only [rightHeight]
  omega

/-- A path of the grid is determined by the heights of its right steps. -/
private theorem rightHeight_injective : Function.Injective (rightHeight : Path u v → _) :=
  fun p q h ↦ by
  refine mapPath_injective u v (Path.eq_of_eastHeight_eq fun x hux hxv ↦ ?_)
  simp only [toLatticeQuiver_obj_x] at hux hxv
  have hk : v.x - 1 - x.toNat < v.x - u.x := by omega
  have hpq := congrArg (fun f ↦ (f ⟨_, hk⟩ : ℕ)) h
  have hp := (toLatticeQuiver.mapPath p).eastHeight_mem_Icc x
  have hq := (toLatticeQuiver.mapPath q).eastHeight_mem_Icc x
  simp only [rightHeight] at hpq
  rw [show ((v.x - 1 - (v.x - 1 - x.toNat) : ℕ) : ℤ) = x by omega] at hpq
  simp only [Set.mem_Icc, toLatticeQuiver_obj_y] at hp hq
  omega

/-- Every weakly increasing choice of heights between `v.y` and `u.y` is the sequence of heights
of the right steps of a path from `u` to `v`, read from right to left, provided `v` lies weakly
right of and below `u`. -/
private theorem exists_rightHeight_eq (h : u.x ≤ v.x ∧ v.y ≤ u.y)
    (f : Fin (v.x - u.x) → Finset.Icc v.y u.y) (hf : Monotone f) :
    ∃ p : Path u v, rightHeight p = f := by
  -- The heights `f`, extended by `v.y` past `v.x - u.x`.
  let g : ℕ → ℕ := fun k ↦ if hk : k < v.x - u.x then f ⟨k, hk⟩ else v.y
  have hg (k : ℕ) : v.y ≤ g k ∧ g k ≤ u.y := by
    simp only [g]
    split_ifs with hk
    · exact Finset.mem_Icc.1 (f ⟨k, hk⟩).property
    · exact ⟨le_rfl, h.2⟩
  have hmono : MonotoneOn (fun x : ℤ ↦ -(g (v.x - 1 - x.toNat) : ℤ))
      (Set.Ico (toLatticeQuiver.obj u).x (toLatticeQuiver.obj v).x) := fun x hx x' hx' hxx' ↦ by
    simp only [toLatticeQuiver_obj_x, Set.mem_Ico] at hx hx'
    have : g (v.x - 1 - x'.toNat) ≤ g (v.x - 1 - x.toNat) := by
      simp only [g]
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact hf (Fin.mk_le_mk.2 (by omega))
    simp only
    omega
  obtain ⟨q, hq⟩ := Path.exists_eastHeight_eq (by simpa using h.1) (by simpa using h.2) hmono
    (fun x _ ↦ by have := hg (v.x - 1 - x.toNat); simp only [toLatticeQuiver_obj_y]; omega)
    (fun x _ ↦ by have := hg (v.x - 1 - x.toNat); simp only [toLatticeQuiver_obj_y]; omega)
  obtain ⟨p, rfl⟩ := mapPath_surjective u v q
  refine ⟨p, funext fun k ↦ Subtype.ext ?_⟩
  have := k.isLt
  simp only [rightHeight]
  rw [hq _ ⟨by simp only [toLatticeQuiver_obj_x]; omega,
    by simp only [toLatticeQuiver_obj_x]; omega⟩]
  simp only [g, Int.toNat_natCast, neg_neg]
  rw [dite_eq_left (by omega)]
  congr 2
  exact Fin.ext (by dsimp only; omega)

/-- The weight of a path is the product of the variables indexed by the heights of the east steps
of the reflected path, negated. -/
private theorem weight_eq_prod_Ico (R : Type*) [CommSemiring R] (p : Path u v) :
    p.weight (stepWeight R) =
      ∏ x ∈ Finset.Ico u.x v.x, X (-(toLatticeQuiver.mapPath p).eastHeight x).toNat := by
  induction p with
  | nil => simp
  | @cons w v p e ih =>
    have hle := le_of_path p
    have he := e.down
    rw [Path.weight_cons, ih, Prefunctor.mapPath_cons]
    simp only [Path.eastHeight_cons, toLatticeQuiver_obj_x, toLatticeQuiver_obj_y]
    rcases he with ⟨hx, -⟩ | ⟨hx, -⟩
    · rw [stepWeight, ite_eq_left hx, hx, Finset.prod_Ico_succ_top hle.1]
      congr 1
      · refine Finset.prod_congr rfl fun x hxm ↦ ?_
        rw [Finset.mem_Ico] at hxm
        rw [ite_eq_right (by omega)]
      · rw [ite_eq_left (by omega)]
        simp
    · rw [stepWeight, ite_eq_right (by omega), mul_one, hx]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [ite_eq_right (by omega)]

/-- The weight of a path is the product of the variables indexed by the heights of its right
steps. -/
private theorem weight_eq_prod_rightHeight (R : Type*) [CommSemiring R] (p : Path u v) :
    p.weight (stepWeight R) = ∏ k, X (rightHeight p k : ℕ) := by
  have := le_of_path p
  rw [weight_eq_prod_Ico R, Finset.prod_Ico_eq_prod_range, ← Finset.prod_range_reflect,
    Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have := k.isLt
  simp only [rightHeight]
  congr 4
  omega

/-- **The path generating function of the grid.** The paths from `u` to `v` have total weight
`h(v.x - u.x; u.y, v.y)`, the complete homogeneous symmetric polynomial of degree `v.x - u.x` in
`X v.y, …, X u.y` (and `0` when there is no path). -/
theorem finsum_weight_eq_intervalHsymm (R : Type*) [CommSemiring R] (u v : RightDownGrid) :
    ∑ᶠ p : Path u v, p.weight (stepWeight R) = intervalHsymm R ((v.x : ℤ) - u.x) u.y v.y := by
  by_cases h : u.x ≤ v.x ∧ v.y ≤ u.y
  · classical
    have := Fintype.ofFinite (Path u v)
    rw [show (v.x : ℤ) - u.x = (v.x - u.x : ℕ) by omega,
      intervalHsymm_natCast_eq_sum_monotone R _ h.2, finsum_eq_sum_of_fintype]
    refine Finset.sum_bij (fun p _ ↦ rightHeight p)
      (fun p _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, rightHeight_monotone p⟩)
      (fun p _ q _ hpq ↦ rightHeight_injective hpq) (fun f hf ↦ ?_)
      (fun p _ ↦ weight_eq_prod_rightHeight R p)
    obtain ⟨p, hp⟩ := exists_rightHeight_eq h f (Finset.mem_filter.1 hf).2
    exact ⟨p, Finset.mem_univ _, hp⟩
  · have : IsEmpty (Path u v) := ⟨fun p ↦ h (le_of_path p)⟩
    rw [finsum_of_isEmpty]
    rcases not_and_or.1 h with h | h
    · exact (intervalHsymm_of_neg R (by omega) _ _).symm
    · exact (intervalHsymm_of_lt R _ (by omega)).symm

end RightDownGrid

end TauCeti
