/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.LatticePath.Quiver
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Interval
import TauCeti.Combinatorics.Quiver.CyclicLabeling
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Lattice paths with right and down steps

`TauCeti.RightDownGrid` is the quiver on the points of `ℕ × ℕ` whose arrows are the unit steps right
`(i, j) ⟶ (i + 1, j)` and down `(i, j + 1) ⟶ (i, j)`. Its paths are the lattice paths of Stanley's
treatment of nonintersecting lattice paths and determinants.

The reflection `(x, y) ↦ (x, -y)` turns right steps into east steps and down steps into north steps:
it is a map of quivers `TauCeti.RightDownGrid.toLatticeQuiver` to the north-east lattice quiver, and
it induces a bijection on the paths between two given points
(`TauCeti.RightDownGrid.pathEquiv`). So the paths of the grid are the north-east lattice paths
between the reflected endpoints, with the reflected vertices
(`TauCeti.RightDownGrid.latticePathEquiv`,
`TauCeti.RightDownGrid.mem_vertices_iff_exists_latticePathEquiv_vertex`). In particular there are
finitely many paths from `u` to `v`, and their number is a binomial coefficient
(`TauCeti.RightDownGrid.card_path`). A path from `u` to `v` exists exactly when `v` is weakly to the
right of and below `u` (`TauCeti.RightDownGrid.nonempty_path_iff`), and its length is the difference
of the levels `x - y` of its endpoints (`TauCeti.RightDownGrid.level_eq_add_length`). A path that
starts weakly left of and below another and ends weakly right of and above it meets it
(`TauCeti.RightDownGrid.exists_mem_vertices_of_crossing`), by the crossing step for lattice paths.

Give a right step at height `j` the weight `x_j` and a down step the weight `1`
(`TauCeti.RightDownGrid.stepWeight`). The weight of a path is then the product of the `x_k` over the
heights `k` of its right steps, and the paths from `(b, c)` to `(a, d)` have total weight
`h(a - b; c, d)` (`TauCeti.RightDownGrid.finsum_path_weight`). For `b ≤ a` and `d ≤ c` this
polynomial `TauCeti.intervalHsymm` is the complete homogeneous polynomial of degree `a - b` in
`x_d, …, x_c`. Otherwise there are no paths and it is `0`, also for `a = b` and `c < d`, where the
complete homogeneous polynomial of degree `0` in no variables would be `1`. Sorting the paths by
their last step gives the recursion of `h(m; c, d)` in its lowest variable.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Section 2.7,
  (2.35)–(2.36).
* C. Krattenthaler, *Lattice path enumeration*, in *Handbook of Enumerative Combinatorics*, CRC
  Press (2015), §10.13.
* The path generating function and the recursion on the last step that proves it follow
  `EnumerativeCombinatorics/LatticePath/RightDownPath.lean`
  (`EnumerativeCombinatorics.rightDownPaths_finite_and_finsum`) of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, copyright (c) 2026 Colin Defant),
  where a path is a sequence of points.
* The crossing lemma is `EnumerativeCombinatorics.exists_vertex_eq_of_cross` in
  `EnumerativeCombinatorics/LatticePath/CrossingPaths.lean` of the same repository and commit, there
  for paths that start at a common height and end at height `0`. It is deduced here from the
  crossing lemma for north-east lattice paths.
-/

public section

namespace TauCeti

open _root_.Quiver

/-- A point of `ℕ × ℕ`, a vertex of the grid with right and down steps. It is a structure of its
own, so that no other quiver structure on `ℕ × ℕ` interferes. -/
@[ext] structure RightDownGrid where
  /-- The horizontal coordinate. -/
  x : ℕ
  /-- The height. -/
  y : ℕ
  deriving DecidableEq

namespace RightDownGrid

/-- The unit steps of the grid: right, `(i, j) ⟶ (i + 1, j)`, and down, `(i, j + 1) ⟶ (i, j)`. -/
inductive Step : RightDownGrid → RightDownGrid → Type
  /-- The step right from `(i, j)`. -/
  | right (i j : ℕ) : Step ⟨i, j⟩ ⟨i + 1, j⟩
  /-- The step down to `(i, j)`. -/
  | down (i j : ℕ) : Step ⟨i, j + 1⟩ ⟨i, j⟩

/-- The arrows of the grid are the unit steps right and down. -/
instance : Quiver RightDownGrid := ⟨Step⟩

/-- There is an arrow `u ⟶ v` exactly when `v` is the right or the lower neighbour of `u`. -/
@[simp]
theorem nonempty_hom_iff (u v : RightDownGrid) :
    Nonempty (u ⟶ v) ↔ v.x = u.x + 1 ∧ v.y = u.y ∨ v.x = u.x ∧ u.y = v.y + 1 := by
  obtain ⟨i, j⟩ := u
  obtain ⟨i', j'⟩ := v
  constructor
  · rintro ⟨_ | _⟩ <;> simp
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> dsimp only at h h' <;> subst h h'
    · exact ⟨.right _ _⟩
    · exact ⟨.down _ _⟩

/-- The reflection `(x, y) ↦ (x, -y)` of the grid into `ℤ × ℤ`, which turns right and down steps
into east and north steps. -/
def reflect (u : RightDownGrid) : ℤ × ℤ := (u.x, -u.y)

/-- The reflection of `(x, y)` is `(x, -y)`. -/
theorem reflect_def (u : RightDownGrid) : u.reflect = ((u.x : ℤ), -(u.y : ℤ)) := (rfl)

/-- The reflection keeps the horizontal coordinate. -/
@[simp]
theorem reflect_fst (u : RightDownGrid) : u.reflect.1 = u.x := (rfl)

/-- The reflection negates the height. -/
@[simp]
theorem reflect_snd (u : RightDownGrid) : u.reflect.2 = -u.y := (rfl)

/-- Distinct points have distinct reflections. -/
theorem reflect_injective : Function.Injective reflect := fun u v h ↦ by
  simp only [reflect_def, Prod.mk.injEq] at h
  exact RightDownGrid.ext (by omega) (by omega)

/-- The level `x - y` of a point, the sum of the coordinates of its reflection. Every step raises
it by one (see `TauCeti.RightDownGrid.level_eq_add_length`). -/
def level (u : RightDownGrid) : ℤ := u.x - u.y

/-- The level of `(x, y)` is `x - y`. -/
theorem level_def (u : RightDownGrid) : u.level = (u.x : ℤ) - u.y := (rfl)

/-- The reflection `(x, y) ↦ (x, -y)` as a map of quivers, from the grid of right and down steps to
the north-east lattice quiver. -/
def toLatticeQuiver : RightDownGrid ⥤q LatticeQuiver where
  obj u := ⟨u.x, -u.y⟩
  map
    | .right _ _ => ⟨by dsimp only; omega⟩
    | .down _ _ => ⟨by dsimp only; omega⟩

/-- `toLatticeQuiver` sends the point `(x, y)` to `(x, -y)`. -/
@[simp]
theorem toLatticeQuiver_obj (u : RightDownGrid) : toLatticeQuiver.obj u = ⟨u.x, -u.y⟩ := (rfl)

/-- As points of `ℤ × ℤ`, the images under `toLatticeQuiver` are the reflected points. -/
theorem equivProd_toLatticeQuiver_obj (u : RightDownGrid) :
    LatticeQuiver.equivProd (toLatticeQuiver.obj u) = u.reflect := by
  rw [LatticeQuiver.equivProd_apply, toLatticeQuiver_obj, reflect_def]

/-- The level of a point is the sum of the coordinates of its image in the lattice quiver. -/
theorem level_eq_toLatticeQuiver_obj_x_add_y (u : RightDownGrid) :
    u.level = (toLatticeQuiver.obj u).x + (toLatticeQuiver.obj u).y := by
  simp [level_def, sub_eq_add_neg]

/-- `toLatticeQuiver` is injective on points. -/
theorem toLatticeQuiver_obj_injective : Function.Injective toLatticeQuiver.obj := fun u v h ↦
  reflect_injective (by rw [← equivProd_toLatticeQuiver_obj, h, equivProd_toLatticeQuiver_obj])

/-- There is at most one arrow between two points. -/
instance (u v : RightDownGrid) : Subsingleton (u ⟶ v) :=
  ⟨fun e f ↦ by cases e <;> cases f <;> rfl⟩

variable {u v : RightDownGrid}

/-- The length of a path is the difference of the levels of its endpoints. -/
theorem level_eq_add_length (p : Path u v) : v.level = u.level + p.length :=
  p.eq_add_length_of_forall_arrow (c := level) fun _ _ e ↦ by
    have := (nonempty_hom_iff _ _).1 ⟨e⟩
    simp only [level_def]
    omega

/-- Every path of the lattice quiver between two reflected points is the reflection of a path of the
grid: since `x` increases and `y` increases along it, its vertices stay in the quadrant `0 ≤ x`,
`y ≤ 0` of the reflected points. The end `w` is a variable to allow induction on the path. -/
private theorem exists_mapPath_toLatticeQuiver_eq {w : LatticeQuiver}
    (q : Path (toLatticeQuiver.obj u) w) (hw : w = toLatticeQuiver.obj v) :
    ∃ p : Path u v, toLatticeQuiver.mapPath p = q.cast rfl hw := by
  induction q generalizing v with
  | nil =>
    obtain rfl := toLatticeQuiver_obj_injective hw
    exact ⟨.nil, rfl⟩
  | @cons a b q e ih =>
    subst hw
    have hle := LatticeQuiver.le_of_path q
    have he := (LatticeQuiver.nonempty_hom_iff _ _).1 ⟨e⟩
    simp only [toLatticeQuiver_obj] at hle he
    -- The last arrow starts at the reflection of a point `c` of the grid.
    obtain ⟨c, rfl⟩ : ∃ c, a = toLatticeQuiver.obj c :=
      ⟨⟨a.x.toNat, (-a.y).toNat⟩, LatticeQuiver.ext (by simp; omega) (by simp; omega)⟩
    obtain ⟨p, hp⟩ := ih rfl
    simp only [toLatticeQuiver_obj] at he
    obtain ⟨f⟩ : Nonempty (c ⟶ v) := (nonempty_hom_iff c v).2 (by omega)
    refine ⟨p.cons f, ?_⟩
    rw [Prefunctor.mapPath_cons, hp, Path.cast_rfl_rfl, Path.cast_rfl_rfl,
      Subsingleton.elim (toLatticeQuiver.map f) e]

/-- **The reflection on paths.** Reflecting every step is a bijection from the paths of the grid
from `u` to `v` to the paths of the north-east lattice quiver between the reflected points. -/
noncomputable def pathEquiv (u v : RightDownGrid) :
    Path u v ≃ Path (toLatticeQuiver.obj u) (toLatticeQuiver.obj v) :=
  Equiv.ofBijective toLatticeQuiver.mapPath
    ⟨toLatticeQuiver.mapPath_injective toLatticeQuiver_obj_injective,
      fun q ↦ exists_mapPath_toLatticeQuiver_eq q rfl⟩

/-- The bijection `pathEquiv` reflects every step of a path. -/
@[simp]
theorem pathEquiv_apply (u v : RightDownGrid) (p : Path u v) :
    pathEquiv u v p = toLatticeQuiver.mapPath p := (rfl)

/-- **Paths with right and down steps are north-east lattice paths.** The paths from `u` to `v` are
in bijection with the lattice paths, with vertices indexed by their level, that start at the
reflection of `u` and finish at the reflection of `v`. -/
noncomputable def latticePathEquiv (u v : RightDownGrid) :
    Path u v ≃ {p : LatticePath u.level v.level // p.start = u.reflect ∧ p.finish = v.reflect} :=
  ((pathEquiv u v).trans (LatticeQuiver.latticePathEquiv _ _
    (level_eq_toLatticeQuiver_obj_x_add_y u).symm
    (level_eq_toLatticeQuiver_obj_x_add_y v).symm)).trans
      (Equiv.subtypeEquivRight fun p ↦ by simp only [equivProd_toLatticeQuiver_obj])

/-- The vertices of the lattice path corresponding to `p` are the reflections of the vertices
of `p`. -/
theorem mem_vertices_iff_exists_latticePathEquiv_vertex (u v : RightDownGrid) (p : Path u v)
    {z : RightDownGrid} :
    z ∈ p.vertices ↔ ∃ i, (latticePathEquiv u v p).val.vertex i = z.reflect := by
  rw [← toLatticeQuiver.mem_vertices_mapPath_iff toLatticeQuiver_obj_injective,
    ← pathEquiv_apply, ← equivProd_toLatticeQuiver_obj z]
  simp only [latticePathEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
  exact LatticeQuiver.mem_vertices_iff_exists_latticePathEquiv_vertex _ _ _ _ _

/-- There are only finitely many paths between two points. -/
instance (u v : RightDownGrid) : Finite (Path u v) := .of_equiv _ (pathEquiv u v).symm

/-- At most one path joins a point to itself: the trivial one. -/
instance (u : RightDownGrid) : Subsingleton (Path u u) := (pathEquiv u u).subsingleton

/-- There is a path from `u` to `v` exactly when `v` is weakly to the right of and below `u`. -/
@[simp]
theorem nonempty_path_iff : Nonempty (Path u v) ↔ u.x ≤ v.x ∧ v.y ≤ u.y := by
  rw [(pathEquiv u v).nonempty_congr, LatticeQuiver.nonempty_path_iff]
  simp only [toLatticeQuiver_obj, neg_le_neg_iff, Nat.cast_le]

/-- Along a path the horizontal coordinate increases weakly and the height decreases weakly. -/
theorem le_of_path (p : Path u v) : u.x ≤ v.x ∧ v.y ≤ u.y :=
  nonempty_path_iff.1 ⟨p⟩

/-- **The number of paths with right and down steps** from `u` to `v` is the number of lattice paths
with `v.x - u.x` east and `u.y - v.y` north steps, which is `0` unless both are nonnegative. -/
theorem card_path (u v : RightDownGrid) :
    Nat.card (Path u v) = latticePathCount ((v.x : ℤ) - u.x) ((u.y : ℤ) - v.y) := by
  rw [Nat.card_congr (pathEquiv u v), LatticeQuiver.card_path_eq_latticePathCount]
  simp only [toLatticeQuiver_obj, neg_sub_neg]

/-- **Crossing paths meet.** A path `p` that starts weakly left of and below the start of a path
`q` and ends weakly right of and above the end of `q` shares a vertex with `q`. -/
theorem exists_mem_vertices_of_crossing {u' v' : RightDownGrid} (p : Path u v) (q : Path u' v')
    (hstartX : u.x ≤ u'.x) (hstartY : u.y ≤ u'.y) (hfinishX : v'.x ≤ v.x)
    (hfinishY : v'.y ≤ v.y) : ∃ z ∈ p.vertices, z ∈ q.vertices := by
  -- Under the reflection, `q` starts weakly south-east of `p` and ends weakly north-west of it.
  obtain ⟨w, hwq, hwp⟩ := LatticeQuiver.exists_mem_vertices_of_crossing
    (toLatticeQuiver.mapPath q) (toLatticeQuiver.mapPath p) (by simpa using hstartX)
    (by simpa using hstartY) (by simpa using hfinishX) (by simpa using hfinishY)
  rw [Prefunctor.vertices_mapPath, List.mem_map] at hwq hwp
  obtain ⟨z, hzp, rfl⟩ := hwp
  obtain ⟨z', hzq, hz⟩ := hwq
  exact ⟨z, hzp, toLatticeQuiver_obj_injective hz ▸ hzq⟩

section Weight

variable (R : Type*) [CommSemiring R]

/-- The step weights: the variable `X j` for a right step at height `j`, and `1` for a down step. -/
noncomputable def stepWeight : ∀ {u v : RightDownGrid}, (u ⟶ v) → MvPolynomial ℕ R
  | _, _, .right _ j => MvPolynomial.X j
  | _, _, .down _ _ => 1

/-- A right step at height `j` has weight `X j`. -/
@[simp]
theorem stepWeight_right (i j : ℕ) : stepWeight R (Step.right i j) = MvPolynomial.X j := (rfl)

/-- A down step has weight `1`. -/
@[simp]
theorem stepWeight_down (i j : ℕ) : stepWeight R (Step.down i j) = 1 := (rfl)

/-- The weight of a step `u ⟶ v` is `X u.y` if it is a right step, and `1` otherwise. -/
theorem stepWeight_eq_ite (e : u ⟶ v) :
    stepWeight R e = if v.x = u.x + 1 then MvPolynomial.X u.y else 1 := by
  cases e <;> simp

/-- The arrow weights of the north-east lattice quiver that reflect to `stepWeight`: an east step at
height `-j` has weight `X j`, and a north step has weight `1`. -/
private noncomputable def eastWeight {a b : LatticeQuiver} (_ : a ⟶ b) : MvPolynomial ℕ R :=
  if a.x < b.x then MvPolynomial.X (-a.y).toNat else 1

private theorem eastWeight_map (e : u ⟶ v) :
    eastWeight R (toLatticeQuiver.map e) = stepWeight R e := by
  cases e <;> simp [eastWeight]

/-- The reflected form of `finsum_path_weight`, by induction on the last step. -/
private theorem finsum_weight_eastWeight (u v : LatticeQuiver) (hu : u.y ≤ 0) (hv : v.y ≤ 0) :
    ∑ᶠ p : Path u v, p.weight (eastWeight R) =
      intervalHsymm R (v.x - u.x) (-u.y).toNat (-v.y).toNat := by
  by_cases h : u.x ≤ v.x ∧ u.y ≤ v.y
  swap
  · have := LatticeQuiver.isEmpty_path (u := u) (v := v) (by omega)
    rw [finsum_of_isEmpty]
    rcases not_and_or.1 h with h | h
    · rw [intervalHsymm_of_neg (by omega)]
    · rw [intervalHsymm_of_lt _ (by omega)]
  rw [intervalHsymm_eq_ite_add]
  by_cases huv : u = v
  · subst huv
    rw [finsum_eq_single _ .nil fun p hp ↦ absurd (Subsingleton.elim p _) hp]
    simp
  · have huv' : ¬(u.x = v.x ∧ u.y = v.y) := fun h' ↦ huv (LatticeQuiver.ext h'.1 h'.2)
    have he : (⟨v.x - 1, v.y⟩ : LatticeQuiver) ⟶ v := ⟨by dsimp only; omega⟩
    have hn : (⟨v.x, v.y - 1⟩ : LatticeQuiver) ⟶ v := ⟨by dsimp only; omega⟩
    rw [LatticeQuiver.finsum_weight_eq_add _ huv he hn,
      finsum_weight_eastWeight u ⟨v.x - 1, v.y⟩ hu hv,
      finsum_weight_eastWeight u ⟨v.x, v.y - 1⟩ hu (by dsimp only; omega),
      ite_eq_right (by omega), zero_add, mul_comm]
    simp only [eastWeight, sub_lt_self_iff, zero_lt_one, ite_true, lt_irrefl, ite_false, mul_one]
    rw [sub_right_comm, show (-(v.y - 1)).toNat = (-v.y).toNat + 1 by omega]
termination_by (v.x - u.x + (v.y - u.y)).toNat
decreasing_by all_goals omega

/-- **The path generating function** (Stanley, (2.36)). Weight a right step at height `j` by `x_j`
and a down step by `1`. The paths from `u` to `v` have total weight `h(v.x - u.x; u.y, v.y)`. For
`u.x ≤ v.x` and `v.y ≤ u.y` this is the complete homogeneous polynomial of degree `v.x - u.x` in the
variables `x_j` for `v.y ≤ j ≤ u.y`. Otherwise there are no paths and it is `0`. -/
@[simp]
theorem finsum_path_weight (u v : RightDownGrid) :
    ∑ᶠ p : Path u v, p.weight (stepWeight R) =
      intervalHsymm R ((v.x : ℤ) - u.x) u.y v.y := by
  have h := finsum_weight_eastWeight R (toLatticeQuiver.obj u) (toLatticeQuiver.obj v)
    (by simp) (by simp)
  rw [← finsum_comp_equiv (pathEquiv u v)] at h
  simpa only [pathEquiv_apply, Prefunctor.weight_mapPath, eastWeight_map, toLatticeQuiver_obj,
    neg_neg, Int.toNat_natCast] using h

end Weight

end RightDownGrid

end TauCeti
