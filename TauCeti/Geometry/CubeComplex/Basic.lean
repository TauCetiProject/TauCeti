/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.InformationTheory.Hamming
public import TauCeti.Data.Setoid.Pair
import TauCeti.Analysis.InnerProductSpace.Projection.Box

/-!
# Cube complexes

A *cube complex* is a family of unit cubes `[0,1]^k`, of any dimensions and indexed by any type,
glued along isometries of faces. Following the convention of Bridson and Haefliger for
polyhedral complexes, the gluing is an equivalence relation on the disjoint union of the cubes such
that the quotient map is injective on the relative interior of every face, and such that two
identified points of relative interiors of faces are matched by an isometry of the faces along which
all points are identified. Two different faces of one cube may be glued to each other, as in
`TauCeti.CubeComplex.loop`, whereas gluing a face to itself by a nontrivial isometry is excluded.

The space of a cube complex carries the weak topology, the quotient topology of its cubes.

## Main definitions

* `TauCeti.CubeComplex.unitCube k`: the unit cube `[0,1]^k` in `EuclideanSpace ℝ (Fin k)`.
* `TauCeti.CubeComplex.cubeFace f`, `TauCeti.CubeComplex.cubeFaceInterior f`: the face of the cube
  with the coordinates prescribed by `f : Fin k → Option Bool`, and its relative interior.
* `TauCeti.CubeComplex.cubeCarrier x`: the face of the cube whose relative interior contains `x`.
* `TauCeti.CubeComplex`: cube complexes, with their space `TauCeti.CubeComplex.Space`, the quotient
  map `TauCeti.CubeComplex.proj`, the dimension `TauCeti.CubeComplex.dimension` and the vertices
  `TauCeti.CubeComplex.IsVertex`.
* `TauCeti.CubeComplex.disjointCubes`: the disjoint union of a family of cubes.
* `TauCeti.CubeComplex.loop`: one edge with its two ends glued.

## Main statements

* `TauCeti.CubeComplex.mem_cubeFaceInterior_iff`: the relative interiors of the faces partition the
  cube.
* `TauCeti.CubeComplex.dist_sq_le_card_of_mem_cubeFace`,
  `TauCeti.CubeComplex.exists_cubeVertex_mem_cubeFace_dist_sq_eq_card`: the largest squared distance
  of two points of a face is the number of its free coordinates.
* `TauCeti.CubeComplex.isVertex_proj_iff`: a point of a cube maps to a vertex of the complex exactly
  when it is a vertex of the cube.
* `TauCeti.CubeComplex.isVertex_proj_iff_forall`: a point of a cube maps to a vertex of the complex
  exactly when all its coordinates are `0` or `1`.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer (1999),
  Definitions I.7.32 and I.7.37.
* F. Haglund, D. T. Wise, *Special cube complexes*, Geom. Funct. Anal. 17 (2008), Definition 2.1.
-/

public section

noncomputable section

open Set Topology

universe u

namespace TauCeti

namespace CubeComplex

variable {k : ℕ}

/-! ### Cubes and their faces -/

/-- The closed unit cube `[0,1]^k` in `EuclideanSpace ℝ (Fin k)`. -/
def unitCube (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  WithLp.ofLp ⁻¹' Icc (0 : Fin k → ℝ) 1

@[simp]
theorem mem_unitCube {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ unitCube k ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 := by
  simp [unitCube, Pi.le_def, forall_and]

theorem convex_unitCube (k : ℕ) : Convex ℝ (unitCube k) :=
  convex_preimage_ofLp_Icc 0 1

/-- The coordinates of a point of the unit cube lie in `[0,1]`. -/
theorem coord_mem_Icc (x : unitCube k) (i : Fin k) : x.val i ∈ Icc (0 : ℝ) 1 :=
  mem_unitCube.1 x.property i

/-- The face of the unit cube `[0,1]^k` cut out by `f`: a coordinate `i` with `f i = some b` is
fixed, at `1` when `b` is `true` and at `0` when it is `false`, and a coordinate with `f i = none`
is free. -/
def cubeFace (f : Fin k → Option Bool) : Set (unitCube k) :=
  {x | ∀ i b, f i = some b → x.val i = if b then 1 else 0}

/-- The relative interior of the face `cubeFace f`: its points whose free coordinates lie in the
open interval `(0,1)`. -/
def cubeFaceInterior (f : Fin k → Option Bool) : Set (unitCube k) :=
  {x | x ∈ cubeFace f ∧ ∀ i, f i = none → x.val i ∈ Ioo (0 : ℝ) 1}

/-- The face of the unit cube whose relative interior contains `x`: the coordinates of `x` equal to
`0` or `1` are fixed, and the others are free. -/
def cubeCarrier (x : unitCube k) : Fin k → Option Bool :=
  fun i ↦ if x.val i = 0 then some false else if x.val i = 1 then some true else none

/-- The vertex of the unit cube with coordinates `1` where `v` is `true` and `0` elsewhere. -/
def cubeVertex (v : Fin k → Bool) : unitCube k :=
  ⟨WithLp.toLp 2 fun i ↦ if v i then 1 else 0, mem_unitCube.2 fun i ↦ by
    cases h : v i <;> simp [h]⟩

theorem cubeCarrier_apply (x : unitCube k) (i : Fin k) :
    cubeCarrier x i = if x.val i = 0 then some false else if x.val i = 1 then some true else none :=
  (rfl)

theorem mem_cubeFace {f : Fin k → Option Bool} {x : unitCube k} :
    x ∈ cubeFace f ↔ ∀ i b, f i = some b → x.val i = if b then 1 else 0 := Iff.rfl

theorem mem_cubeFaceInterior {f : Fin k → Option Bool} {x : unitCube k} :
    x ∈ cubeFaceInterior f ↔ x ∈ cubeFace f ∧ ∀ i, f i = none → x.val i ∈ Ioo (0 : ℝ) 1 := Iff.rfl

theorem cubeFaceInterior_subset_cubeFace (f : Fin k → Option Bool) :
    cubeFaceInterior f ⊆ cubeFace f := fun _ hx ↦ hx.1

@[simp]
theorem cubeVertex_apply (v : Fin k → Bool) (i : Fin k) :
    (cubeVertex v).val i = if v i then 1 else 0 := (rfl)

theorem cubeVertex_injective : Function.Injective (cubeVertex (k := k)) := fun v w h ↦ by
  funext i
  have hi := congrArg (fun x ↦ x.val i) h
  cases hv : v i <;> cases hw : w i <;> simp [hv, hw] at hi ⊢

@[simp]
theorem cubeVertex_inj {v w : Fin k → Bool} : cubeVertex v = cubeVertex w ↔ v = w :=
  cubeVertex_injective.eq_iff

/-- A point of the cube is a vertex exactly when all its coordinates are `0` or `1`. -/
theorem exists_cubeVertex_eq_iff {x : unitCube k} :
    (∃ v, cubeVertex v = x) ↔ ∀ i, x.val i = 0 ∨ x.val i = 1 := by
  refine ⟨?_, fun h ↦ ⟨fun i ↦ decide (x.val i = 1), Subtype.ext <| PiLp.ext fun i ↦ ?_⟩⟩
  · rintro ⟨v, rfl⟩ i
    cases hv : v i <;> simp [hv]
  · rcases h i with hi | hi <;> simp [hi]

/-- The square of the Euclidean distance of two vertices of a cube is the number of coordinates in
which they differ. -/
theorem dist_sq_cubeVertex (v w : Fin k → Bool) :
    dist (cubeVertex v) (cubeVertex w) ^ 2 = hammingDist v w := by
  have h (l : Fin k) : dist ((cubeVertex v).val l) ((cubeVertex w).val l) ^ 2 =
      if v l ≠ w l then 1 else 0 := by
    cases hv : v l <;> cases hw : w l <;> simp [hv, hw]
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Finset.sum_congr rfl fun l _ ↦ h l,
    Finset.sum_boole, hammingDist]

/-- The distances from a point `z` of the cube to the two ends of an edge, a vertex `v` and the
vertex that differs from `v` in the coordinate `l` only, determine the coordinate `l` of `z`. -/
theorem dist_sq_cubeVertex_update_not (z : unitCube k) (v : Fin k → Bool) (l : Fin k) :
    dist z (cubeVertex (Function.update v l !v l)) ^ 2 =
      dist z (cubeVertex v) ^ 2 + 1 - 2 * if v l then 1 - z.val l else z.val l := by
  simp only [Subtype.dist_eq, EuclideanSpace.dist_sq_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    ← Finset.add_sum_erase (a := l) _ (fun i ↦ dist (z.val i) ((cubeVertex v).val i) ^ 2)
      (Finset.mem_univ l),
    Finset.sum_congr rfl fun i hi ↦ by
      rw [cubeVertex_apply, Function.update_of_ne (Finset.ne_of_mem_erase hi), ← cubeVertex_apply]]
  cases hv : v l <;> simp [hv, Real.dist_eq, sq_abs] <;> ring

/-- The relative interiors of the faces partition the cube: `x` lies in the relative interior of
`cubeFace f` exactly when `f` is the carrier of `x`. -/
@[simp]
theorem mem_cubeFaceInterior_iff {f : Fin k → Option Bool} {x : unitCube k} :
    x ∈ cubeFaceInterior f ↔ cubeCarrier x = f := by
  rw [mem_cubeFaceInterior, mem_cubeFace, ← forall_and, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hx := coord_mem_Icc x i
  rcases _ : f i with - | - | -
  all_goals
    simp only [cubeCarrier]
    grind

/-- A vertex of the cube lies in a face exactly when it has the fixed coordinates of the face. -/
theorem cubeVertex_mem_cubeFace {f : Fin k → Option Bool} {v : Fin k → Bool} :
    cubeVertex v ∈ cubeFace f ↔ ∀ i b, f i = some b → v i = b := by
  refine forall₃_congr fun i b _ ↦ ?_
  cases h : v i <;> cases b <;> simp [h]

/-- Replacing the fixed coordinates of a face in a vertex `v` of the cube gives a vertex of the
face. -/
theorem cubeVertex_getD_mem_cubeFace (f : Fin k → Option Bool) (v : Fin k → Bool) :
    cubeVertex (fun i ↦ (f i).getD (v i)) ∈ cubeFace f :=
  cubeVertex_mem_cubeFace.2 fun i b h ↦ by simp [h]

/-- Changing a free coordinate of a vertex of a face gives a vertex of the face. -/
theorem cubeVertex_update_mem_cubeFace {f : Fin k → Option Bool} {v : Fin k → Bool}
    (hv : cubeVertex v ∈ cubeFace f) {l : Fin k} (hl : f l = none) (b : Bool) :
    cubeVertex (Function.update v l b) ∈ cubeFace f :=
  cubeVertex_mem_cubeFace.2 fun i c hi ↦ by
    rw [Function.update_of_ne (by rintro rfl; simp [hl] at hi)]
    exact cubeVertex_mem_cubeFace.1 hv i c hi

/-- On a face, each coordinate contributes at most `1` to the square of a distance, and only the
free coordinates contribute. -/
private theorem dist_coord_sq_le {f : Fin k → Option Bool} {a b : unitCube k}
    (ha : a ∈ cubeFace f) (hb : b ∈ cubeFace f) (l : Fin k) :
    dist (a.val l) (b.val l) ^ 2 ≤ if f l = none then 1 else 0 := by
  rcases hl : f l with - | c
  · have h := Real.dist_le_of_mem_Icc_01 (coord_mem_Icc a l) (coord_mem_Icc b l)
    rw [ite_eq_left rfl]
    exact pow_le_one₀ dist_nonneg h
  · simp [mem_cubeFace.1 ha l c hl, mem_cubeFace.1 hb l c hl]

/-- The square of the Euclidean distance of two points of a face is at most the dimension of the
face, its number of free coordinates. -/
theorem dist_sq_le_card_of_mem_cubeFace {f : Fin k → Option Bool} {a b : unitCube k}
    (ha : a ∈ cubeFace f) (hb : b ∈ cubeFace f) :
    dist a b ^ 2 ≤ Fintype.card {l // f l = none} := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fintype.card_subtype, ← Finset.sum_boole]
  exact Finset.sum_le_sum fun l _ ↦ dist_coord_sq_le ha hb l

/-- If the square of the Euclidean distance of two points of a face is the dimension of the face,
the largest possible value by `TauCeti.CubeComplex.dist_sq_le_card_of_mem_cubeFace`, then the first
point is a vertex. -/
theorem exists_cubeVertex_eq_of_dist_sq_eq_card {f : Fin k → Option Bool} {a b : unitCube k}
    (ha : a ∈ cubeFace f) (hb : b ∈ cubeFace f)
    (hab : dist a b ^ 2 = Fintype.card {l // f l = none}) :
    ∃ v, cubeVertex v = a := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fintype.card_subtype, ← Finset.sum_boole,
    Finset.sum_eq_sum_iff_of_le fun l _ ↦ dist_coord_sq_le ha hb l] at hab
  refine exists_cubeVertex_eq_iff.2 fun l ↦ ?_
  rcases hl : f l with - | c
  · have h := hab l (Finset.mem_univ l)
    have ha := coord_mem_Icc a l
    have hb := coord_mem_Icc b l
    rw [ite_eq_left hl, pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero, Real.dist_eq] at h
    obtain ⟨ha₀, ha₁⟩ := ha
    obtain ⟨hb₀, hb₁⟩ := hb
    rcases abs_cases (a.val l - b.val l) with h' | h'
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  · cases c <;> simp [mem_cubeFace.1 ha l _ hl]

/-- For every vertex of a face there is a vertex of the face such that the square of their Euclidean
distance is the dimension of the face. So the bound
`TauCeti.CubeComplex.dist_sq_le_card_of_mem_cubeFace` is attained. -/
theorem exists_cubeVertex_mem_cubeFace_dist_sq_eq_card {f : Fin k → Option Bool}
    {v : Fin k → Bool} (hv : cubeVertex v ∈ cubeFace f) :
    ∃ w, cubeVertex w ∈ cubeFace f ∧
      dist (cubeVertex v) (cubeVertex w) ^ 2 = Fintype.card {l // f l = none} := by
  refine ⟨fun l ↦ (f l).getD !v l, cubeVertex_getD_mem_cubeFace f _, ?_⟩
  rw [dist_sq_cubeVertex, hammingDist, Fintype.card_subtype]
  congr 2
  ext l
  rcases hl : f l with - | c
  · simp [hl]
  · simp [hl, cubeVertex_mem_cubeFace.1 hv l c hl]

@[simp]
theorem cubeFace_none : cubeFace (fun _ : Fin k ↦ none) = univ := by
  simp [eq_univ_iff_forall, mem_cubeFace]

/-- The faces with no free coordinate are the vertices. -/
@[simp]
theorem cubeFace_some (v : Fin k → Bool) : cubeFace (fun i ↦ some (v i)) = {cubeVertex v} := by
  ext x
  simp [mem_cubeFace, Subtype.ext_iff, PiLp.ext_iff]

/-- The relative interior of a vertex is the vertex. -/
@[simp]
theorem cubeFaceInterior_some (v : Fin k → Bool) :
    cubeFaceInterior (fun i ↦ some (v i)) = {cubeVertex v} := by
  rw [← cubeFace_some]
  exact (cubeFaceInterior_subset_cubeFace _).antisymm fun x hx ↦ ⟨hx, by simp⟩

/-- A point of the cube is a vertex exactly when its carrier has no free coordinate. -/
theorem cubeCarrier_eq_some_iff {x : unitCube k} {v : Fin k → Bool} :
    cubeCarrier x = (fun i ↦ some (v i)) ↔ x = cubeVertex v := by
  rw [← mem_cubeFaceInterior_iff, cubeFaceInterior_some, mem_singleton_iff]

@[simp]
theorem cubeCarrier_cubeVertex (v : Fin k → Bool) :
    cubeCarrier (cubeVertex v) = fun i ↦ some (v i) := cubeCarrier_eq_some_iff.2 rfl

/-- A face of the cube is a single point exactly when it has no free coordinate. -/
theorem subsingleton_cubeFace_iff {f : Fin k → Option Bool} :
    (cubeFace f).Subsingleton ↔ ∃ v : Fin k → Bool, f = fun i ↦ some (v i) := by
  refine ⟨fun h ↦ ⟨fun i ↦ (f i).getD false, funext fun i ↦ ?_⟩, ?_⟩
  · have hi := congrArg (fun x ↦ x.val i)
      (h (cubeVertex_getD_mem_cubeFace f fun _ ↦ false)
        (cubeVertex_getD_mem_cubeFace f fun _ ↦ true))
    rcases hf : f i with - | b <;> simp_all
  · rintro ⟨v, rfl⟩
    simp

end CubeComplex

/-! ### Cube complexes -/

open CubeComplex in
/-- A cube complex: unit cubes `[0,1]^(dim i)` indexed by a type `Index`, with no bound on their
number or dimensions, and an equivalence relation `rel` on the disjoint union of the cubes such
that no two distinct points of the relative interior of a face are identified, and two identified
points of the relative interiors of faces `F` and `F'` are matched by an isometry `F ≃ᵢ F'` along
which every point of `F` is identified with its image. -/
structure CubeComplex where
  /-- The type indexing the cubes. -/
  Index : Type u
  /-- The dimension of each cube. -/
  dim : Index → ℕ
  /-- The gluing relation on the disjoint union of the cubes. -/
  rel : Setoid (Σ i : Index, unitCube (dim i))
  /-- No two distinct points of the relative interior of one face of a cube are identified. -/
  injOn_cubeFaceInterior (i : Index) (f : Fin (dim i) → Option Bool) (x y : unitCube (dim i)) :
    x ∈ cubeFaceInterior f → y ∈ cubeFaceInterior f → rel ⟨i, x⟩ ⟨i, y⟩ → x = y
  /-- Identified points of the relative interiors of two faces are matched by an isometry of the
  faces that only identifies points glued to each other. -/
  exists_isometryEquiv (i j : Index) (f : Fin (dim i) → Option Bool)
    (g : Fin (dim j) → Option Bool) (x : cubeFace f) (y : cubeFace g) :
    x.val ∈ cubeFaceInterior f → y.val ∈ cubeFaceInterior g → rel ⟨i, x.val⟩ ⟨j, y.val⟩ →
      ∃ h : cubeFace f ≃ᵢ cubeFace g, h x = y ∧ ∀ z : cubeFace f, rel ⟨i, z.val⟩ ⟨j, (h z).val⟩

namespace CubeComplex

variable (X : CubeComplex.{u})

/-- The space of a cube complex: the quotient of the disjoint union of its cubes by the gluing
relation. Its topology, the quotient topology, is the weak topology of the complex. -/
abbrev Space : Type u :=
  Quotient X.rel

/-- The quotient map from the disjoint union of the cubes onto the space of a cube complex. -/
abbrev proj : (Σ i : X.Index, unitCube (X.dim i)) → X.Space :=
  Quotient.mk X.rel

/-- The dimension of a cube complex: the supremum of the dimensions of its cubes, `0` for the empty
complex. -/
def dimension : ℕ∞ :=
  ⨆ i, (X.dim i : ℕ∞)

/-- A vertex of a cube complex: the image of a vertex of one of its cubes. -/
def IsVertex (x : X.Space) : Prop :=
  ∃ (i : X.Index) (v : Fin (X.dim i) → Bool), X.proj ⟨i, cubeVertex v⟩ = x

variable {X}

theorem proj_eq_proj_iff {a b : Σ i : X.Index, unitCube (X.dim i)} :
    X.proj a = X.proj b ↔ X.rel a b := Quotient.eq

variable (X) in
theorem isQuotientMap_proj : IsQuotientMap X.proj := isQuotientMap_quotient_mk'

theorem dim_le_dimension (i : X.Index) : (X.dim i : ℕ∞) ≤ X.dimension :=
  le_iSup (fun i ↦ (X.dim i : ℕ∞)) i

theorem dimension_le_iff {n : ℕ∞} : X.dimension ≤ n ↔ ∀ i, (X.dim i : ℕ∞) ≤ n := iSup_le_iff

theorem isVertex_iff {x : X.Space} :
    X.IsVertex x ↔ ∃ (i : X.Index) (v : Fin (X.dim i) → Bool), X.proj ⟨i, cubeVertex v⟩ = x :=
  Iff.rfl

/-- A point of a cube maps to a vertex of the complex exactly when it is a vertex of the cube: no
point of the relative interior of a face of positive dimension is glued to a vertex. -/
theorem isVertex_proj_iff {i : X.Index} {x : unitCube (X.dim i)} :
    X.IsVertex (X.proj ⟨i, x⟩) ↔ ∃ v, cubeVertex v = x := by
  refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨i, v, by rw [hv]⟩⟩
  rintro ⟨j, v, h⟩
  have hv : cubeVertex v ∈ cubeFaceInterior fun l ↦ some (v l) := by simp
  have hx : x ∈ cubeFaceInterior (cubeCarrier x) := mem_cubeFaceInterior_iff.2 rfl
  -- The face with `x` in its relative interior is isometric to a vertex, so it is a vertex.
  obtain ⟨e, -⟩ := X.exists_isometryEquiv j i _ _ ⟨_, hv.1⟩ ⟨x, hx.1⟩ hv hx (proj_eq_proj_iff.1 h)
  have hsub : Subsingleton (cubeFace fun l ↦ some (v l)) :=
    (subsingleton_coe _).2 (subsingleton_cubeFace_iff.2 ⟨v, rfl⟩)
  obtain ⟨w, hw⟩ := subsingleton_cubeFace_iff.1
    ((subsingleton_coe _).1 e.toEquiv.symm.subsingleton)
  exact ⟨w, (cubeCarrier_eq_some_iff.1 hw).symm⟩

/-- A point of a cube maps to a vertex of the complex exactly when all its coordinates are `0` or
`1`. -/
theorem isVertex_proj_iff_forall {i : X.Index} {x : unitCube (X.dim i)} :
    X.IsVertex (X.proj ⟨i, x⟩) ↔ ∀ l, x.val l = 0 ∨ x.val l = 1 :=
  isVertex_proj_iff.trans exists_cubeVertex_eq_iff

/-- The vertices of the cubes map to vertices of the complex. -/
@[simp]
theorem isVertex_proj_cubeVertex (i : X.Index) (v : Fin (X.dim i) → Bool) :
    X.IsVertex (X.proj ⟨i, cubeVertex v⟩) := isVertex_proj_iff.2 ⟨v, rfl⟩

/-! ### Disjoint unions of cubes -/

/-- The disjoint union of cubes of dimensions `dim i`, with no gluing. For one index it is a single
cube. -/
@[expose]
def disjointCubes {ι : Type u} (dim : ι → ℕ) : CubeComplex.{u} where
  Index := ι
  dim := dim
  rel := ⊥
  injOn_cubeFaceInterior i f x y _ _ h := by
    rw [Setoid.bot_def] at h
    exact sigma_mk_injective (β := fun i ↦ unitCube (dim i)) h
  exists_isometryEquiv := by
    rintro i j f g ⟨x, hx⟩ ⟨y, hy⟩ hxf hyg h
    rw [Setoid.bot_def] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    obtain rfl : f = g :=
      (mem_cubeFaceInterior_iff.1 hxf).symm.trans (mem_cubeFaceInterior_iff.1 hyg)
    exact ⟨IsometryEquiv.refl _, rfl, fun _ ↦ Setoid.refl' _ _⟩

variable {ι : Type u} (dim : ι → ℕ)

/-- No two points of a disjoint union of cubes are glued. -/
theorem injective_proj_disjointCubes : Function.Injective (disjointCubes dim).proj :=
  -- The gluing relation is `⊥`, which is equality by definition (`Setoid.bot_def`).
  fun _ _ h ↦ proj_eq_proj_iff.1 h

@[simp]
theorem dimension_disjointCubes : (disjointCubes dim).dimension = ⨆ i, (dim i : ℕ∞) := (rfl)

/-! ### The loop -/

/-- The gluing relation of the loop: two points of `[0,1]` are related exactly when they are equal
or both are vertices. -/
private theorem pairSetoid_cubeVertex_iff {x y : unitCube 1} :
    pairSetoid (cubeVertex fun _ ↦ false) (cubeVertex fun _ ↦ true) x y ↔
      x = y ∨ (∃ v, x = cubeVertex v) ∧ ∃ w, y = cubeVertex w := by
  have key {z : unitCube 1} : (∃ v, z = cubeVertex v) ↔
      z = cubeVertex (fun _ ↦ false) ∨ z = cubeVertex fun _ ↦ true := by
    have hv : ∀ v : Fin 1 → Bool, v = (fun _ ↦ false) ∨ v = fun _ ↦ true := by decide
    refine ⟨?_, Or.rec (⟨_, ·⟩) (⟨_, ·⟩)⟩
    rintro ⟨v, rfl⟩
    simpa only [cubeVertex_inj] using hv v
  rw [pairSetoid_rel, key, key]
  grind

/-- The loop: one edge `[0,1]` with its two ends glued. It is a cube complex whose edge is not
embedded. -/
@[expose]
def loop : CubeComplex.{u} where
  Index := PUnit
  dim _ := 1
  rel := (pairSetoid (cubeVertex fun _ ↦ false) (cubeVertex fun _ ↦ true)).comap Sigma.snd
  injOn_cubeFaceInterior i f x y hx hy h := by
    obtain h | ⟨⟨v, rfl⟩, w, rfl⟩ := pairSetoid_cubeVertex_iff.1 ((Setoid.comap_rel ..).1 h)
    · exact h
    · rw [mem_cubeFaceInterior_iff, cubeCarrier_cubeVertex] at hx hy
      have hvw := hx.trans hy.symm
      exact congrArg cubeVertex (funext fun l ↦ Option.some_injective _ (congrFun hvw l))
  exists_isometryEquiv := by
    rintro i j f g ⟨x, hx⟩ ⟨y, hy⟩ hxf hyg h
    obtain rfl : cubeCarrier x = f := mem_cubeFaceInterior_iff.1 hxf
    obtain rfl : cubeCarrier y = g := mem_cubeFaceInterior_iff.1 hyg
    obtain rfl | ⟨⟨v, rfl⟩, w, rfl⟩ := pairSetoid_cubeVertex_iff.1 ((Setoid.comap_rel ..).1 h)
    · exact ⟨IsometryEquiv.refl _, rfl, fun _ ↦ Setoid.refl' _ _⟩
    · have hsub (v : Fin 1 → Bool) : Subsingleton (cubeFace (cubeCarrier (cubeVertex v))) := by
        simp
      let e : cubeFace (cubeCarrier (cubeVertex v)) ≃ᵢ cubeFace (cubeCarrier (cubeVertex w)) :=
        ⟨equivOfSubsingletonOfSubsingleton (fun _ ↦ ⟨_, hy⟩) fun _ ↦ ⟨_, hx⟩, isometry_subsingleton⟩
      refine ⟨e, rfl, fun z ↦ ?_⟩
      obtain rfl := Subsingleton.elim ⟨_, hx⟩ z
      exact h

/-- Two points of the edge are glued in the loop exactly when they are equal or both ends. -/
theorem proj_loop_eq_proj_loop_iff {x y : unitCube 1} :
    loop.proj ⟨PUnit.unit, x⟩ = loop.proj ⟨PUnit.unit, y⟩ ↔
      x = y ∨ (∃ v, x = cubeVertex v) ∧ ∃ w, y = cubeVertex w :=
  proj_eq_proj_iff.trans ((Setoid.comap_rel ..).trans pairSetoid_cubeVertex_iff)

@[simp]
theorem dimension_loop : loop.dimension = 1 := by
  simp [dimension, loop]

end CubeComplex

end TauCeti
