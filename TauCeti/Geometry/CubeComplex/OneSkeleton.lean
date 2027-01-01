/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Geometry.CubeComplex.Metric
import TauCeti.Combinatorics.SimpleGraph.Hamming
import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.Geometry.CubeComplex.FaceIsometry

/-!
# The 1-skeleton of a cube complex and its combinatorial distance

The 1-skeleton graph of a cube complex joins two distinct vertices when they are the ends of an
edge. Its extended graph distance is the *combinatorial distance*: the least number of edges of an
edge path between two vertices, and `∞` when there is none. On the vertices it equals the `ℓ¹`
string pseudometric `d₁`: for the `ℓ¹` length, passing through the interiors of the cubes gives no
shorter route between two vertices than following edges. In particular distinct vertices are at
`d₁`-distance at least `1`.

More generally, the distance from a vertex `x` to a point `a` of a cube is the minimum, over the
vertices `v` of that cube, of the combinatorial distance from `x` to `v` plus the `ℓ¹` distance from
`v` to `a`. That this minimum does not depend on the cube in which the point is represented is where
isometries between faces enter: they preserve vertices and the `ℓ¹` distance.

The graph is simple: loops and multiple edges of the 1-skeleton are forgotten, which changes no
distance.

## Main definitions

* `TauCeti.CubeComplex.oneSkeleton`: the simple graph of the 1-skeleton, on the points of the
  complex. Points that are not vertices are isolated.

## Main statements

* `TauCeti.CubeComplex.ell1Dist_eq_edist_oneSkeleton`: on the vertices, the `ℓ¹` string
  pseudometric is the combinatorial distance.
* `TauCeti.CubeComplex.ell1Dist_proj_eq_iInf`: the `ℓ¹` distance from a vertex to any point.
* `TauCeti.CubeComplex.edist_oneSkeleton_disjointCubes`: in a single cube the combinatorial distance
  of two vertices is their Hamming distance.

## References

* Z. Munro, *Random groups are not n-cubulated*, Duke Math. J. 174 (2025), Section 2.2.
* R. Charney, *An introduction to right-angled Artin groups*, Geom. Dedicata 125 (2007),
  Section 2.4.
-/

public section

noncomputable section

open Set SimpleGraph
open scoped ENNReal

universe u

namespace TauCeti.CubeComplex

variable (X : CubeComplex.{u})

/-- The simple graph of the 1-skeleton of a cube complex: two distinct points are adjacent when they
are the images of two vertices of one cube that differ in exactly one coordinate, the two ends of an
edge. It is the union of the images of the hypercube graphs of the cubes. -/
def oneSkeleton : SimpleGraph X.Space :=
  ⨆ i, (hypercube (X.dim i)).map fun v ↦ X.proj ⟨i, cubeVertex v⟩

variable {X}

theorem oneSkeleton_adj {x y : X.Space} : X.oneSkeleton.Adj x y ↔
    x ≠ y ∧ ∃ (i : X.Index) (v w : Fin (X.dim i) → Bool), hammingDist v w = 1 ∧
      X.proj ⟨i, cubeVertex v⟩ = x ∧ X.proj ⟨i, cubeVertex w⟩ = y := by
  simp [oneSkeleton, map_adj']

/-- Two vertices of a cube that differ in exactly one coordinate are adjacent in the 1-skeleton,
unless they are glued to each other. -/
theorem oneSkeleton_adj_proj {i : X.Index} {v w : Fin (X.dim i) → Bool} (h : hammingDist v w = 1)
    (hne : X.proj ⟨i, cubeVertex v⟩ ≠ X.proj ⟨i, cubeVertex w⟩) :
    X.oneSkeleton.Adj (X.proj ⟨i, cubeVertex v⟩) (X.proj ⟨i, cubeVertex w⟩) :=
  oneSkeleton_adj.2 ⟨hne, i, v, w, h, rfl, rfl⟩

/-- The ends of an edge are vertices, so the points that are not vertices are isolated in the
1-skeleton. -/
theorem isVertex_of_oneSkeleton_adj {x y : X.Space} (h : X.oneSkeleton.Adj x y) :
    X.IsVertex x := by
  obtain ⟨-, i, v, -, -, rfl, -⟩ := oneSkeleton_adj.1 h
  exact isVertex_proj_cubeVertex i v

/-- The combinatorial distance of two vertices of one cube is at most the number of coordinates in
which they differ. -/
theorem edist_oneSkeleton_proj_le (i : X.Index) (v w : Fin (X.dim i) → Bool) :
    X.oneSkeleton.edist (X.proj ⟨i, cubeVertex v⟩) (X.proj ⟨i, cubeVertex w⟩) ≤
      hammingDist v w := by
  have h := (hypercube (X.dim i)).le_add_edist_of_forall_adj
    (f := fun u ↦
      (X.oneSkeleton.edist (X.proj ⟨i, cubeVertex v⟩) (X.proj ⟨i, cubeVertex u⟩) : ℝ≥0∞))
    (fun u u' huu' ↦ ?_) v w
  · rw [edist_self, ENat.toENNReal_zero, zero_add, hammingGraph_edist] at h
    exact_mod_cast h
  · have h₁ : X.oneSkeleton.edist (X.proj ⟨i, cubeVertex u⟩) (X.proj ⟨i, cubeVertex u'⟩) ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq, or_iff_not_imp_right]
      exact oneSkeleton_adj_proj (hammingGraph_adj.1 huu')
    exact_mod_cast X.oneSkeleton.edist_triangle.trans (add_le_add_right h₁ _)

/-- Moving between two vertices of a cube changes the combinatorial distance to a point by at most
the number of coordinates in which they differ. -/
private theorem edist_oneSkeleton_le_add_hammingDist (x : X.Space) (i : X.Index)
    (v w : Fin (X.dim i) → Bool) :
    (X.oneSkeleton.edist x (X.proj ⟨i, cubeVertex w⟩) : ℝ≥0∞) ≤
      X.oneSkeleton.edist x (X.proj ⟨i, cubeVertex v⟩) + hammingDist v w := by
  exact_mod_cast X.oneSkeleton.edist_triangle.trans
    (add_le_add_right (edist_oneSkeleton_proj_le i v w) _)

/-- The `ℓ¹` string pseudometric is at most the combinatorial distance: an edge path with `m` edges
is a string of `ℓ¹` length `m`. -/
theorem ell1Dist_le_edist_oneSkeleton (x y : X.Space) :
    X.ell1Dist x y ≤ X.oneSkeleton.edist x y := by
  have h := X.oneSkeleton.le_add_edist_of_forall_adj (f := X.ell1Dist x) (fun a b hab ↦ ?_) x y
  · simpa using h
  · obtain ⟨-, i, v, w, hvw, rfl, rfl⟩ := oneSkeleton_adj.1 hab
    refine (ell1Dist_triangle x _ _).trans (add_le_add_right ?_ _)
    simpa [hvw] using ell1Dist_proj_le i (cubeVertex v) (cubeVertex w)

/-! ### The distance from a vertex -/

/-- The nearest vertex of a face to a vertex `v` of the cube lies on an `ℓ¹`-shortest route from `v`
to any point of the face. -/
private theorem hammingDist_add_cubeEll1Dist {k : ℕ} {f : Fin k → Option Bool} {a : unitCube k}
    (ha : a ∈ cubeFace f) (v : Fin k → Bool) :
    hammingDist v (fun l ↦ (f l).getD (v l)) +
      cubeEll1Dist (cubeVertex fun l ↦ (f l).getD (v l)) a = cubeEll1Dist (cubeVertex v) a := by
  rw [← cubeEll1Dist_cubeVertex]
  simp only [cubeEll1Dist_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases hl : f l with - | c
  · simp [hl]
  · simp [hl, mem_cubeFace.1 ha l c hl]

/-- The minimum over the vertices `v` of a cube of the combinatorial distance from `x` to `v` plus
the `ℓ¹` distance from `v` to the point `a` of the cube. -/
private def cubeVertexDist (x : X.Space) (i : X.Index) (a : unitCube (X.dim i)) : ℝ≥0∞ :=
  ⨅ v, (X.oneSkeleton.edist x (X.proj ⟨i, cubeVertex v⟩) + cubeEll1Dist (cubeVertex v) a)

private theorem cubeVertexDist_def (x : X.Space) (i : X.Index) (a : unitCube (X.dim i)) :
    cubeVertexDist x i a =
      ⨅ v, (X.oneSkeleton.edist x (X.proj ⟨i, cubeVertex v⟩) + cubeEll1Dist (cubeVertex v) a) :=
  rfl

/-- The minimum does not increase when the point is represented in another cube. -/
private theorem cubeVertexDist_le_of_rel (x : X.Space) {i j : X.Index} {a : unitCube (X.dim i)}
    {b : unitCube (X.dim j)} (hab : X.rel ⟨i, a⟩ ⟨j, b⟩) :
    cubeVertexDist x j b ≤ cubeVertexDist x i a := by
  refine le_iInf fun v ↦ ?_
  have ha' : a ∈ cubeFaceInterior (cubeCarrier a) := mem_cubeFaceInterior_iff.2 rfl
  have hb' : b ∈ cubeFaceInterior (cubeCarrier b) := mem_cubeFaceInterior_iff.2 rfl
  have ha := cubeFaceInterior_subset_cubeFace _ ha'
  have hb := cubeFaceInterior_subset_cubeFace _ hb'
  obtain ⟨h, hh, hrel⟩ := X.exists_isometryEquiv i j _ _ ⟨a, ha⟩ ⟨b, hb⟩ ha' hb' hab
  -- Replace `v` by the nearest vertex `v'` of the face around `a`, and `v'` by its image under the
  -- isometry onto the face around `b`.
  let v' : Fin (X.dim i) → Bool := fun l ↦ (cubeCarrier a l).getD (v l)
  have hmem : cubeVertex v' ∈ cubeFace (cubeCarrier a) := cubeVertex_getD_mem_cubeFace _ v
  obtain ⟨w, hw⟩ := exists_cubeVertex_eq_of_isometryEquiv h hmem
  have hproj : X.proj ⟨j, cubeVertex w⟩ = X.proj ⟨i, cubeVertex v'⟩ := by
    rw [hw]
    exact (proj_eq_proj_iff.2 (hrel ⟨_, hmem⟩)).symm
  have hdist : cubeEll1Dist (cubeVertex w) b = cubeEll1Dist (cubeVertex v') a := by
    simpa [hw, hh] using cubeEll1Dist_isometryEquiv h ⟨_, hmem⟩ ⟨a, ha⟩
  calc cubeVertexDist x j b
      ≤ X.oneSkeleton.edist x (X.proj ⟨j, cubeVertex w⟩) + cubeEll1Dist (cubeVertex w) b :=
        iInf_le _ w
    _ = X.oneSkeleton.edist x (X.proj ⟨i, cubeVertex v'⟩) + cubeEll1Dist (cubeVertex v') a := by
        rw [hproj, hdist]
    _ ≤ X.oneSkeleton.edist x (X.proj ⟨i, cubeVertex v⟩) + hammingDist v v' +
          cubeEll1Dist (cubeVertex v') a := by
        gcongr
        exact edist_oneSkeleton_le_add_hammingDist x i v v'
    _ = X.oneSkeleton.edist x (X.proj ⟨i, cubeVertex v⟩) + cubeEll1Dist (cubeVertex v) a := by
        rw [add_assoc, hammingDist_add_cubeEll1Dist ha v]

/-- At a vertex of the cube, the minimum is attained at that vertex. -/
private theorem cubeVertexDist_cubeVertex (x : X.Space) (i : X.Index) (w : Fin (X.dim i) → Bool) :
    cubeVertexDist x i (cubeVertex w) = X.oneSkeleton.edist x (X.proj ⟨i, cubeVertex w⟩) := by
  refine le_antisymm ((iInf_le _ w).trans_eq (by simp)) (le_iInf fun v ↦ ?_)
  simpa using edist_oneSkeleton_le_add_hammingDist x i v w

/-- On each cube, the minimum is `1`-Lipschitz for the `ℓ¹` distance. -/
private theorem cubeVertexDist_le_add (x : X.Space) (i : X.Index) (a b : unitCube (X.dim i)) :
    cubeVertexDist x i b ≤ cubeVertexDist x i a + cubeEll1Dist a b := by
  simp only [cubeVertexDist, ENNReal.iInf_add, add_assoc]
  exact iInf_mono fun v ↦ add_le_add_right (cubeEll1Dist_triangle _ a b) _

/-- The `ℓ¹` distance from a vertex `x` to a point `a` of a cube: the minimum over the vertices `v`
of the cube of the combinatorial distance from `x` to `v` plus the `ℓ¹` distance from `v` to `a`. -/
theorem ell1Dist_proj_eq_iInf {x : X.Space} (hx : X.IsVertex x) (i : X.Index)
    (a : unitCube (X.dim i)) : X.ell1Dist x (X.proj ⟨i, a⟩) =
      ⨅ v, (X.oneSkeleton.edist x (X.proj ⟨i, cubeVertex v⟩) + cubeEll1Dist (cubeVertex v) a) := by
  refine le_antisymm (le_iInf fun v ↦ (ell1Dist_triangle x _ _).trans <|
    add_le_add (ell1Dist_le_edist_oneSkeleton _ _) (ell1Dist_proj_le i _ a)) ?_
  rw [← cubeVertexDist_def]
  -- The minimum is a function `F` on the complex that is `1`-Lipschitz on every cube.
  let F : X.Space → ℝ≥0∞ := Quotient.lift (fun b ↦ cubeVertexDist x b.fst b.snd) fun _ _ hab ↦
    (cubeVertexDist_le_of_rel x (X.rel.symm' hab)).antisymm (cubeVertexDist_le_of_rel x hab)
  have hF (j : X.Index) (b : unitCube (X.dim j)) : F (X.proj ⟨j, b⟩) = cubeVertexDist x j b :=
    Quotient.lift_mk ..
  have hFx : F x = 0 := by
    obtain ⟨j, w, rfl⟩ := isVertex_iff.1 hx
    rw [hF, cubeVertexDist_cubeVertex, edist_self, ENat.toENNReal_zero]
  have h := le_stringDist (p := X.proj) (d := fun _ ↦ cubeEll1Dist) (ρ := fun y z ↦ F z - F y)
    (fun _ ↦ tsub_self _) (fun _ _ _ ↦ tsub_le_tsub_add_tsub.trans_eq (add_comm _ _))
    (fun j b c ↦ by
      rw [hF, hF, tsub_le_iff_left]
      exact cubeVertexDist_le_add x j b c) x (X.proj ⟨i, a⟩)
  rwa [hFx, tsub_zero, hF, ← ell1Dist_def] at h

/-- **On the vertices of a cube complex, the `ℓ¹` string pseudometric is the combinatorial
distance**, the extended distance of the 1-skeleton. Both are `∞` between vertices joined by no edge
path. -/
theorem ell1Dist_eq_edist_oneSkeleton {x y : X.Space} (hx : X.IsVertex x) (hy : X.IsVertex y) :
    X.ell1Dist x y = X.oneSkeleton.edist x y := by
  obtain ⟨i, w, rfl⟩ := isVertex_iff.1 hy
  rw [ell1Dist_proj_eq_iInf hx, ← cubeVertexDist_def, cubeVertexDist_cubeVertex]

/-- Two vertices are at finite `ℓ¹` distance exactly when an edge path joins them. -/
theorem ell1Dist_ne_top_iff_reachable {x y : X.Space} (hx : X.IsVertex x) (hy : X.IsVertex y) :
    X.ell1Dist x y ≠ ∞ ↔ X.oneSkeleton.Reachable x y := by
  rw [ell1Dist_eq_edist_oneSkeleton hx hy, ENat.toENNReal_ne_top, edist_ne_top_iff_reachable]

/-- Distinct vertices are at `ℓ¹` distance at least `1`. -/
theorem one_le_ell1Dist {x y : X.Space} (hx : X.IsVertex x) (hy : X.IsVertex y) (hxy : x ≠ y) :
    1 ≤ X.ell1Dist x y := by
  rw [ell1Dist_eq_edist_oneSkeleton hx hy]
  exact_mod_cast Order.one_le_iff_pos.2 (edist_pos_of_ne hxy)

/-! ### Examples -/

/-- In a disjoint union of cubes, the combinatorial distance of two vertices of one cube is the
number of coordinates in which they differ. -/
@[simp]
theorem edist_oneSkeleton_disjointCubes {ι : Type u} (dim : ι → ℕ) (i : ι)
    (v w : Fin (dim i) → Bool) :
    (disjointCubes dim).oneSkeleton.edist ((disjointCubes dim).proj ⟨i, cubeVertex v⟩)
      ((disjointCubes dim).proj ⟨i, cubeVertex w⟩) = hammingDist v w := by
  have h := (ell1Dist_eq_edist_oneSkeleton (X := disjointCubes dim)
    (isVertex_proj_cubeVertex i v) (isVertex_proj_cubeVertex i w)).symm.trans
    ((ell1Dist_disjointCubes dim i _ _).trans (cubeEll1Dist_cubeVertex v w))
  exact_mod_cast h

/-- The 1-skeleton of the loop has no edges: the loop is forgotten. -/
@[simp]
theorem oneSkeleton_loop : loop.oneSkeleton = ⊥ := by
  ext x y
  simp only [oneSkeleton_adj, bot_adj, iff_false, not_and, not_exists]
  rintro hne i v w - rfl rfl
  exact hne (proj_loop_eq_proj_loop_iff.2 (.inr ⟨⟨v, rfl⟩, w, rfl⟩))

end TauCeti.CubeComplex
