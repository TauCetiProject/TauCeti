/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Triangulation
public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import TauCeti.Analysis.Convex.StdSimplex.Faces
import TauCeti.Combinatorics.TopologicalCombinatorics.Enumeration
import TauCeti.Combinatorics.TopologicalCombinatorics.Regular
import TauCeti.Geometry.Convex.AEquivalent
import TauCeti.LinearAlgebra.AffineSpace.Independent
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# The canonical triangulation of a dilated simplex

Let `v 0, …, v k` be affinely independent points of a vector space over a linearly ordered field.
The map `x ↦ ∑ i, x i • v i` carries the scaled standard simplex `{x | 0 ≤ x, ∑ i, x i = N}` onto
the dilate `N • conv {v 0, …, v k}`. For `N > 0` it carries the Kuhn triangulation of the former to
a triangulation of the latter. This is the canonical triangulation of the dilate. It depends on the
order of the points `v i`. At scale `N = 0` and in dimension `k > 0` the complex is empty, while the
dilate is a point.

The canonical triangulation is regular and has `N ^ k` maximal simplices. If `N > 0` and the points
`v i` lie in a lattice `L`, it is a lattice triangulation.

Each maximal simplex has the edge lattice of the simplex `{v 0, …, v k}` if the differences of the
points `v i` lie in `L`. In a real vector space, where the direction lattice and the index are
defined, it also has the direction lattice and, under the same condition, the index of that simplex.
So the positive dilates of a lattice simplex of index `1` in a real vector space have regular
triangulations into simplices of index `1`.

## Main definitions

* `TauCeti.canonicalCell v c`: the image of the vertex set of the staircase chain `c` under
  `x ↦ ∑ i, x i • v i`.
* `AffineIndependent.canonicalTriangulation hv N`: the canonical triangulation of the `N`-th dilate
  of the simplex with vertices `v i`.

## Main statements

* `AffineIndependent.card_canonicalCell`, `AffineIndependent.injOn_canonicalCell`: the canonical
  cells of affinely independent points have `k + 1` points, and in characteristic zero different
  cells of the grid have different canonical cells.
* `AffineIndependent.space_canonicalTriangulation`: for `N > 0` the canonical triangulation covers
  the dilate `N • conv {v 0, …, v k}`.
* `AffineIndependent.isRegular_canonicalTriangulation`: the canonical triangulation is regular.
* `AffineIndependent.ncard_facets_canonicalTriangulation`: it has `N ^ k` facets.
* `AffineIndependent.isLatticeTriangulation_canonicalTriangulation`: if `N > 0` and the points `v i`
  lie in `L`, the canonical triangulation is a lattice triangulation.
* `Submodule.edgeLattice_canonicalCell`: if the differences of the points `v i` lie in `L`, a
  canonical cell has the edge lattice of the simplex.
* `Submodule.directionLattice_canonicalCell`, `Submodule.latticeIndex_canonicalCell`: in a real
  vector space a canonical cell has the direction lattice of the simplex and, if the differences of
  the points `v i` lie in `L`, its index.
* `AffineIndependent.latticeIndex_dvd_of_mem_faces_canonicalTriangulation`: for a lattice simplex in
  a real vector space, the index of every face divides the index of the simplex.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3,
  Definition 4.9, Lemma 4.10 and Lemma 4.24 (1).
-/

public section

open Finset Geometry
open TauCeti.TopologicalCombinatorics
open scoped Pointwise

variable {k N : ℕ}

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [DecidableEq E] {v : Fin (k + 1) → E}
  {c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)}

/-- The canonical cell of the points `v 0, …, v k` for the staircase chain `c`: the image of the
vertex set of `c` under `x ↦ ∑ i, x i • v i`. -/
def canonicalCell (v : Fin (k + 1) → E) (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) : Finset E :=
  (kuhnCellVertices c).image fun x ↦ ∑ i, x i • v i

/-- The points of a canonical cell are the combinations of the points `v i` with the coordinates of
the vertices of the chain. -/
@[simp] theorem mem_canonicalCell {p : E} :
    p ∈ canonicalCell v c ↔ ∃ x ∈ kuhnCellVertices c, ∑ i, x i • v i = p :=
  mem_image

/-- A canonical cell is the range of the images of the staircase vertices. -/
theorem coe_canonicalCell (v : Fin (k + 1) → E) (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) :
    (canonicalCell v c : Set E) = Set.range fun t ↦ ∑ i, kuhnVertex c.1 c.2 t i • v i := by
  ext p
  simp

/-- A canonical cell is the set of images of the staircase vertices, listed from the last one to the
first. In this order the cell is A-equivalent to the simplex, by
`TauCeti.aEquivalent_kuhnVertex`. -/
theorem canonicalCell_eq_image_rev (v : Fin (k + 1) → E)
    (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) :
    canonicalCell v c = univ.image fun t : Fin (k + 1) ↦ ∑ i, kuhnVertex c.1 c.2 t.rev i • v i := by
  rw [← coe_inj, coe_canonicalCell, coe_image, coe_univ, Set.image_univ]
  exact (Fin.rev_surjective.range_comp fun t ↦ ∑ i, kuhnVertex c.1 c.2 t i • v i).symm

/-- A canonical cell is the image of the staircase simplex with coordinates in `𝕜` under the linear
map `x ↦ ∑ i, x i • v i`. -/
theorem canonicalCell_eq_image (𝕜 : Type*) [Ring 𝕜] [DecidableEq 𝕜] [Module 𝕜 E]
    (v : Fin (k + 1) → E) (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) :
    canonicalCell v c = (kuhnSimplex 𝕜 c).image (Fintype.linearCombination 𝕜 v) := by
  ext p
  simp [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]

/-- The points of a canonical cell of lattice points are lattice points. -/
theorem canonicalCell_subset {L : Submodule ℤ E} (hvL : ∀ i, v i ∈ L) :
    (canonicalCell v c : Set E) ⊆ L := by
  rw [coe_canonicalCell]
  rintro _ ⟨t, rfl⟩
  exact L.sum_mem fun i _ ↦ L.smul_mem _ (hvL i)

/-- The differences of the points of a canonical cell span what the differences of the points `v i`
span, over any ring, since the cell is A-equivalent to the simplex. -/
@[simp] theorem vectorSpan_canonicalCell (R : Type*) [Ring R] [Module R E] (v : Fin (k + 1) → E)
    (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) :
    vectorSpan R (canonicalCell v c : Set E) = vectorSpan R (Set.range v) := by
  rw [canonicalCell_eq_image_rev, coe_image, coe_univ, Set.image_univ,
    (aEquivalent_kuhnVertex v c.1 c.2).vectorSpan_eq R]

end TauCeti

namespace AffineIndependent

open TauCeti

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [DecidableEq E]
  {v : Fin (k + 1) → E}

/-- A canonical cell of affinely independent points `v 0, …, v k` has `k + 1` points. The ring may
have positive characteristic. -/
theorem card_canonicalCell [Nontrivial 𝕜] (hv : AffineIndependent 𝕜 v)
    (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) : #(canonicalCell v c) = k + 1 := by
  have hinj : Function.Injective fun t ↦ ∑ i, kuhnVertex c.1 c.2 t i • v i := by
    intro s t h
    have hcast : (fun i ↦ (kuhnVertex c.1 c.2 s i : 𝕜)) = fun i ↦ (kuhnVertex c.1 c.2 t i : 𝕜) :=
      hv.injOn_linearCombination (∑ i, (c.1 i : 𝕜)) (by simp [← Int.cast_sum])
        (by simp [← Int.cast_sum])
        (by simpa [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul] using h)
    exact (affineIndependent_intCast_comp_kuhnVertex (𝕜 := 𝕜) c.1 c.2).injective hcast
  rw [← Set.ncard_coe_finset, coe_canonicalCell, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Over a ring of characteristic zero, different cells of the grid have different canonical cells,
for affinely independent points `v 0, …, v k`. -/
theorem injOn_canonicalCell [CharZero 𝕜] (hv : AffineIndependent 𝕜 v) (N : ℕ) :
    Set.InjOn (canonicalCell v) (kuhnCells k N : Set _) := by
  classical
  have hsub {c} (hc : c ∈ kuhnCells k N) :
      (kuhnSimplex 𝕜 c : Set (Fin (k + 1) → 𝕜)) ⊆ {x | ∑ i, x i = N} := by
    rw [coe_kuhnSimplex]
    rintro _ ⟨t, rfl⟩
    simp [← Int.cast_sum, (mem_kuhnCells.1 hc).2]
  intro c hc d hd hcd
  refine kuhnSimplex_injective (𝕜 := 𝕜) (coe_injective
    (((hv.injOn_linearCombination N).image_eq_image_iff (hsub hc) (hsub hd)).1 ?_))
  rw [canonicalCell_eq_image 𝕜, canonicalCell_eq_image 𝕜] at hcd
  simpa only [coe_image] using congrArg ((↑) : Finset E → Set E) hcd

end Ring

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {v : Fin (k + 1) → E}

/-- **The canonical triangulation of a dilated simplex.** For affinely independent points
`v 0, …, v k`, the image of the Kuhn triangulation of `{x | 0 ≤ x, ∑ i, x i = N}` under
`x ↦ ∑ i, x i • v i`. -/
noncomputable def canonicalTriangulation (hv : AffineIndependent 𝕜 v) (N : ℕ) :
    SimplicialComplex 𝕜 E :=
  (kuhnComplex 𝕜 k N).map (Fintype.linearCombination 𝕜 v).toAffineMap
    ((hv.injOn_linearCombination N).mono fun _ ↦ sum_eq_of_mem_space_kuhnComplex)
    fun _ _ ↦ ⟨_, Set.eqOn_refl _ _⟩

/-- The faces of the canonical triangulation are the nonempty subsets of the canonical cells. -/
@[simp] theorem mem_faces_canonicalTriangulation [DecidableEq E] (hv : AffineIndependent 𝕜 v)
    {s : Finset E} : s ∈ (hv.canonicalTriangulation N).faces ↔
      s.Nonempty ∧ ∃ c ∈ kuhnCells k N, s ⊆ canonicalCell v c := by
  simp only [canonicalTriangulation, SimplicialComplex.faces_map, Set.mem_image,
    mem_kuhnComplex_faces, canonicalCell_eq_image 𝕜, subset_image_iff, LinearMap.coe_toAffineMap]
  constructor
  · rintro ⟨t, ⟨ht, c, hc, htc⟩, rfl⟩
    exact ⟨ht.image _, c, hc, t, htc, rfl⟩
  · rintro ⟨hs, c, hc, t, htc, rfl⟩
    exact ⟨t, ⟨image_nonempty.1 hs, c, hc, htc⟩, rfl⟩

/-- The canonical triangulation has finitely many faces. -/
theorem finite_faces_canonicalTriangulation (hv : AffineIndependent 𝕜 v) :
    (hv.canonicalTriangulation N).faces.Finite :=
  SimplicialComplex.finite_faces_map_iff.2 finite_faces_kuhnComplex

/-- The facets of the canonical triangulation are the canonical cells. -/
@[simp] theorem facets_canonicalTriangulation [DecidableEq E] (hv : AffineIndependent 𝕜 v) :
    (hv.canonicalTriangulation N).facets = canonicalCell v '' (kuhnCells k N : Set _) := by
  rw [canonicalTriangulation, SimplicialComplex.facets_map, facets_kuhnComplex, Set.image_image]
  simp only [canonicalCell_eq_image 𝕜, LinearMap.coe_toAffineMap]

/-- The canonical triangulation of the `N`-th dilate of a simplex of dimension `k` has `N ^ k`
facets. -/
theorem ncard_facets_canonicalTriangulation (hv : AffineIndependent 𝕜 v) :
    (hv.canonicalTriangulation N).facets.ncard = N ^ k := by
  classical
  rw [facets_canonicalTriangulation, (hv.injOn_canonicalCell N).ncard_image, Set.ncard_coe_finset,
    card_kuhnCells]

/-- The canonical triangulation covers the dilate. The scale has to be positive: for `N = 0` and
`k ≥ 1` the dilate is a point and there are no cells. -/
@[simp] theorem space_canonicalTriangulation (hv : AffineIndependent 𝕜 v) (hN : 0 < N) :
    (hv.canonicalTriangulation N).space = (N : 𝕜) • convexHull 𝕜 (Set.range v) := by
  have hN' : (0 : 𝕜) < N := Nat.cast_pos.2 hN
  have hrange : Set.range v = Fintype.linearCombination 𝕜 v '' Set.range fun i ↦ Pi.single i 1 := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i ↦ by simp [Fintype.linearCombination_apply_single])
  rw [canonicalTriangulation, SimplicialComplex.space_map, space_kuhnComplex hN, hrange,
    ← LinearMap.image_convexHull, ← image_smul_set, convexHull_range_pi_single,
    LinearMap.coe_toAffineMap]
  congr 1
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hN'.ne', Convexity.StdSimplex.range_toFun_comp_weights]
  simp [← mul_sum, inv_mul_eq_one₀ hN'.ne', hN', eq_comm (a := ∑ i, x i)]

/-- For `N > 0` the vertices of the canonical triangulation are the combinations of the points `v i`
with nonnegative integer coefficients of sum `N`. -/
@[simp] theorem vertices_canonicalTriangulation (hv : AffineIndependent 𝕜 v) (hN : 0 < N) :
    (hv.canonicalTriangulation N).vertices =
      (fun x : Fin (k + 1) → ℤ ↦ ∑ i, x i • v i) '' (simplexGrid k N : Set (Fin (k + 1) → ℤ)) := by
  rw [canonicalTriangulation, SimplicialComplex.vertices_map, vertices_kuhnComplex hN,
    Set.image_image]
  simp [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]

/-- **The canonical triangulation is regular.** -/
theorem isRegular_canonicalTriangulation (hv : AffineIndependent 𝕜 v) (N : ℕ) :
    (hv.canonicalTriangulation N).IsRegular := by
  refine (isRegular_kuhnComplex 𝕜 k N).map ((AffineMap.injOn_affineSpan_iff_injOn_convexHull _ _).2
    ((hv.injOn_linearCombination N).mono (convexHull_min (fun x hx ↦
      sum_eq_of_mem_space_kuhnComplex (SimplicialComplex.vertices_subset_space hx)) ?_)))
  exact convex_hyperplane (f := fun x : Fin (k + 1) → 𝕜 ↦ ∑ i, x i)
    ⟨fun x y ↦ by simp [sum_add_distrib], fun a x ↦ by simp [mul_sum]⟩ _

/-- For `N > 0` the canonical triangulation of the `N`-th dilate of a lattice simplex is a lattice
triangulation. -/
theorem isLatticeTriangulation_canonicalTriangulation (hv : AffineIndependent 𝕜 v) (hN : 0 < N)
    {L : Submodule ℤ E} (hvL : ∀ i, v i ∈ L) :
    L.IsLatticeTriangulation (hv.canonicalTriangulation N)
      ((N : 𝕜) • convexHull 𝕜 (Set.range v)) where
  finite_faces := hv.finite_faces_canonicalTriangulation
  vertices_subset := by
    rw [hv.vertices_canonicalTriangulation hN]
    rintro _ ⟨x, -, rfl⟩
    exact L.sum_mem fun i _ ↦ L.smul_mem _ (hvL i)
  space_eq := hv.space_canonicalTriangulation hN

end AffineIndependent

section Index

open TauCeti

variable {E : Type*} [AddCommGroup E] [DecidableEq E] {L : Submodule ℤ E} {v : Fin (k + 1) → E}

namespace Submodule

/-- If the differences of the points `v i` lie in `L`, a canonical cell has the edge lattice of the
simplex. The points themselves need not lie in `L`. -/
theorem edgeLattice_canonicalCell (hvL : vectorSpan ℤ (Set.range v) ≤ L)
    (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) :
    L.edgeLattice (canonicalCell v c) = L.edgeLattice (univ.image v) := by
  rw [canonicalCell_eq_image_rev]
  exact ((aEquivalent_kuhnVertex v c.1 c.2).edgeLattice_eq hvL).symm

variable [Module ℝ E]

variable (L v) in
/-- A canonical cell has the direction lattice of the simplex. -/
@[simp] theorem directionLattice_canonicalCell (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) :
    L.directionLattice (canonicalCell v c) = L.directionLattice (univ.image v) := by
  rw [canonicalCell_eq_image_rev, (aEquivalent_kuhnVertex v c.1 c.2).directionLattice_eq L]

/-- If the differences of the points `v i` lie in `L`, a canonical cell has the index of the
simplex. The points themselves need not lie in `L`. -/
theorem latticeIndex_canonicalCell (hvL : vectorSpan ℤ (Set.range v) ≤ L)
    (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) :
    L.latticeIndex (canonicalCell v c) = L.latticeIndex (univ.image v) := by
  rw [canonicalCell_eq_image_rev]
  exact ((aEquivalent_kuhnVertex v c.1 c.2).latticeIndex_eq hvL).symm

end Submodule

variable [Module ℝ E]

/-- The index of every face of the canonical triangulation of a dilate of a lattice simplex divides
the index of the simplex. In particular, the canonical triangulations of the dilates of a simplex of
index `1` have faces of index `1`. -/
theorem AffineIndependent.latticeIndex_dvd_of_mem_faces_canonicalTriangulation
    (hv : AffineIndependent ℝ v) (hvL : ∀ i, v i ∈ L) {s : Finset E}
    (hs : s ∈ (hv.canonicalTriangulation N).faces) :
    L.latticeIndex s ∣ L.latticeIndex (univ.image v) := by
  obtain ⟨⟨x, hx⟩, c, hc, hsc⟩ := hv.mem_faces_canonicalTriangulation.1 hs
  have hcell : canonicalCell v c ∈ (hv.canonicalTriangulation N).faces :=
    hv.mem_faces_canonicalTriangulation.2 ⟨⟨x, hsc hx⟩, c, hc, subset_rfl⟩
  have hspan : vectorSpan ℤ (Set.range v) ≤ L :=
    vectorSpan_range_le_iff_forall_succ_vsub_castSucc_mem.2 fun _ ↦ L.sub_mem (hvL _) (hvL _)
  rw [← Submodule.latticeIndex_canonicalCell hspan c]
  exact L.latticeIndex_dvd_of_subset _ (canonicalCell_subset hvL)
    ((hv.canonicalTriangulation N).indep hcell) hsc

end Index
