/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Normed.Affine.Simplex
public import TauCeti.Geometry.Convex.FullSimplex
public import TauCeti.Geometry.Euclidean.Incenter
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.Combination
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.Convex.Topology
import TauCeti.Geometry.Euclidean.Altitude
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# Simplicial cells

A cell of a simplicial finite element mesh is a nondegenerate simplex `K`. This file sets up the
quantities attached to a single cell in finite element analysis:

* `Affine.Simplex.cellMap K`, the affine map `F_K x = v₀ + ∑ᵢ xᵢ (vᵢ₊₁ - v₀)` from the reference
  coordinates `EuclideanSpace ℝ (Fin n)` to the cell. Its linear part is the Jacobian `J_K` of the
  cell. It carries the reference simplex `TauCeti.fullSimplex n = {x | 0 ≤ xᵢ, ∑ xᵢ ≤ 1}` onto
  the closed cell (`Affine.Simplex.cellMap_image_fullSimplex`), is injective, and is bijective
  when the cell spans the space (`Affine.Simplex.cellMap_bijective`).
* `TauCeti.refSimplex n`, the reference simplex `K̂` with vertices `0, e₀, …, eₙ₋₁`, whose closed
  interior is `TauCeti.fullSimplex n`. The cell map of `K` carries `K̂` onto `K`
  (`Affine.Simplex.refSimplex_map_cellMap`), preserving vertices and barycentric coordinates
  (`Affine.Simplex.cellMap_refSimplex_points`, `Affine.Simplex.coord_cellMap`), hence every
  closed face of `K̂` onto the closed face of `K` with the same vertex indices
  (`Affine.Simplex.cellMap_image_closedInterior_face`,
  `Affine.Simplex.cellMap_image_closedInterior_faceOpposite`). Integrals over a face of `K`
  against Hausdorff measure are thereby compared with integrals over a fixed face of `K̂`, through
  the Lipschitz and inverse-Lipschitz bounds
  `LipschitzOnWith.eLpNorm_restrict_image_smul_hausdorffMeasure_le` and
  `AntilipschitzWith.eLpNorm_comp_restrict_smul_hausdorffMeasure_le`; this is the scaling step of
  discrete trace inequalities.
* `Affine.Simplex.cellDiam K`, the diameter `h_K` of the closed cell.
* `Affine.Simplex.cellInball K`, the diameter `ρ_K = 2 r_K` of the inscribed ball, with
  `0 < ρ_K ≤ h_K` (`Affine.Simplex.cellInball_pos`, `Affine.Simplex.cellInball_le_cellDiam`), so
  a bound `h_K ≤ σ ρ_K` forces `1 ≤ σ` (`Affine.Simplex.one_le_of_cellDiam_le_mul_cellInball`).
  Every edge of the cell is at least `ρ_K` long (`Affine.Simplex.cellInball_le_dist_points`), so
  if `h_K ≤ σ ρ_K` and two distinct vertices of `K` lie in another closed cell `K'`, then
  `h_K ≤ σ h_{K'}` (`Affine.Simplex.cellDiam_le_mul_cellDiam`). This is the step comparing the
  diameters of neighbouring cells of a shape-regular mesh.
* `Affine.Simplex.cellOpen K`, the open cell: the topological interior of the closed cell, as an
  open set. For a cell of positive dimension spanning the space it is the open simplex
  (`Affine.Simplex.coe_cellOpen_eq_interior`). It is bounded and, in a real normed space, convex
  (`Affine.Simplex.isBounded_interior_closedInterior`, `Affine.Simplex.convex_cellOpen`). It is
  nonempty when the
  cell spans the space (`Affine.Simplex.cellOpen_nonempty`), and when nonempty it has the closed
  cell as closure and has diameter `h_K` (`Affine.Simplex.closure_cellOpen`,
  `Affine.Simplex.diam_cellOpen`). For a cell of positive dimension spanning a real inner product
  space it contains the inscribed ball (`Affine.Simplex.ball_subset_cellOpen`), so it is
  star-shaped with respect to every point of that ball, and a bound `h_K ≤ σ ρ_K` bounds its
  diameter by `2 σ r_K` (`Affine.Simplex.diam_cellOpen_le_two_mul_inradius`). These are the
  hypotheses under which Sobolev estimates on star-shaped domains apply to the open cell. The same
  bound gives `h_Kⁿ / μ(K) ≤ (2 σ)ⁿ / μ(B(0, 1))` for an additive Haar measure `μ`
  (`Affine.Simplex.cellDiam_pow_div_measureReal_closedInterior_le`).

A closed `n`-simplex has finite `n`-dimensional Hausdorff measure
(`Affine.Simplex.hausdorffMeasure_closedInterior_lt_top`); applied to a facet of a `d`-cell, this
is finiteness of its `(d - 1)`-dimensional surface measure. Continuous functions on a closed
simplex are determined by their almost-everywhere values for intrinsic-dimensional Hausdorff
measure (`Affine.Simplex.eqOn_closedInterior_of_ae_eq_hausdorffMeasure`) and lie in every
Lᵖ for this restricted measure
(`Affine.Simplex.memLp_hausdorffMeasure_of_continuousOn_closedInterior`), as well as for its
normalized Euclidean version `μHE[n]`
(`Affine.Simplex.memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior`), on which they
are therefore integrable
(`Affine.Simplex.integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior`).

A cell spanning the space contains its inscribed ball and is star-shaped with respect to every
point of it (`Affine.Simplex.ball_subset_and_starConvex`). This is the geometric hypothesis of
the Bramble–Hilbert lemma on the cell, and the ratio `h_K / ρ_K` bounds its chunkiness; a family
of meshes is shape regular when this ratio is bounded.

We follow Ern–Guermond in measuring the inscribed ball by its diameter `ρ_K`, so that
`h_K / ρ_K = 1` for an interval. The cells are simplices in any real normed affine space, and the
inscribed ball needs a Euclidean structure; the cells of a mesh of a domain of `ℝᵈ` are the
`d`-simplices of `EuclideanSpace ℝ (Fin d)`, which span it (`Affine.Simplex.affineSpan_eq_top`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Section 11.1, Definition 11.2, and Proposition 11.6 for the comparison of neighbouring
  cells.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, (3.4.1).
* A. Ern and J.-L. Guermond, *Finite Elements I*, Lemma 12.8, for the discrete trace inequality
  whose scaling step the face images serve.
-/

public section

open Metric Set TauCeti
open scoped Finset

namespace Affine.Simplex

variable {V P : Type*} {n : ℕ}

section CellMap

variable [AddCommGroup V] [Module ℝ V] [AddTorsor V P] (K : Simplex ℝ P n)

/-- The cell map `F_K x = v₀ + ∑ᵢ xᵢ (vᵢ₊₁ - v₀)` of a simplex with vertices `v₀, …, vₙ`, from
the reference coordinates `EuclideanSpace ℝ (Fin n)` to the affine space of the simplex. It sends
the origin to `v₀`, the `i`-th unit vector to `vᵢ₊₁`, and the reference simplex onto the closed
simplex. Its linear part is the Jacobian of the cell. -/
noncomputable def cellMap : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] P where
  toFun x := (∑ i, x i • (K.points i.succ -ᵥ K.points 0)) +ᵥ K.points 0
  linear := Fintype.linearCombination ℝ (fun i : Fin n ↦ K.points i.succ -ᵥ K.points 0) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  map_vadd' x v := by
    simp [Fintype.linearCombination_apply, add_smul, Finset.sum_add_distrib, vadd_vadd]

/-- The defining formula of the cell map. -/
theorem cellMap_apply (x : EuclideanSpace ℝ (Fin n)) :
    K.cellMap x = (∑ i, x i • (K.points i.succ -ᵥ K.points 0)) +ᵥ K.points 0 :=
  (rfl)

/-- The linear part of the cell map, the Jacobian of the cell, sends `x` to
`∑ᵢ xᵢ (vᵢ₊₁ - v₀)`. -/
@[simp]
theorem cellMap_linear_apply (x : EuclideanSpace ℝ (Fin n)) :
    K.cellMap.linear x = ∑ i, x i • (K.points i.succ -ᵥ K.points 0) := by
  simp [cellMap, Fintype.linearCombination_apply]

/-- The cell map sends the origin to the vertex `v₀`. -/
@[simp]
theorem cellMap_zero : K.cellMap 0 = K.points 0 := by
  simp [cellMap_apply]

/-- The cell map sends the `i`-th unit vector to the vertex `vᵢ₊₁`. -/
@[simp]
theorem cellMap_single (i : Fin n) :
    K.cellMap (EuclideanSpace.single i 1) = K.points i.succ := by
  simp [cellMap_apply]

/-- The cell map sends `x` to the affine combination of the vertices with the barycentric
weights `(1 - ∑ᵢ xᵢ, x₀, …, xₙ₋₁)`. -/
theorem cellMap_eq_affineCombination (x : EuclideanSpace ℝ (Fin n)) :
    K.cellMap x =
      Finset.univ.affineCombination ℝ K.points (Fin.cons (1 - ∑ i, x i) fun i ↦ x i) := by
  rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _
      (by simp [Fin.sum_univ_succ]) (K.points 0),
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_succ, cellMap_apply]
  simp

/-- Conversely, the affine combination of the vertices with weights `w` summing to one is the
image under the cell map of the last `n` weights. -/
theorem cellMap_toLp_tail {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1) :
    K.cellMap (WithLp.toLp 2 (Fin.tail w)) = Finset.univ.affineCombination ℝ K.points w := by
  rw [cellMap_eq_affineCombination]
  congr 1
  rw [Fin.sum_univ_succ] at hw
  conv_rhs => rw [← Fin.cons_self_tail w]
  congr 1
  simp only [Fin.tail]
  linarith

/-- The cell map is injective, since the vertices are affinely independent. -/
theorem cellMap_injective : Function.Injective K.cellMap := by
  intro x y h
  rw [cellMap_eq_affineCombination, cellMap_eq_affineCombination] at h
  have hw := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ K.points).1 K.independent
    _ _ (by simp [Fin.sum_univ_succ]) (by simp [Fin.sum_univ_succ]) h
  ext i
  simpa using congrFun hw i.succ

/-- The range of the cell map is the affine span of the simplex. -/
theorem range_cellMap : range K.cellMap = affineSpan ℝ (range K.points) := by
  ext p
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    rw [cellMap_eq_affineCombination]
    exact affineCombination_mem_affineSpan (by simp [Fin.sum_univ_succ]) _
  · obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hp
    exact ⟨_, K.cellMap_toLp_tail hw⟩

/-- The cell map is surjective iff the simplex spans the space. -/
theorem cellMap_surjective_iff :
    Function.Surjective K.cellMap ↔ affineSpan ℝ (range K.points) = ⊤ := by
  rw [← range_eq_univ, range_cellMap, AffineSubspace.coe_eq_univ_iff]

/-- The cell map of a simplex spanning the space is bijective. -/
theorem cellMap_bijective (hK : affineSpan ℝ (range K.points) = ⊤) :
    Function.Bijective K.cellMap :=
  ⟨K.cellMap_injective, K.cellMap_surjective_iff.mpr hK⟩

/-- The cell map carries the reference simplex `{x | 0 ≤ xᵢ, ∑ xᵢ ≤ 1}` onto the closed
simplex. -/
theorem cellMap_image_fullSimplex : K.cellMap '' fullSimplex n = K.closedInterior := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_fullSimplex_iff] at hx
    have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ hx.1 i
    rw [cellMap_eq_affineCombination,
      affineCombination_mem_closedInterior_iff (by simp [Fin.sum_univ_succ])]
    refine Fin.cases ⟨by simpa using hx.2, by simpa using hsum⟩ fun i ↦ ⟨by simpa using hx.1 i, ?_⟩
    simpa using (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2
  · rintro ⟨w, hw, hwI, rfl⟩
    refine ⟨_, ?_, K.cellMap_toLp_tail hw⟩
    rw [Fin.sum_univ_succ] at hw
    rw [mem_fullSimplex_iff]
    refine ⟨fun i ↦ (hwI i.succ).1, ?_⟩
    have := (hwI 0).1
    simp only [Fin.tail]
    linarith

end CellMap

end Affine.Simplex

namespace TauCeti

open Affine

/-- The reference simplex `K̂` of dimension `n`: the simplex in `EuclideanSpace ℝ (Fin n)` with
vertices `0, e₀, …, eₙ₋₁`. Its closed interior is `TauCeti.fullSimplex n`
(`TauCeti.closedInterior_refSimplex`), its cell map is the identity
(`TauCeti.cellMap_refSimplex`), and the cell map of any simplex `K` carries it onto `K`
(`Affine.Simplex.refSimplex_map_cellMap`). -/
noncomputable def refSimplex (n : ℕ) : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n where
  points := Fin.cons 0 fun i ↦ EuclideanSpace.single i 1
  independent := by
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
    -- The affine combination with weights `w` has coordinates `w₁, …, wₙ`.
    have key (w : Fin (n + 1) → ℝ) (hw : ∑ i, w i = 1) (j : Fin n) :
        Finset.univ.affineCombination ℝ
          (Fin.cons 0 fun i ↦ EuclideanSpace.single i 1 : Fin (n + 1) → _) w j = w j.succ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      simp [Fin.sum_univ_succ, Pi.single_apply]
    intro w₁ w₂ hw₁ hw₂ h
    have hsucc (j : Fin n) : w₁ j.succ = w₂ j.succ := by
      rw [← key w₁ hw₁, ← key w₂ hw₂, h]
    refine funext fun i ↦ Fin.cases ?_ hsucc i
    rw [Fin.sum_univ_succ] at hw₁ hw₂
    linarith [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hsucc j]

variable {n : ℕ}

/-- The vertex `v₀` of the reference simplex is the origin. -/
@[simp]
theorem refSimplex_points_zero : (refSimplex n).points 0 = 0 := by
  simp [refSimplex]

/-- The vertex `vᵢ₊₁` of the reference simplex is the unit vector `eᵢ`. -/
@[simp]
theorem refSimplex_points_succ (i : Fin n) :
    (refSimplex n).points i.succ = EuclideanSpace.single i 1 := by
  simp [refSimplex]

/-- The cell map of the reference simplex is the identity. -/
@[simp]
theorem cellMap_refSimplex :
    (refSimplex n).cellMap = AffineMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x j
  simp [Simplex.cellMap_apply, Pi.single_apply]

/-- The closed reference simplex is `{x | 0 ≤ xᵢ, ∑ xᵢ ≤ 1}`. -/
@[simp]
theorem closedInterior_refSimplex : (refSimplex n).closedInterior = fullSimplex n := by
  rw [← (refSimplex n).cellMap_image_fullSimplex, cellMap_refSimplex, AffineMap.coe_id,
    Set.image_id]

end TauCeti

namespace Affine.Simplex

section Reference

variable [AddCommGroup V] [Module ℝ V] [AddTorsor V P] (K : Simplex ℝ P n)

/-- The cell map of a simplex `K` carries the reference simplex onto `K`. -/
@[simp]
theorem refSimplex_map_cellMap : (refSimplex n).map K.cellMap K.cellMap_injective = K := by
  ext i
  cases i using Fin.cases <;> simp

/-- The cell map carries the vertices of the reference simplex to those of the cell. -/
@[simp]
theorem cellMap_refSimplex_points (i : Fin (n + 1)) :
    K.cellMap ((refSimplex n).points i) = K.points i := by
  cases i using Fin.cases <;> simp

/-- The cell map transports the barycentric coordinates of the reference simplex to those of the
cell. -/
theorem coord_cellMap (hK : affineSpan ℝ (range K.points) = ⊤) (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin n)) :
    (K.affineBasis hK).coord i (K.cellMap x) = ((refSimplex n).affineBasis
      ((refSimplex n).affineSpan_eq_top finrank_euclideanSpace_fin)).coord i x :=
  AffineBasis.coord_apply_of_forall_apply_eq _ _ (by simp) i x

/-- The cell map of a simplex `K` carries the closed face of the reference simplex with vertex
set `fs` onto the closed face of `K` with the same vertex set. -/
@[simp]
theorem cellMap_image_closedInterior_face {fs : Finset (Fin (n + 1))} {m : ℕ} (h : #fs = m + 1) :
    K.cellMap '' ((refSimplex n).face h).closedInterior = (K.face h).closedInterior := by
  rw [← closedInterior_map _ K.cellMap_injective, ← face_map, refSimplex_map_cellMap]

/-- The cell map of a simplex `K` carries the closed facet of the reference simplex opposite the
vertex `vᵢ` onto the closed facet of `K` opposite its vertex `vᵢ`. -/
@[simp]
theorem cellMap_image_closedInterior_faceOpposite [NeZero n] (i : Fin (n + 1)) :
    K.cellMap '' ((refSimplex n).faceOpposite i).closedInterior =
      (K.faceOpposite i).closedInterior := by
  rw [← closedInterior_map _ K.cellMap_injective, ← faceOpposite_map, refSimplex_map_cellMap]

end Reference

section Metric

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
  (K : Simplex ℝ P n)

/-- The diameter `h_K` of the closed simplex `K`. -/
noncomputable def cellDiam : ℝ :=
  diam K.closedInterior

theorem cellDiam_def : K.cellDiam = diam K.closedInterior :=
  (rfl)

/-- The diameter of a closed simplex is nonnegative. -/
theorem cellDiam_nonneg : 0 ≤ K.cellDiam :=
  K.cellDiam_def ▸ diam_nonneg

/-- Any two points of a closed simplex are at most its diameter apart. -/
theorem dist_le_cellDiam {x y : P} (hx : x ∈ K.closedInterior) (hy : y ∈ K.closedInterior) :
    dist x y ≤ K.cellDiam :=
  K.cellDiam_def ▸ dist_le_diam_of_mem K.isCompact_closedInterior.isBounded hx hy

/-- The diameter of a segment is the distance between its vertices. -/
@[simp]
theorem cellDiam_eq_dist (K : Simplex ℝ P 1) :
    K.cellDiam = dist (K.points 0) (K.points 1) := by
  refine le_antisymm ?_ (K.dist_le_cellDiam (K.point_mem_closedInterior _)
    (K.point_mem_closedInterior _))
  rw [cellDiam_def, closedInterior_eq_affineSegment, affineSegment]
  apply diam_le_of_forall_dist_le dist_nonneg
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [dist_lineMap_lineMap]
  exact mul_le_of_le_one_left dist_nonneg (Real.dist_le_of_mem_Icc_01 hs ht)

/-- The open cell lies in the closed simplex. -/
theorem cellOpen_subset_closedInterior : (K.cellOpen : Set P) ⊆ K.closedInterior := by
  rw [coe_cellOpen]
  exact interior_subset

/-- The open cell of a simplex of positive dimension spanning the space is its open simplex. -/
theorem coe_cellOpen_eq_interior [NeZero n] (hK : affineSpan ℝ (range K.points) = ⊤) :
    (K.cellOpen : Set P) = K.interior := by
  rw [coe_cellOpen]
  exact K.interior_closedInterior hK

end Metric

/-- The open cell of a simplex in a real normed space is convex. -/
theorem convex_cellOpen [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Simplex ℝ V n) :
    Convex ℝ (K.cellOpen : Set V) := by
  rw [coe_cellOpen]
  exact K.convex_closedInterior.interior

section Euclidean

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
  [NeZero n] (K : Simplex ℝ P n)

/-- The diameter `ρ_K = 2 r_K` of the inscribed ball of the simplex `K`. -/
noncomputable def cellInball : ℝ :=
  2 * K.inradius

theorem cellInball_def : K.cellInball = 2 * K.inradius :=
  (rfl)

/-- The inscribed ball of a segment has diameter equal to its length. -/
@[simp]
theorem cellInball_eq_dist (K : Simplex ℝ P 1) :
    K.cellInball = dist (K.points 0) (K.points 1) := by
  rw [cellInball_def, two_mul_inradius_eq_dist]

/-- The inscribed ball of a simplex of positive dimension has positive diameter: `0 < ρ_K`. -/
theorem cellInball_pos : 0 < K.cellInball :=
  K.cellInball_def ▸ mul_pos two_pos K.inradius_pos

/-- The inscribed ball of a simplex is no larger than the simplex: `ρ_K ≤ h_K`. -/
theorem cellInball_le_cellDiam : K.cellInball ≤ K.cellDiam := by
  rw [cellInball_def, cellDiam_def]
  exact K.two_mul_inradius_le_diam_closedInterior

/-- Every segment has shape ratio one. -/
theorem cellDiam_eq_cellInball (K : Simplex ℝ P 1) : K.cellDiam = K.cellInball := by
  refine le_antisymm ?_ K.cellInball_le_cellDiam
  rw [cellDiam_def, cellInball_def, two_mul_inradius_eq_dist, closedInterior_eq_affineSegment]
  apply diam_le_of_forall_dist_le dist_nonneg
  intro x hx y hy
  -- Membership in the affine segment is weak betweenness of its endpoints.
  have h (z : P) (hz : Wbtw ℝ (K.points 0) z (K.points 1)) := hz.dist_add_dist
  linarith only [h x hx, h y hy, dist_triangle_right x y (K.points 1),
    dist_triangle_left x y (K.points 0)]

/-- A shape constant of a simplex is at least one: `h_K ≤ σ ρ_K` implies `1 ≤ σ`. -/
theorem one_le_of_cellDiam_le_mul_cellInball {σ : ℝ} (hK : K.cellDiam ≤ σ * K.cellInball) :
    1 ≤ σ :=
  le_of_mul_le_mul_right ((one_mul K.cellInball).trans_le (K.cellInball_le_cellDiam.trans hK))
    K.cellInball_pos

/-- A simplex of positive dimension has positive diameter: `0 < h_K`. -/
theorem cellDiam_pos : 0 < K.cellDiam :=
  K.cellInball_pos.trans_le K.cellInball_le_cellDiam

/-- A shape-regularity constant is positive: if `h_K ≤ σ ρ_K`, then `0 < σ`. -/
theorem pos_of_cellDiam_le_mul_cellInball {σ : ℝ} (hK : K.cellDiam ≤ σ * K.cellInball) :
    0 < σ :=
  pos_of_mul_pos_left (K.cellDiam_pos.trans_le hK) K.cellInball_pos.le

/-- Every edge of a simplex is at least as long as the diameter of its inscribed ball:
`ρ_K ≤ |vᵢ - vⱼ|` for distinct vertices `vᵢ` and `vⱼ`. -/
theorem cellInball_le_dist_points {i j : Fin (n + 1)} (hij : i ≠ j) :
    K.cellInball ≤ dist (K.points i) (K.points j) :=
  K.cellInball_def ▸ K.two_mul_inradius_le_dist hij

/-- If a simplex `K` satisfies `h_K ≤ σ ρ_K` and two distinct vertices of `K` lie in a closed
simplex `K'`, of any dimension, then `h_K ≤ σ h_{K'}`. In particular this compares the diameters
of two cells of a mesh sharing an edge, such as two cells of dimension at least two sharing a
facet. -/
theorem cellDiam_le_mul_cellDiam {m : ℕ} {K' : Simplex ℝ P m} {σ : ℝ}
    (hK : K.cellDiam ≤ σ * K.cellInball) {i j : Fin (n + 1)} (hij : i ≠ j)
    (hi : K.points i ∈ K'.closedInterior) (hj : K.points j ∈ K'.closedInterior) :
    K.cellDiam ≤ σ * K'.cellDiam := by
  have hσ : 0 ≤ σ := zero_le_one.trans (K.one_le_of_cellDiam_le_mul_cellInball hK)
  exact hK.trans <| mul_le_mul_of_nonneg_left
    ((K.cellInball_le_dist_points hij).trans (K'.dist_le_cellDiam hi hj)) hσ

end Euclidean

/-- A simplex spanning a real inner product space contains its inscribed ball and is star-shaped
with respect to every point of that ball. -/
theorem ball_subset_and_starConvex [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NeZero n]
    (K : Simplex ℝ V n) (hK : affineSpan ℝ (range K.points) = ⊤) :
    ball K.incenter K.inradius ⊆ K.closedInterior ∧
      ∀ y ∈ ball K.incenter K.inradius, StarConvex ℝ y K.closedInterior := by
  have hball := (K.ball_incenter_inradius_subset_interior hK).trans
    K.interior_subset_closedInterior
  exact ⟨hball, fun y hy ↦ K.convex_closedInterior.starConvex (hball hy)⟩

/-- The closure of a nonempty open cell is the closed simplex. -/
theorem closure_cellOpen [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Simplex ℝ V n) (hK : (K.cellOpen : Set V).Nonempty) :
    closure (K.cellOpen : Set V) = K.closedInterior := by
  rw [coe_cellOpen] at hK ⊢
  rw [K.convex_closedInterior.closure_interior_eq_closure_of_nonempty_interior hK,
    K.isCompact_closedInterior.isClosed.closure_eq]

/-- A nonempty open cell has the same diameter as the closed simplex. -/
theorem diam_cellOpen [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Simplex ℝ V n) (hK : (K.cellOpen : Set V).Nonempty) :
    diam (K.cellOpen : Set V) = K.cellDiam := by
  rw [← diam_closure, K.closure_cellOpen hK, K.cellDiam_def]

/-- A simplex spanning the whole space has a nonempty open cell. -/
theorem cellOpen_nonempty [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Simplex ℝ V n) (hK : affineSpan ℝ (range K.points) = ⊤) :
    (K.cellOpen : Set V).Nonempty := by
  let := (K.affineBasis hK).finiteDimensional
  rw [coe_cellOpen]
  exact K.interior_closedInterior_nonempty_iff_affineSpan_eq_top.mpr hK

/-- A shape bound in terms of the inball diameter bounds the open-cell diameter in terms of
the inradius. -/
theorem diam_cellOpen_le_two_mul_inradius [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [NeZero n] (K : Simplex ℝ P n) {σ : ℝ}
    (hK : K.cellDiam ≤ σ * K.cellInball) :
    diam (K.cellOpen : Set P) ≤ 2 * σ * K.inradius := by
  calc
    _ ≤ K.cellDiam := diam_mono K.cellOpen_subset_closedInterior
      K.isCompact_closedInterior.isBounded
    _ ≤ σ * K.cellInball := hK
    _ = _ := by rw [K.cellInball_def]; ring

section CellOpen

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NeZero n] (K : Simplex ℝ V n)
  (hK : affineSpan ℝ (range K.points) = ⊤)
include hK

/-- A simplex spanning a real inner product space contains its inscribed ball in its open cell. -/
theorem ball_subset_cellOpen : ball K.incenter K.inradius ⊆ K.cellOpen := by
  rw [coe_cellOpen]
  exact interior_maximal (K.ball_subset_and_starConvex hK).1 isOpen_ball

end CellOpen

section Measure

open MeasureTheory Measure
open scoped ENNReal

/-- A closed `n`-simplex in a real normed affine space has finite `s`-dimensional Hausdorff
measure for every `s ≥ n`. -/
theorem hausdorffMeasure_closedInterior_lt_top [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P] [BorelSpace P] (K : Simplex ℝ P n)
    {s : ℝ} (hs : n ≤ s) : μH[s] K.closedInterior < ∞ := by
  obtain ⟨L, hL⟩ := K.cellMap.lipschitzWith_of_finiteDimensional
  have hlt := (hL.lipschitzOnWith (s := fullSimplex n)).hausdorffMeasure_image_lt_top
    (isCompact_fullSimplex n).isBounded
  rw [cellMap_image_fullSimplex, finrank_euclideanSpace_fin] at hlt
  exact (hausdorffMeasure_mono hs _).trans_lt hlt

/-- Functions continuous on a closed simplex that agree almost everywhere for Hausdorff
measure of the dimension of the simplex agree everywhere on the closed simplex. -/
theorem eqOn_closedInterior_of_ae_eq_hausdorffMeasure {V P F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [MeasurableSpace P] [BorelSpace P] [TopologicalSpace F] [T2Space F]
    {n : ℕ} (K : Simplex ℝ P n) {f g : P → F}
    (hf : ContinuousOn f K.closedInterior) (hg : ContinuousOn g K.closedInterior)
    (h : f =ᵐ[(μH[(n : ℝ)] : Measure P).restrict K.closedInterior] g) :
    EqOn f g K.closedInterior := by
  obtain ⟨L, hL⟩ := AffineMap.antilipschitzWith_of_finiteDimensional K.cellMap_injective
  have h' := (ae_restrict_iff' K.isClosed_closedInterior.measurableSet).mp h
  rw [← K.cellMap_image_fullSimplex] at h'
  have hp := (hL.domRestrict (fullSimplex n)).ae_hausdorffMeasure_of_image
    (Nat.cast_nonneg n) h'
  have hpre := (ae_restrict_iff' (isClosed_fullSimplex n).measurableSet).mpr hp
  have : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))).IsOpenPosMeasure := by
    simpa only [finrank_euclideanSpace_fin] using
      (isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin n))).toIsOpenPosMeasure
  have hc := K.cellMap.continuous_of_finiteDimensional.continuousOn (s := fullSimplex n)
  have hm : MapsTo K.cellMap (fullSimplex n) K.closedInterior := by
    rw [← K.cellMap_image_fullSimplex]
    exact mapsTo_image _ _
  have heq := Measure.eqOn_of_ae_eq hpre (hf.comp hc hm) (hg.comp hc hm)
    (closure_interior_fullSimplex n).symm.subset
  intro x hx
  rw [← K.cellMap_image_fullSimplex] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact heq hy

/-- A function continuous on a closed simplex lies in every Lᵖ with respect to Hausdorff
measure in the dimension of the simplex, restricted to the simplex. -/
theorem memLp_hausdorffMeasure_of_continuousOn_closedInterior {V P F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [MeasurableSpace P] [BorelSpace P] [SeminormedAddCommGroup F]
    {n : ℕ} (K : Simplex ℝ P n) {f : P → F} (hf : ContinuousOn f K.closedInterior)
    (p : ℝ≥0∞) :
    MemLp f p (μH[(n : ℝ)].restrict K.closedInterior) := by
  have : IsFiniteMeasure (μH[(n : ℝ)].restrict K.closedInterior) :=
    isFiniteMeasure_restrict.2 (K.hausdorffMeasure_closedInterior_lt_top le_rfl).ne
  exact (hf.memLp_top_restrict_of_subset_isCompact K.isCompact_closedInterior
    K.isClosed_closedInterior.measurableSet Subset.rfl).mono_exponent le_top

/-- A function continuous on a closed simplex lies in every Lᵖ on it for normalized Euclidean
Hausdorff measure in the dimension of the simplex. -/
theorem memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior {V P F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [MeasurableSpace P] [BorelSpace P] [SeminormedAddCommGroup F]
    {n : ℕ} (K : Simplex ℝ P n) {f : P → F} (hf : ContinuousOn f K.closedInterior)
    (p : ℝ≥0∞) :
    MemLp f p (μHE[n].restrict K.closedInterior) := by
  rw [euclideanHausdorffMeasure_def, restrict_smul]
  exact (K.memLp_hausdorffMeasure_of_continuousOn_closedInterior hf p).smul_measure_nnreal

/-- A closed `n`-simplex in a real normed affine space has finite normalized `n`-dimensional
Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_closedInterior_lt_top [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P] [BorelSpace P]
    (K : Simplex ℝ P n) : μHE[n] K.closedInterior < ∞ :=
  euclideanHausdorffMeasure_lt_top_iff.2 (K.hausdorffMeasure_closedInterior_lt_top le_rfl)

/-- The `n`-dimensional measure of a closed `n`-simplex is at most its diameter times the
`(n - 1)`-dimensional measure of any of its facets. -/
theorem euclideanHausdorffMeasure_real_closedInterior_le_cellDiam_mul [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P]
    [BorelSpace P] [NeZero n] (K : Simplex ℝ P n) (i : Fin (n + 1)) :
    μHE[n].real K.closedInterior ≤
      K.cellDiam * μHE[n - 1].real (K.faceOpposite i).closedInterior := by
  obtain ⟨j, hj⟩ := exists_ne i
  have hh : K.height i ≤ K.cellDiam := (K.height_le_dist hj.symm).trans
    (K.dist_le_cellDiam (K.point_mem_closedInterior _) (K.point_mem_closedInterior _))
  rw [← K.volume_eq_euclideanHausdorffMeasure_real_closedInterior, K.volume_eq i,
    volume_eq_euclideanHausdorffMeasure_real_closedInterior]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (K.height_pos i).le
    n.cast_inv_le_one).trans hh) measureReal_nonneg

/-- A function continuous on a closed simplex is integrable on it for normalized Euclidean
Hausdorff measure in the dimension of the simplex. -/
theorem integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior {V P F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [MeasurableSpace P] [BorelSpace P] [SeminormedAddCommGroup F]
    {n : ℕ} (K : Simplex ℝ P n) {f : P → F} (hf : ContinuousOn f K.closedInterior) :
    IntegrableOn f K.closedInterior μHE[n] :=
  memLp_one_iff_integrable.1 (K.memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior hf 1)

/-- A real function continuous on a closed simplex has zero squared intrinsic L² norm
exactly when it vanishes everywhere on the simplex, including on the boundary.
The simplex need not span the ambient space. -/
theorem setIntegral_sq_eq_zero_iff {V P : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [MeasurableSpace P] [BorelSpace P] (K : Simplex ℝ P n) {f : P → ℝ}
    (hf : ContinuousOn f K.closedInterior) :
    (∫ x in K.closedInterior, f x ^ 2 ∂μHE[n]) = 0 ↔ EqOn f 0 K.closedInterior := by
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (K.integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior (hf.pow 2))]
  simp only [Filter.EventuallyEq, Pi.zero_apply, sq_eq_zero_iff,
    Measure.ae_restrict_euclideanHausdorffMeasure]
  exact ⟨K.eqOn_closedInterior_of_ae_eq_hausdorffMeasure hf continuousOn_const,
    fun h ↦ h.aeEq_restrict K.isClosed_closedInterior.measurableSet⟩

/-- On an `n`-simplex `K` with `h_K ≤ σ ρ_K` the scale-invariant ratio `h_Kⁿ / μ(K)` is at most
`(2 σ)ⁿ / μ(B(0, 1))`, for every additive Haar measure `μ`. If `K` does not span the space, then
`μ(K) = 0` and the ratio is `0` by convention. -/
theorem cellDiam_pow_div_measureReal_closedInterior_le [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] [NeZero n] (K : Simplex ℝ V n) {σ : ℝ}
    (hK : K.cellDiam ≤ σ * K.cellInball) :
    K.cellDiam ^ n / μ.real K.closedInterior ≤ (2 * σ) ^ n / μ.real (ball 0 1) := by
  have hσ := K.pos_of_cellDiam_le_mul_cellInball hK
  by_cases hspan : affineSpan ℝ (range K.points) = ⊤
  · have hr := K.inradius_pos
    have hn : Module.finrank ℝ V = n := by
      have h := K.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 hspan
      simpa using h.symm
    have hω := measureReal_ball_pos μ (0 : V) one_pos
    have hvol : K.inradius ^ n * μ.real (ball (0 : V) 1) ≤ μ.real K.closedInterior := by
      have h := μ.addHaar_real_ball_of_pos K.incenter hr
      rw [hn] at h
      rw [← h]
      exact measureReal_mono (K.ball_subset_and_starConvex hspan).1
        K.isCompact_closedInterior.measure_lt_top.ne
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hvol) hω]
    calc K.cellDiam ^ n * μ.real (ball (0 : V) 1)
        ≤ (σ * K.cellInball) ^ n * μ.real (ball (0 : V) 1) := by
          gcongr
          exact K.cellDiam_nonneg
      _ = (2 * σ) ^ n * (K.inradius ^ n * μ.real (ball (0 : V) 1)) := by
          rw [K.cellInball_def]
          ring
      _ ≤ _ := by gcongr
  · have h0 : μ K.closedInterior = 0 := measure_mono_null
      K.closedInterior_subset_affineSpan (addHaar_affineSubspace μ _ hspan)
    rw [measureReal_def, h0, ENNReal.toReal_zero, div_zero]
    positivity

end Measure

end Affine.Simplex
