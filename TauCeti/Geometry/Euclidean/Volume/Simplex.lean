/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Normed.Affine.Simplex
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Geometry.Euclidean.Volume.Convex
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# Hausdorff measure of the faces of a simplex

For an `n`-simplex spanning a real normed space and distinct indices `i ≠ j`, the points whose
`i`-th and `j`-th barycentric coordinates both vanish form the affine span of the other `n - 1`
vertices. This affine subspace has dimension at most `n - 2`, so it is null for the
`(n - 1)`-dimensional Euclidean Hausdorff measure `Hⁿ⁻¹ = μHE[n - 1]`
(`Affine.Simplex.euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero`). For the same
reason two distinct closed facets of an `n`-simplex, spanning or not, meet in an `Hⁿ⁻¹`-null set
(`Affine.Simplex.aedisjoint_closedInterior_faceOpposite`), which is what makes the boundary integral
over a simplex the sum of its facet integrals. The normalized Hausdorff measure on each closed facet
is dominated by the corresponding measure on the cell frontier. For a full-dimensional simplex,
normalized Hausdorff measure restricted to the closed simplex agrees with volume restricted to its
interior. In a Euclidean affine space every closed `n`-simplex, for instance a closed facet, has
positive `n`-dimensional measure (`Affine.Simplex.euclideanHausdorffMeasure_closedInterior_pos`).
-/

public section

open MeasureTheory Module Set

namespace Affine.Simplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- The intrinsic measure on a closed facet is dominated by the frontier measure
of its full-dimensional open cell. -/
theorem restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier
    (K : Simplex ℝ E (n + 1)) (hE : finrank ℝ E = n + 1) (i : Fin (n + 2)) :
    (μHE[n] : Measure E).restrict (K.faceOpposite i).closedInterior ≤
      (μHE[finrank ℝ E - 1] : Measure E).restrict (frontier (K.cellOpen : Set E)) := by
  let : FiniteDimensional ℝ E := .of_finrank_eq_succ hE
  simpa only [hE, Nat.add_sub_cancel, coe_cellOpen] using
    Measure.restrict_mono_set (μHE[n] : Measure E)
    (K.closedInterior_faceOpposite_subset_frontier_interior_closedInterior
      (K.affineSpan_eq_top hE) i)

/-- A closed `n`-simplex in a Euclidean affine space has positive `n`-dimensional Euclidean
Hausdorff measure. -/
theorem euclideanHausdorffMeasure_closedInterior_pos {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P]
    [BorelSpace P] (K : Simplex ℝ P n) : 0 < μHE[n] K.closedInterior := by
  have h := K.volume_pos
  rw [volume_eq_euclideanHausdorffMeasure_real_closedInterior] at h
  exact (ENNReal.toReal_pos_iff.1 h).1

/-- The affine span of all but two vertices of an `n`-simplex is null for the `(n - 1)`-dimensional
Hausdorff measure. -/
private theorem euclideanHausdorffMeasure_affineSpan_image_compl_pair (K : Simplex ℝ E n)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    μHE[n - 1] (affineSpan ℝ (K.points '' {i, j}ᶜ) : Set E) = 0 := by
  classical
  set S : Finset (Fin (n + 1)) := {i, j}ᶜ
  have hS : ({i, j}ᶜ : Set (Fin (n + 1))) = S := by
    simp only [S, Finset.coe_compl, Finset.coe_insert, Finset.coe_singleton]
  rw [hS]
  set A := affineSpan ℝ (K.points '' (S : Set (Fin (n + 1))))
  rcases (A : Set E).eq_empty_or_nonempty with h | h
  · rw [h, measure_empty]
  -- The span is nonempty, so `S` has `n - 1 ≥ 1` elements and the span has dimension `≤ n - 2`.
  obtain ⟨-, k, hk, -⟩ := (affineSpan_nonempty ℝ).1 h
  have hcard : S.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
    omega
  have hn : 2 ≤ n := by
    have := Finset.card_pos.2 ⟨k, hk⟩
    omega
  have hdim : finrank ℝ A.direction ≤ n - 2 := by
    rw [direction_affineSpan, ← Finset.coe_image]
    exact finrank_vectorSpan_image_finset_le ℝ K.points S (by omega)
  -- The span is an isometric image of its direction, which is finite-dimensional though `E` need
  -- not be.
  have : FiniteDimensional ℝ A.direction := by
    rw [direction_affineSpan]
    exact finite_vectorSpan_of_finite ℝ (toFinite _)
  obtain ⟨p, hp⟩ := h
  have hf : Isometry fun v : A.direction ↦ (v : E) +ᵥ p :=
    (IsometryEquiv.vaddConst p).isometry.comp isometry_subtypeVal
  have hA : (A : Set E) = (fun v : A.direction ↦ (v : E) +ᵥ p) '' univ := by
    ext x
    rw [image_univ, mem_range, SetLike.mem_coe, ← A.vsub_right_mem_direction_iff_mem hp]
    exact ⟨fun hx ↦ ⟨⟨x -ᵥ p, hx⟩, vsub_vadd x p⟩, fun ⟨v, hv⟩ ↦ by simp [← hv]⟩
  rw [hA, hf.euclideanHausdorffMeasure_image]
  refine TauCeti.euclideanHausdorffMeasure_eq_zero_of_finrank_vectorSpan_lt
    ((Submodule.finrank_le _).trans_lt ?_)
  omega

/-- **Two closed facets of a simplex overlap in a null set.** Two distinct closed facets of an
`n`-simplex meet in the affine span of the other `n - 1` vertices, which is null for the
`(n - 1)`-dimensional Hausdorff measure. The simplex need not span the space. -/
theorem aedisjoint_closedInterior_faceOpposite [NeZero n] (K : Simplex ℝ E n) {i j : Fin (n + 1)}
    (hij : i ≠ j) :
    AEDisjoint μHE[n - 1] (K.faceOpposite i).closedInterior (K.faceOpposite j).closedInterior := by
  refine measure_mono_null (fun x hx ↦ ?_)
    (K.euclideanHausdorffMeasure_affineSpan_image_compl_pair hij)
  have hi := closedInterior_subset_affineSpan hx.1
  have hj := closedInterior_subset_affineSpan hx.2
  rw [range_faceOpposite_points] at hi hj
  rw [insert_eq, compl_union, ← K.independent.inf_affineSpan_eq_affineSpan_inter]
  exact ⟨hi, hj⟩

variable (K : Simplex ℝ E n) (hK : affineSpan ℝ (range K.points) = ⊤)

/-- **Faces of codimension two are surface-null.** For an `n`-simplex spanning the space and
distinct indices `i ≠ j`, the points whose `i`-th and `j`-th barycentric coordinates vanish form the
affine span of the other `n - 1` vertices, of dimension `n - 2`, which is `Hⁿ⁻¹`-null. -/
theorem euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero {i j : Fin (n + 1)}
    (hij : i ≠ j) :
    μHE[n - 1] {x | (K.affineBasis hK).coord i x = 0 ∧ (K.affineBasis hK).coord j x = 0} = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_)
    (K.euclideanHausdorffMeasure_affineSpan_image_compl_pair hij)
  rw [SetLike.mem_coe, ← K.coe_affineBasis hK]
  refine (K.affineBasis hK).mem_affineSpan_image_iff.2 fun k hk ↦ ?_
  rw [mem_compl_iff, not_not, mem_insert_iff, mem_singleton_iff] at hk
  rcases hk with rfl | rfl
  exacts [hx.1, hx.2]

/-- On a full-dimensional simplex in a real inner product space, normalized Hausdorff
measure on the closed simplex equals volume restricted to the open cell. -/
@[simp]
theorem restrict_euclideanHausdorffMeasure_closedInterior_eq_restrict_volume_cellOpen
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {n : ℕ} (K : Simplex ℝ F n) (hF : finrank ℝ F = n) :
    (μHE[n] : Measure F).restrict K.closedInterior = volume.restrict (K.cellOpen : Set F) := by
  have hvol : (μHE[n] : Measure F) = MeasureTheory.volume := by
    simpa only [hF] using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := F))
  rw [hvol, K.coe_cellOpen]
  exact K.convex_closedInterior.restrict_eq_restrict_interior MeasureTheory.volume

end Affine.Simplex
