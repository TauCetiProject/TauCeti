/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Normed.Affine.Simplex
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# Surface-null faces of a simplex

For an `n`-simplex spanning a real normed space and distinct indices `i ≠ j`, the points whose
`i`-th and `j`-th barycentric coordinates both vanish form the affine span of the other `n - 1`
vertices. This affine subspace has dimension at most `n - 2`, so it is null for the
`(n - 1)`-dimensional Euclidean Hausdorff measure `Hⁿ⁻¹ = μHE[n - 1]`
(`Affine.Simplex.euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero`). Since the
closed facet opposite a vertex `vᵢ` lies where the `i`-th coordinate vanishes, two distinct closed
facets meet in an `Hⁿ⁻¹`-null set, which is what makes the boundary integral over a simplex the sum
of its facet integrals. The normalized Hausdorff measure on each closed facet is dominated by
the corresponding measure on the cell frontier. For a full-dimensional simplex, normalized
Hausdorff measure restricted to the closed simplex agrees with volume restricted to its interior.
-/

public section

open MeasureTheory Module Set Function
open scoped NNReal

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

variable (K : Simplex ℝ E n) (hK : affineSpan ℝ (range K.points) = ⊤)

/-- **Faces of codimension two are surface-null.** For an `n`-simplex spanning the space and
distinct indices `i ≠ j`, the points whose `i`-th and `j`-th barycentric coordinates vanish form the
affine span of the other `n - 1` vertices, of dimension `n - 2`, which is `Hⁿ⁻¹`-null. Since the
closed facet opposite `vᵢ` lies where the `i`-th coordinate vanishes, two distinct closed facets
meet in an `Hⁿ⁻¹`-null set. -/
theorem euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero {i j : Fin (n + 1)}
    (hij : i ≠ j) :
    μHE[n - 1] {x | (K.affineBasis hK).coord i x = 0 ∧ (K.affineBasis hK).coord j x = 0} = 0 := by
  classical
  set b := K.affineBasis hK
  have : FiniteDimensional ℝ E := b.finiteDimensional
  set S : Finset (Fin (n + 1)) := {i, j}ᶜ
  have hsub : {x | b.coord i x = 0 ∧ b.coord j x = 0} ⊆
      affineSpan ℝ (K.points '' (S : Set (Fin (n + 1)))) := by
    intro x hx
    rw [SetLike.mem_coe, ← K.coe_affineBasis hK]
    refine b.mem_affineSpan_image_iff.2 fun k hk => ?_
    simp only [S, Finset.coe_compl, mem_compl_iff, not_not, Finset.coe_insert,
      Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    exacts [hx.1, hx.2]
  rcases (affineSpan ℝ (K.points '' (S : Set (Fin (n + 1)))) : Set E).eq_empty_or_nonempty
    with h | h
  · exact measure_mono_null (hsub.trans h.subset) measure_empty
  -- The span is nonempty, so `S` has `n - 1 ≥ 1` elements and the span has dimension `≤ n - 2`.
  obtain ⟨-, k, hk, -⟩ := (affineSpan_nonempty ℝ).1 h
  have hcard : S.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
    omega
  have hn : 2 ≤ n := by
    have := Finset.card_pos.2 ⟨k, hk⟩
    omega
  have hdim : dimH (affineSpan ℝ (K.points '' (S : Set (Fin (n + 1)))) : Set E) <
      ((n - 1 : ℕ) : ℝ≥0) := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan (AffineSubspace.convex _) h,
      ← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan, ← Finset.coe_image]
    have := finrank_vectorSpan_image_finset_le ℝ K.points S (n := n - 2) (by omega)
    exact_mod_cast (show finrank ℝ (vectorSpan ℝ (S.image K.points : Set E)) < n - 1 by omega)
  have h0 := hausdorffMeasure_of_dimH_lt hdim
  rw [NNReal.coe_natCast] at h0
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, measure_mono_null hsub h0, smul_zero]

/-- Integrating over the frontier of a full-dimensional open simplex amounts to summing
the integrals over its closed facets, since their overlaps have zero surface measure. -/
theorem setIntegral_frontier_interior_closedInterior_eq_sum [NeZero n] (hrank : finrank ℝ E = n)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    (hf : IntegrableOn f (frontier (interior K.closedInterior)) μHE[n - 1]) :
    ∫ x in frontier (interior K.closedInterior), f x ∂μHE[n - 1] =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior, f x ∂μHE[n - 1] := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hrank.symm ▸ NeZero.pos n)
  have hK := K.affineSpan_eq_top hrank
  have hdisj : Pairwise (AEDisjoint μHE[n - 1] on fun i => (K.faceOpposite i).closedInterior) :=
    fun i j hij => by
      refine measure_mono_null ?_
        (K.euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero hK hij)
      exact fun x hx => ⟨K.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK hx.1,
        K.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK hx.2⟩
  rw [K.frontier_interior_closedInterior hK] at hf ⊢
  rw [integral_iUnion_ae (fun i =>
    (K.faceOpposite i).isCompact_closedInterior.measurableSet.nullMeasurableSet) hdisj hf,
    tsum_fintype]

/-- On a full-dimensional simplex in a real inner product space, normalized Hausdorff
measure on the closed simplex equals volume restricted to the open cell. -/
@[simp]
theorem restrict_euclideanHausdorffMeasure_closedInterior_eq_restrict_volume_cellOpen
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {n : ℕ} (K : Simplex ℝ F n) (hF : finrank ℝ F = n) :
    (μHE[n] : Measure F).restrict K.closedInterior = volume.restrict (K.cellOpen : Set F) := by
  have hvol : (μHE[n] : Measure F) = volume := by
    simpa only [hF] using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := F))
  rw [hvol, K.coe_cellOpen]
  exact K.convex_closedInterior.restrict_eq_restrict_interior volume

end Affine.Simplex
