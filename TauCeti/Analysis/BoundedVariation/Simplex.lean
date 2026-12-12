/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.SurfaceArea
public import TauCeti.Geometry.Euclidean.Altitude
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# The divergence theorem on a simplex

Let `K` be an `n`-simplex spanning a real inner product space `E` of dimension `n ≥ 2`, with
closed facets `Fᵢ` (the closed faces opposite the vertices `vᵢ`) and outward unit facet normals
`nᵢ` (`Affine.Simplex.facetNormal`). For every vector field `u` that is `C¹` near the closed
simplex,

`∫_K div u = ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ dHⁿ⁻¹`,

with the integral on the left over the closed simplex, where `div u = tr (Du)` and
`Hⁿ⁻¹ = μHE[n - 1]` is the normalized `(n - 1)`-dimensional Euclidean Hausdorff measure
(`Affine.Simplex.setIntegral_trace_fderiv_eq_sum_setIntegral_inner`). This is the integration by
parts on a cell behind the degrees of freedom of Raviart–Thomas elements and the conformity of
finite element spaces in `H(div)`.

The proof applies the divergence theorem of a convex set
(`Convex.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`) to the open cell, after
replacing `u` by a compactly supported field equal to it near the closed simplex. The frontier of
the open cell is the union of the closed facets (`Affine.Simplex.frontier_interior_closedInterior`),
and two distinct facets meet in a set of dimension `n - 2`, which is `Hⁿ⁻¹`-null
(`Affine.Simplex.euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero`). Near a point
of `Fᵢ` whose other barycentric coordinates are positive, the open cell is the half-space
`{z | ⟪z - x, nᵢ⟫ < 0}` (`Affine.Simplex.eventually_mem_interior_closedInterior_iff`), so the
outer normal there is `nᵢ`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, §14.2 (the degrees of freedom of Raviart–Thomas elements, which rest on this formula).
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Theorem 15.9 (De Giorgi's structure theorem, through which the formula is proved).
-/

public section

open MeasureTheory Metric Module Set Filter Function TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Affine.Simplex

section Facets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  (K : Simplex ℝ E n) (hK : affineSpan ℝ (range K.points) = ⊤)

include hK

/-- **The cell near a facet is a half-space.** Near a point `x` of the closed facet opposite `vᵢ`
whose other barycentric coordinates are positive, the open cell is the open half-space
`{z | ⟪z - x, nᵢ⟫ < 0}` bounded by the facet. -/
theorem eventually_mem_interior_closedInterior_iff [NeZero n] {i : Fin (n + 1)} {x : E}
    (hx : x ∈ (K.faceOpposite i).closedInterior)
    (hxj : ∀ j, j ≠ i → 0 < (K.affineBasis hK).coord j x) :
    ∀ᶠ z in 𝓝 x, z ∈ interior K.closedInterior ↔ ⟪z - x, K.facetNormal i⟫ < 0 := by
  set b := K.affineBasis hK
  have : FiniteDimensional ℝ E := b.finiteDimensional
  have hxi : b.coord i x = 0 := (K.mem_affineSpan_faceOpposite_iff hK i).1
    ((K.faceOpposite i).closedInterior_subset_affineSpan hx)
  -- The other barycentric coordinates stay positive near `x`.
  have hev : ∀ᶠ z in 𝓝 x, ∀ j, j ≠ i → 0 < b.coord j z := by
    refine eventually_all.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · filter_upwards [(continuous_barycentric_coord b j).continuousAt.eventually
        (lt_mem_nhds (hxj j hj))] with z hz _ using hz
  filter_upwards [hev] with z hz
  -- The `i`-th coordinate is the signed distance to the facet in units of the height.
  have hci : b.coord i z = -⟪z - x, K.facetNormal i⟫ / K.height i := by
    rw [K.coord_affineBasis_eq_inner hK] at hxi ⊢
    rw [div_eq_zero_iff, or_iff_left (K.height_pos i).ne'] at hxi
    rw [vsub_eq_sub] at hxi ⊢
    rw [show K.altitudeFoot i - z = (K.altitudeFoot i - x) - (z - x) by abel, inner_sub_left, hxi,
      zero_sub]
  rw [← K.convexHull_eq_closedInterior, ← K.coe_affineBasis hK, b.interior_convexHull,
    mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · have := h i
    rw [hci, div_pos_iff_of_pos_right (K.height_pos i), neg_pos] at this
    exact this
  · rcases eq_or_ne j i with rfl | hj
    · rw [hci, div_pos_iff_of_pos_right (K.height_pos j), neg_pos]
      exact h
    · exact hz j hj

end Facets

section CodimensionTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} (K : Simplex ℝ E n) (hK : affineSpan ℝ (range K.points) = ⊤)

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

end CodimensionTwo

section DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [NeZero n] (K : Simplex ℝ E n)

/-- On the closed facet opposite `vᵢ`, `Hⁿ⁻¹`-almost every point lies in the reduced boundary of
the open cell, with outer normal the facet normal `nᵢ`. -/
private theorem ae_outerNormal_interior_closedInterior_eq (hrank : finrank ℝ E = n) (hn : 2 ≤ n)
    (i : Fin (n + 1)) :
    ∀ᵐ x ∂μHE[n - 1], x ∈ (K.faceOpposite i).closedInterior →
      outerNormal volume ⊤ (interior K.closedInterior) x = K.facetNormal i := by
  have hK := K.affineSpan_eq_top hrank
  set b := K.affineBasis hK
  have hne : (interior (interior K.closedInterior)).Nonempty := by
    rw [interior_interior]
    exact K.interior_closedInterior_nonempty hrank
  have hred := (K.convex_closedInterior.interior.frontier_inter_ae_eq_reducedBoundary
    (hrank ▸ hn) hne ⊤).mem_iff
  rw [hrank] at hred
  -- Off the codimension-two faces, the other barycentric coordinates are nonzero.
  have hcoord : ∀ᵐ x ∂μHE[n - 1], ∀ j, j ≠ i → ¬(b.coord i x = 0 ∧ b.coord j x = 0) := by
    refine ae_all_iff.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (K.euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero hK hj.symm)]
        with x hx _ using hx
  filter_upwards [hred, hcoord] with x hxred hxc hx
  have hxC := K.closedInterior_faceOpposite_subset_closedInterior i hx
  have hxi : b.coord i x = 0 := (K.mem_affineSpan_faceOpposite_iff hK i).1
    ((K.faceOpposite i).closedInterior_subset_affineSpan hx)
  have hxF : x ∈ frontier (interior K.closedInterior) := by
    rw [K.frontier_interior_closedInterior hK]
    exact mem_iUnion.2 ⟨i, hx⟩
  refine outerNormal_eq_of_eventually_mem_iff_inner_sub_lt (hrank ▸ hn) (K.norm_facetNormal i)
    (hxred.1 ⟨hxF, mem_univ x⟩) (K.eventually_mem_interior_closedInterior_iff hK hx fun j hj => ?_)
  rw [← K.convexHull_eq_closedInterior, ← K.coe_affineBasis hK, b.convexHull_eq_nonneg_coord]
    at hxC
  exact (hxC j).lt_of_ne fun h => hxc j hj ⟨hxi, h.symm⟩

omit [NeZero n] in
/-- The flux density `⟪φ, ν⟫` of a continuous compactly supported field through the frontier of the
open cell, against its outer normal `ν`, is `Hⁿ⁻¹`-integrable on that frontier. -/
private theorem integrableOn_frontier_inner_outerNormal (hrank : finrank ℝ E = n) (hn : 2 ≤ n)
    {φ : E → E} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    IntegrableOn (fun x => ⟪φ x, outerNormal volume ⊤ (interior K.closedInterior) x⟫)
      (frontier (interior K.closedInterior)) μHE[n - 1] := by
  have hconv := K.convex_closedInterior.interior
  have hne : (interior (interior K.closedInterior)).Nonempty := by
    rw [interior_interior]
    exact K.interior_closedInterior_nonempty hrank
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
  have hred := (hconv.frontier_inter_ae_eq_reducedBoundary (hrank ▸ hn) hne ⊤).mem_iff
  rw [hrank] at hred
  refine Measure.integrableOn_of_bounded ?_
    (Measurable.inner hφ.measurable measurable_outerNormal).aestronglyMeasurable (M := M) ?_
  · have hP := hconv.perimeter_eq_euclideanHausdorffMeasure_frontier_of_two_le_finrank
      (hrank ▸ hn) hne
    rw [hrank] at hP
    rw [← hP]
    exact (Convex.perimeter_lt_top hconv K.isBounded_interior_closedInterior).ne
  · rw [ae_restrict_iff' isClosed_frontier.measurableSet]
    filter_upwards [hred] with x hx hxF
    calc ‖⟪φ x, outerNormal volume ⊤ (interior K.closedInterior) x⟫‖
        ≤ ‖φ x‖ * ‖outerNormal volume ⊤ (interior K.closedInterior) x‖ := norm_inner_le_norm _ _
      _ = ‖φ x‖ := by rw [norm_outerNormal (hx.1 ⟨hxF, mem_univ x⟩), mul_one]
      _ ≤ M := hM x

/-- **The divergence theorem on a simplex.** Let `K` be an `n`-simplex in a real inner product
space of dimension `n ≥ 2`. For every vector field `u` that is `C¹` at every point of the closed
simplex, the integral of `div u = tr (Du)` over the closed simplex is the sum over the vertices
`vᵢ` of the flux of `u` through the closed facet opposite `vᵢ`, against its outward unit normal
`nᵢ` and the `(n - 1)`-dimensional Hausdorff measure:

`∫_K div u = ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ dHⁿ⁻¹`. -/
theorem setIntegral_trace_fderiv_eq_sum_setIntegral_inner (hrank : finrank ℝ E = n) (hn : 2 ≤ n)
    {u : E → E} (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior, ⟪u x, K.facetNormal i⟫ ∂μHE[n - 1] := by
  have hK := K.affineSpan_eq_top hrank
  have hne : (interior (interior K.closedInterior)).Nonempty := by
    rw [interior_interior]
    exact K.interior_closedInterior_nonempty hrank
  -- Replace `u` by a compactly supported `C¹` field `φ` equal to it near the closed simplex, and
  -- apply the divergence theorem of the convex open cell.
  obtain ⟨φ, hφ, hφc, hφu⟩ := K.isCompact_closedInterior.exists_contDiff_eventuallyEq 1 hu
  have hGG :=
    K.convex_closedInterior.interior.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal
      (hrank ▸ hn) hne ⊤ hφ hφc (subset_univ _)
  simp only [hrank, Opens.coe_top, inter_univ] at hGG
  have hL : ∫ x in K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) =
      ∫ x in interior K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) := by
    rw [setIntegral_congr_set (interior_ae_eq_of_null_frontier
      (K.convex_closedInterior.addHaar_frontier volume))]
    refine setIntegral_congr_fun K.isCompact_closedInterior.isClosed.measurableSet fun x hx => ?_
    rw [(hφu x hx).fderiv_eq]
  -- The frontier is the union of the facets, which overlap in `Hⁿ⁻¹`-null sets.
  have hFi : ∀ i, (K.faceOpposite i).closedInterior ⊆ {x | (K.affineBasis hK).coord i x = 0} :=
    fun i _ hx => (K.mem_affineSpan_faceOpposite_iff hK i).1
      ((K.faceOpposite i).closedInterior_subset_affineSpan hx)
  have hdisj : Pairwise (AEDisjoint μHE[n - 1] on fun i => (K.faceOpposite i).closedInterior) :=
    fun i j hij => by
      refine measure_mono_null ?_
        (K.euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero hK hij)
      exact fun x hx => ⟨hFi i hx.1, hFi j hx.2⟩
  have hint := K.integrableOn_frontier_inner_outerNormal hrank hn hφ.continuous hφc
  rw [K.frontier_interior_closedInterior hK] at hint
  rw [hL, hGG, K.frontier_interior_closedInterior hK,
    integral_iUnion_ae (fun i => (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet
      |>.nullMeasurableSet) hdisj hint, tsum_fintype]
  -- On each facet the outer normal is the facet normal and `φ = u`.
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_ae
    (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet ?_
  filter_upwards [K.ae_outerNormal_interior_closedInterior_eq hrank hn i] with x hx hxF
  rw [hx hxF, (hφu x (K.closedInterior_faceOpposite_subset_closedInterior i hxF)).eq_of_nhds]

end DivergenceTheorem

end Affine.Simplex
