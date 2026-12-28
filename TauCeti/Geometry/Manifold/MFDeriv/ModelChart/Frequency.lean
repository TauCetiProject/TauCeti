/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Frequencies of covectors in charts

Let `M` be a manifold modelled on a real Hilbert space `E`, with the trivial model `𝓘(ℝ, E)`. A
covector `ξ ∈ T*ₓM` is read in a chart `e` of the maximal atlas at `x` as its frequency, the vector
of `E` dual to `ξ ∘ (de_x)⁻¹`, which is nonzero when `ξ` is
(`TauCeti.toDual_symm_comp_inverse_mvfderiv_ne_zero`). Scaling `ξ` by `t` scales its frequency by
`t`, so a nonzero covector scaled by a large `t > 0` has frequencies as large as we like in finitely
many charts at once.

Arguments about principal symbols use this to pass from statements about large frequencies to
statements about all nonzero covectors, through the homogeneity of principal symbols.

When `E` is finite-dimensional, the frequencies of one covector in two charts are comparable over
a compact set in the sources of both: the frequency in the second chart is at most a constant
times the frequency in the first, uniformly over the compact set
(`TauCeti.exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul` and
`TauCeti.exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul_of_finite`, in the imported
chart module). Conditions on covectors stated through their frequencies in several charts, such as
conic cutoffs read in the charts of an atlas, are compared in this way.

## Main results

* `TauCeti.exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul`: a nonzero covector,
  scaled by a large `t > 0`, has frequencies of norm greater than `R` in finitely many given
  charts.
* `OpenPartialHomeomorph.toDual_symm_neg_comp_mfderiv_symm`: the covector `-ξ` is read in a chart
  as the negative of the reading of `ξ`.
-/

public section

open Filter
open scoped Manifold

namespace TauCeti

/-- **Scaling a covector makes its chart frequencies large.** For finitely many charts `eᵢ` of the
`C¹` maximal atlas of a manifold modelled on a real Hilbert space `E`, a nonzero covector
`ξ ∈ T*ₓM` and a real `R`, there is `t > 0` such that in every chart `eᵢ` whose source contains
`x`, the frequency dual to `(t ξ) ∘ (deᵢ)ₓ⁻¹` has norm greater than `R`. -/
theorem exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] {ι : Type*} [Finite ι]
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {x : M} {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (R : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, x ∈ (e i).source →
      R < ‖(InnerProductSpace.toDual ℝ E).symm
        ((t • ξ).comp (mvfderiv 𝓘(ℝ, E) (e i) x).inverse)‖ := by
  -- The frequency of `t ξ` is `t` times the nonzero frequency of `ξ`, so its norm tends to `∞`.
  refine ((eventually_gt_atTop 0).and (eventually_all.2 fun i ↦ ?_)).exists
  by_cases hx : x ∈ (e i).source
  · have hη := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero (he i) hx hξ)
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_id.atTop_mul_const hη).eventually_gt_atTop R] with t ht htR _
    rwa [ContinuousLinearMap.smul_comp, LinearIsometryEquiv.map_smul, norm_smul,
      Real.norm_of_nonneg ht.le]
  · exact Eventually.of_forall fun _ h ↦ absurd h hx

end TauCeti

namespace OpenPartialHomeomorph

open InnerProductSpace

/-- **The frequency of `-ξ`.** In an open partial homeomorphism `c` into a real Hilbert space, the
covector `-ξ` at `x` is read as the negative of the reading of `ξ`. -/
theorem toDual_symm_neg_comp_mfderiv_symm {H M V : Type*} [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {IV : ModelWithCorners ℝ V H} (c : OpenPartialHomeomorph M V) {x : M}
    (ξ : TangentSpace IV x →L[ℝ] ℝ) :
    (toDual ℝ V).symm ((-ξ) ∘L mfderiv 𝓘(ℝ, V) IV c.symm (c x)) =
      -(toDual ℝ V).symm (ξ ∘L mfderiv 𝓘(ℝ, V) IV c.symm (c x)) :=
  (congrArg _ (ContinuousLinearMap.neg_comp _ _)).trans (map_neg _ _)

end OpenPartialHomeomorph
