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
times the frequency in the first, uniformly over the compact set. Conditions on covectors stated
through their frequencies in several charts, such as conic cutoffs read in the charts of an atlas,
are compared in this way.

## Main results

* `TauCeti.exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul`: a nonzero covector,
  scaled by a large `t > 0`, has frequencies of norm greater than `R` in finitely many given
  charts.
* `TauCeti.exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul`: over a compact set in the
  sources of two charts, the frequency of a covector in one chart is bounded by a constant times
  its frequency in the other.
* `TauCeti.exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul_of_finite`: one constant
  serves for finitely many pairs of charts, over the intersections of compact sets in their
  sources.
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

/-- **Frequencies in two charts are comparable on compact sets.** Let `K` be a compact set in the
sources of two charts `e₁`, `e₂` of the `C¹` maximal atlas of a manifold modelled on a
finite-dimensional real inner product space `E`. There is a constant `C` such that for every
`x ∈ K` and every covector `ξ ∈ T*ₓM`, the frequency of `ξ` in `e₂` has norm at most `C` times the
norm of its frequency in `e₁`. -/
theorem exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] {e₁ e₂ : OpenPartialHomeomorph M E}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {K : Set M} (hK : IsCompact K)
    (hK₁ : K ⊆ e₁.source) (hK₂ : K ⊆ e₂.source) :
    ∃ C, ∀ x ∈ K, ∀ ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ,
      ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e₂ x).inverse)‖ ≤
        C * ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e₁ x).inverse)‖ := by
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_rpow_le he₁ he₂ hK hK₁ hK₂ 1
  refine ⟨C, fun x hx ξ ↦ ?_⟩
  -- Write `ξ = ⟪v, ·⟫ ∘ de₁ₓ` for its frequency `v` in `e₁`, and scale `v` to a unit vector.
  obtain ⟨v, rfl⟩ : ∃ v : E, (innerSL ℝ v).comp (mvfderiv 𝓘(ℝ, E) e₁ x) = ξ :=
    ⟨_, innerSL_toDual_symm_comp_inverse_mvfderiv he₁ (hK₁ hx) ξ⟩
  rw [toDual_symm_innerSL_comp_mvfderiv_comp_inverse he₁ (hK₁ hx)]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu := hC x hx (‖v‖⁻¹ • v) (norm_smul_inv_norm hv)
  rw [Real.rpow_one, map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
    map_smul, norm_smul, norm_inv, norm_norm] at hu
  rwa [inv_mul_le_iff₀ (norm_pos_iff.2 hv), mul_comm] at hu

/-- **Frequencies in finitely many charts are uniformly comparable.** Let `eᵢ` and `fₖ` be finitely
many charts of the `C¹` maximal atlas of a Hausdorff manifold modelled on a finite-dimensional real
inner product space, with compact sets `Kᵢ ⊆ eᵢ.source` and `Lₖ ⊆ fₖ.source`. There is one constant
`C` such that for all `i`, `k`, every `x ∈ Kᵢ ∩ Lₖ` and every covector `ξ ∈ T*ₓM`, the frequency of
`ξ` in `fₖ` has norm at most `C` times the norm of its frequency in `eᵢ`. -/
theorem exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul_of_finite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] {ι ι' : Type*} [Finite ι] [Finite ι']
    {e : ι → OpenPartialHomeomorph M E} {f : ι' → OpenPartialHomeomorph M E}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hf : ∀ k, f k ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {K : ι → Set M} {L : ι' → Set M}
    (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).source) (hL : ∀ k, IsCompact (L k))
    (hLf : ∀ k, L k ⊆ (f k).source) :
    ∃ C, ∀ i k, ∀ x ∈ K i, x ∈ L k → ∀ ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ,
      ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) (f k) x).inverse)‖ ≤
        C * ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) (e i) x).inverse)‖ := by
  choose C hC using fun i k ↦ exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul
    (he i) (hf k) ((hK i).inter_right (hL k).isClosed) (fun x hx ↦ hKe i hx.1)
    (fun x hx ↦ hLf k hx.2)
  -- The finitely many constants `Cᵢₖ` have a common upper bound.
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (Function.uncurry C)
  exact ⟨B, fun i k x hxK hxL ξ ↦ (hC i k x ⟨hxK, hxL⟩ ξ).trans
    (mul_le_mul_of_nonneg_right (hB ⟨(i, k), rfl⟩) (norm_nonneg _))⟩

end TauCeti
