/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Frequencies of covectors in charts

Let `M` be a manifold modelled on a real Hilbert space `E`, with the trivial model `𝓘(ℝ, E)`. A
covector `ξ ∈ T*ₓM` is read in a chart `e` of the maximal atlas at `x` as its frequency, the vector
of `E` dual to `ξ ∘ (de_x)⁻¹`, which is nonzero when `ξ` is
(`TauCeti.toDual_symm_comp_inverse_mvfderiv_ne_zero`). Scaling `ξ` by `t` scales its frequency by
`t`, so a nonzero covector scaled by a large `t > 0` has frequencies as large as we like in finitely
many charts at once, and two covectors at `x` lie on the same ray exactly when their frequencies
have the same direction.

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

* `TauCeti.toDual_symm_smul_comp_inverse_mvfderiv`: the frequency of `r ξ` is `r` times that of `ξ`.
* `TauCeti.inv_norm_smul_toDual_symm_comp_inverse_mvfderiv_eq_iff`: two covectors have frequencies
  of the same direction if and only if one is a positive multiple of the other.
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

/-- **The frequency of `r ξ`.** Scaling a covector `ξ` at `x` by a real `r` scales its frequency in
`e` by `r`. -/
theorem toDual_symm_smul_comp_inverse_mvfderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (e : OpenPartialHomeomorph M E) {x : M} (r : ℝ) (ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ E).symm ((r • ξ).comp (mvfderiv 𝓘(ℝ, E) e x).inverse) =
      r • (InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e x).inverse) := by
  rw [ContinuousLinearMap.smul_comp, LinearIsometryEquiv.map_smul]

/-- **Rays of covectors in a chart.** In a chart `e` of the `C¹` maximal atlas of a manifold
modelled on a real Hilbert space, the frequencies of two covectors `ξ`, `ξ₀` at `x` have the same
direction if and only if `ξ` is a positive multiple of `ξ₀`. The direction of the zero vector is
read as `0`. -/
theorem inv_norm_smul_toDual_symm_comp_inverse_mvfderiv_eq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M}
    (hx : x ∈ e.source) {ξ ξ₀ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} :
    ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e x).inverse)‖⁻¹ •
        (InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e x).inverse) =
      ‖(InnerProductSpace.toDual ℝ E).symm (ξ₀.comp (mvfderiv 𝓘(ℝ, E) e x).inverse)‖⁻¹ •
        (InnerProductSpace.toDual ℝ E).symm (ξ₀.comp (mvfderiv 𝓘(ℝ, E) e x).inverse) ↔
      ∃ r : ℝ, 0 < r ∧ ξ = r • ξ₀ := by
  constructor
  · intro h
    have hne {ζ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
        ‖(InnerProductSpace.toDual ℝ E).symm (ζ.comp (mvfderiv 𝓘(ℝ, E) e x).inverse)‖⁻¹ •
          (InnerProductSpace.toDual ℝ E).symm (ζ.comp (mvfderiv 𝓘(ℝ, E) e x).inverse) ≠ 0 :=
      have h₀ := toDual_symm_comp_inverse_mvfderiv_ne_zero he hx hζ
      smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h₀)) h₀
    by_cases hξ : ξ = 0
    · by_cases hξ₀ : ξ₀ = 0
      · exact ⟨1, one_pos, by rw [hξ, hξ₀, smul_zero]⟩
      · exact absurd (h.symm.trans (by simp [hξ])) (hne hξ₀)
    by_cases hξ₀ : ξ₀ = 0
    · exact absurd (h.trans (by simp [hξ₀])) (hne hξ)
    -- The frequencies are nonzero vectors on the same ray, and a covector is determined by its
    -- frequency.
    have h₁ := toDual_symm_comp_inverse_mvfderiv_ne_zero he hx hξ
    have h₀ := toDual_symm_comp_inverse_mvfderiv_ne_zero he hx hξ₀
    obtain ⟨r, hr, hfreq⟩ :=
      ((sameRay_iff_inv_norm_smul_eq_of_ne h₁ h₀).2 h).exists_pos_right h₁ h₀
    refine ⟨r, hr, ?_⟩
    rw [← innerSL_toDual_symm_comp_inverse_mvfderiv he hx ξ, hfreq,
      ← toDual_symm_smul_comp_inverse_mvfderiv, innerSL_toDual_symm_comp_inverse_mvfderiv he hx]
  · rintro ⟨r, hr, rfl⟩
    rw [toDual_symm_smul_comp_inverse_mvfderiv]
    exact NormedSpace.normalize_smul_of_pos hr _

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
    rwa [toDual_symm_smul_comp_inverse_mvfderiv, norm_smul, Real.norm_of_nonneg ht.le]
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
