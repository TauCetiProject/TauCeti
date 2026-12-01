/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension

/-!
# Coordinate projections and the compact endpoint

For a Hilbert basis `b` of `E` and a finite set `s` of indices, the coordinate projection
`b.projection s` has extended Schatten gauge `(s.ncard)^(1/p)` for `p < ∞`
(`HilbertBasis.schattenGauge_projection_of_ne_top`) and `1` at `p = ∞` when `s` is nonempty
(`HilbertBasis.schattenGauge_top_projection`).

For a Hilbert basis `(bⱼ)_{j ∈ ℕ}` of `E`, for instance the standard basis of `ℓ²(ℕ)`, the
coordinate projections `P_k = b.projection (Set.Iio k)` onto the first `k` basis vectors are
finite-rank orthogonal projections increasing strongly to the identity
(`HilbertBasis.tendsto_finiteProjection`). Their extended Schatten gauges are
`‖P_k‖_p = k^(1/p)` for `p < ∞`, which tends to `∞ = ‖1‖_p`
(`HilbertBasis.schattenGauge_projection_Iio_of_ne_top`,
`HilbertBasis.tendsto_schattenGauge_projection_Iio`), and `‖P_k‖_∞ = 1` for `k ≥ 1`
(`HilbertBasis.schattenGauge_top_projection_Iio`), while the identity, which is not compact,
has `‖1‖_∞ = ∞`.

So the compression bound `‖X‖_p ≤ liminf ‖P_k X P_k‖_p` stops at `p < ∞`: on an
infinite-dimensional space it fails at `p = ∞` for `X = 1` and every family of finite-rank
orthogonal projections (`TauCeti.not_schattenGauge_top_id_le_liminf`), in particular for the
coordinate projections (`HilbertBasis.not_schattenGauge_top_id_le_liminf_projection_Iio`).
-/

public section

noncomputable section

open Filter Module
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **The compression bound stops at `p < ∞`.** On an infinite-dimensional space, the identity
has extended Schatten `∞`-gauge `∞`, while its compressions `P_i 1 P_i` by orthogonal
projections onto finite-dimensional subspaces have `∞`-gauge at most `1`; so
`‖1‖_∞ ≤ liminf ‖P_i 1 P_i‖_∞` fails along every nontrivial filter. -/
theorem not_schattenGauge_top_id_le_liminf (hE : ¬FiniteDimensional 𝕜 E) {ι : Type*}
    {l : Filter ι} [l.NeBot] (U : ι → Submodule 𝕜 E) [∀ i, FiniteDimensional 𝕜 (U i)] :
    ¬schattenGauge ∞ (ContinuousLinearMap.id 𝕜 E) ≤
      liminf (fun i ↦ schattenGauge ∞
        ((U i).starProjection.comp ((ContinuousLinearMap.id 𝕜 E).comp (U i).starProjection)))
        l := by
  rw [schattenGauge_id_of_not_finiteDimensional ∞ hE, top_le_iff]
  intro h
  have hle : liminf (fun i ↦ schattenGauge ∞
      ((U i).starProjection.comp ((ContinuousLinearMap.id 𝕜 E).comp (U i).starProjection)))
      l ≤ 1 := by
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨i, hi⟩ := hb.exists
    refine hi.trans ?_
    rw [ContinuousLinearMap.id_comp, Submodule.starProjection_comp_starProjection_of_le le_rfl]
    exact schattenGauge_top_starProjection_le_one (U i)
  rw [h] at hle
  exact ENNReal.top_ne_one (le_antisymm hle le_top)

end TauCeti

namespace HilbertBasis

open TauCeti

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

section Finite

variable (b : HilbertBasis ι 𝕜 E)

/-- For `p < ∞`, the coordinate projection onto a finite set `s` of basis vectors of a Hilbert
basis has extended Schatten `p`-gauge `(s.ncard)^(1/p)`. -/
theorem schattenGauge_projection_of_ne_top (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ∞) (s : Set ι)
    [Finite s] : schattenGauge p (b.projection s) = (s.ncard : ℝ≥0∞) ^ (1 / p.toReal) := by
  rw [projection_eq_starProjection_of_finite, schattenGauge_starProjection, finrank_span_image]
  simp only [hp', ↓reduceIte]

/-- The coordinate projection onto a finite nonempty set `s` of basis vectors of a Hilbert basis
has extended Schatten `∞`-gauge `1`. -/
theorem schattenGauge_top_projection {s : Set ι} [Finite s] (hs : s.Nonempty) :
    schattenGauge ∞ (b.projection s) = 1 := by
  rw [projection_eq_starProjection_of_finite, schattenGauge_starProjection, finrank_span_image]
  simp only [↓reduceIte, (Set.ncard_pos s.toFinite).2 hs]

end Finite

variable (b : HilbertBasis ℕ 𝕜 E)

/-- For `p < ∞`, the coordinate projection onto the first `k` vectors of a Hilbert basis has
extended Schatten `p`-gauge `k^(1/p)`. -/
theorem schattenGauge_projection_Iio_of_ne_top (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ∞)
    (k : ℕ) : schattenGauge p (b.projection (Set.Iio k)) = (k : ℝ≥0∞) ^ (1 / p.toReal) := by
  rw [schattenGauge_projection_of_ne_top b p hp', Set.ncard_Iio_nat]

/-- For `k ≥ 1`, the coordinate projection onto the first `k` vectors of a Hilbert basis has
extended Schatten `∞`-gauge `1`. -/
theorem schattenGauge_top_projection_Iio {k : ℕ} (hk : 0 < k) :
    schattenGauge ∞ (b.projection (Set.Iio k)) = 1 :=
  b.schattenGauge_top_projection ⟨0, hk⟩

/-- For `p < ∞`, the extended Schatten `p`-gauges `k^(1/p)` of the coordinate projections onto
the first `k` basis vectors tend to `∞`, the gauge of the identity. -/
theorem tendsto_schattenGauge_projection_Iio (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ∞) :
    Tendsto (fun k ↦ schattenGauge p (b.projection (Set.Iio k))) atTop (𝓝 ∞) := by
  have hq : 0 < 1 / p.toReal :=
    one_div_pos.2 (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp')
  simp only [b.schattenGauge_projection_Iio_of_ne_top p hp']
  exact (ENNReal.tendsto_rpow_at_top hq).comp (ENNReal.tendsto_nat_nhds_top)

/-- **The compression bound fails at `p = ∞` for the coordinate projections.** The coordinate
projections `P_k` onto the first `k` basis vectors increase strongly to the identity
(`HilbertBasis.tendsto_finiteProjection`), but `‖1‖_∞ = ∞` while `‖P_k 1 P_k‖_∞ ≤ 1`. -/
theorem not_schattenGauge_top_id_le_liminf_projection_Iio :
    ¬schattenGauge ∞ (ContinuousLinearMap.id 𝕜 E) ≤
      liminf (fun k ↦ schattenGauge ∞ ((b.projection (Set.Iio k)).comp
        ((ContinuousLinearMap.id 𝕜 E).comp (b.projection (Set.Iio k))))) atTop := by
  simp only [projection_eq_starProjection_of_finite]
  exact not_schattenGauge_top_id_le_liminf (b.infinite_iff_not_finiteDimensional.1 inferInstance)
    (fun k ↦ Submodule.span 𝕜 (b '' Set.Iio k))

end HilbertBasis
