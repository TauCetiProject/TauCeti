/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Projection
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Schatten gauges of projections and identities

An orthogonal projection onto a subspace of dimension `k` has approximation numbers `1` below `k`
and `0` from `k` on (`Submodule.singularValue_starProjection`), and the identity of a space of
dimension `k` likewise (`ContinuousLinearMap.singularValue_id`). Hence their extended Schatten
gauges (`TauCeti.schattenGauge`) are `k^(1/p)` for `p < ∞`, and `1` (or `0` when `k = 0`) at
`p = ∞` (`TauCeti.schattenGauge_eq_of_singularValue_eq_ite`). In particular a rank-one orthogonal
projection has gauge `1` for every `p` (`TauCeti.schattenGauge_starProjection_of_finrank_eq_one`):
the approximation numbers are indexed from `0`, so `a₀ = 1`.

On an infinite-dimensional space every approximation number of the identity is `1`, so its gauge
is `∞` for every `p`, including `p = ∞`, where the identity is not compact
(`TauCeti.schattenGauge_id_of_not_finiteDimensional`): the compact endpoint of the scale is the
compact operators, not all bounded operators.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

noncomputable section

open Filter ContinuousLinearMap Module
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- An operator whose approximation numbers are `1` below `k` and `0` from `k` on has extended
Schatten gauge `k^(1/p)` for `p < ∞`, and `1` (or `0` if `k = 0`) at `p = ∞`. -/
theorem schattenGauge_eq_of_singularValue_eq_ite {X : E →L[𝕜] F} {k : ℕ}
    (hX : ∀ n, X.singularValue n = if n < k then 1 else 0) :
    schattenGauge p X =
      if p = ∞ then (if 0 < k then 1 else 0) else (k : ℝ≥0∞) ^ (1 / p.toReal) := by
  split_ifs with hp' hk
  · subst hp'
    have hc : IsCompactOperator X := by
      refine isCompactOperator_of_tendsto_singularValue (tendsto_atTop_of_eventually_const
        (i₀ := k) fun n hn ↦ ?_)
      rw [hX n, ite_eq_right (not_lt.2 hn)]
    rw [schattenGauge_top_of_isCompactOperator hc, eNorm_eq_nnNorm, ← singularValue_zero, hX 0,
      ite_eq_left hk, ENNReal.coe_one]
  · subst hp'
    have hc : IsCompactOperator X := by
      refine isCompactOperator_of_tendsto_singularValue (tendsto_atTop_of_eventually_const
        (i₀ := k) fun n hn ↦ ?_)
      rw [hX n, ite_eq_right (not_lt.2 hn)]
    rw [schattenGauge_top_of_isCompactOperator hc, eNorm_eq_nnNorm, ← singularValue_zero, hX 0,
      ite_eq_right hk, ENNReal.coe_zero]
  · have hr : 0 < p.toReal :=
      zero_lt_one.trans_le ((ENNReal.dichotomy p).resolve_left hp')
    rw [schattenGauge_eq_tsum_of_ne_top p hp']
    congr 1
    rw [tsum_eq_sum (s := Finset.range k) fun n hn ↦ by
      rw [hX n, ite_eq_right (by simpa using hn), ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hr]]
    rw [Finset.sum_congr rfl fun n hn ↦ by
      rw [hX n, ite_eq_left (Finset.mem_range.1 hn), ENNReal.coe_one, ENNReal.one_rpow]]
    simp

/-- An operator all of whose approximation numbers are `1` has infinite extended Schatten gauge
for every `p`. -/
theorem schattenGauge_eq_top_of_singularValue_eq_one {X : E →L[𝕜] F}
    (hX : ∀ n, X.singularValue n = 1) : schattenGauge p X = ∞ := by
  by_cases hp' : p = ∞
  · subst hp'
    refine schattenGauge_top_of_not_isCompactOperator fun hc ↦ ?_
    have h := hc.tendsto_singularValue
    rw [show X.singularValue = fun _ ↦ 1 from funext hX] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · have hr : 0 < p.toReal :=
      zero_lt_one.trans_le ((ENNReal.dichotomy p).resolve_left hp')
    rw [schattenGauge_eq_tsum_of_ne_top p hp']
    simp only [hX, ENNReal.coe_one, ENNReal.one_rpow, ENNReal.tsum_one,
      ENat.card_eq_top_of_infinite, ENat.toENNReal_top]
    exact ENNReal.top_rpow_of_pos (by positivity)

/-- The extended Schatten gauge of the orthogonal projection onto a finite-dimensional subspace
of dimension `k` is `k^(1/p)` for `p < ∞`, and `1` (or `0` if `k = 0`) at `p = ∞`. -/
theorem schattenGauge_starProjection (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] :
    schattenGauge p U.starProjection =
      if p = ∞ then (if 0 < finrank 𝕜 U then 1 else 0)
      else (finrank 𝕜 U : ℝ≥0∞) ^ (1 / p.toReal) :=
  schattenGauge_eq_of_singularValue_eq_ite p fun n ↦ by
    simp only [Submodule.singularValue_starProjection, ← finrank_eq_rank, Nat.cast_lt]

/-- A rank-one orthogonal projection has extended Schatten gauge `1` for every `p`. -/
theorem schattenGauge_starProjection_of_finrank_eq_one (U : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 U] (hU : finrank 𝕜 U = 1) : schattenGauge p U.starProjection = 1 := by
  rw [schattenGauge_starProjection, hU]
  simp

/-- On a finite-dimensional space of dimension `k`, the identity has extended Schatten gauge
`k^(1/p)` for `p < ∞`, and `1` (or `0` if `k = 0`) at `p = ∞`. -/
theorem schattenGauge_id_of_finiteDimensional [FiniteDimensional 𝕜 E] :
    schattenGauge p (ContinuousLinearMap.id 𝕜 E) =
      if p = ∞ then (if 0 < finrank 𝕜 E then 1 else 0)
      else (finrank 𝕜 E : ℝ≥0∞) ^ (1 / p.toReal) :=
  schattenGauge_eq_of_singularValue_eq_ite p (singularValue_id_of_finiteDimensional)

/-- **The compact endpoint.** On an infinite-dimensional space, the identity has extended
Schatten gauge `∞` for every `p`, including `p = ∞`. -/
theorem schattenGauge_id_of_not_finiteDimensional (hE : ¬FiniteDimensional 𝕜 E) :
    schattenGauge p (ContinuousLinearMap.id 𝕜 E) = ∞ :=
  schattenGauge_eq_top_of_singularValue_eq_one p fun n ↦ by
    rw [singularValue_id, ite_eq_left]
    exact (Cardinal.natCast_lt_aleph0 (n := n)).trans_le
      (not_lt.1 fun h ↦ hE (Module.rank_lt_aleph0_iff.1 h))

end TauCeti
