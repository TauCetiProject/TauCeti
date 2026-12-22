/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth invertible extensions of positive operator fields

Let `V` be a finite-dimensional inner product space over `𝕜` (`ℝ` or `ℂ`) and `G` a field of
operators on `V`, `C^n` (for some `n ≤ ∞`) on an open subset `U` of a finite-dimensional real normed
space, whose values have positive definite real part: `0 < re ⟪G y v, v⟫` for `y ∈ U` and `v ≠ 0`.
Such a field need not extend beyond `U`, but on every compact `K ⊆ U` it agrees with a field `g`
that is `C^n` on the whole space and invertible everywhere
(`ContDiffOn.exists_contDiff_isInvertible_eqOn`). The field `g = χ G + (1 - χ) 1`, for a smooth
cutoff `0 ≤ χ ≤ 1` equal to `1` near `K` and supported in `U`, is a convex combination of operators
with positive definite real part, so it is injective.

A typical `G` is the Gram operator of a Hermitian metric of a vector bundle read in a frame, times a
positive density, on a chart target. Weights on all of `ℝⁿ` agreeing with it on a relatively compact
chart are what the weighted calculus of symbols consumes.
-/

public section

open Set
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] {n : ℕ∞}

/-- **A `C^n` positive operator field agrees on a compact set with a `C^n` invertible field.**
Let `G` be `C^n` on an open set `U` with `0 < re ⟪G y v, v⟫` for `y ∈ U` and `v ≠ 0`, and let
`K ⊆ U` be compact. Then there is a field `g` of operators on `V`, `C^n` on the whole space and
invertible at every point, equal to `G` on `K`. -/
theorem ContDiffOn.exists_contDiff_isInvertible_eqOn {G : E → V →L[𝕜] V} {U K : Set E}
    (hG : ContDiffOn ℝ n G U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < RCLike.re ⟪G y v, v⟫_𝕜) :
    ∃ g : E → V →L[𝕜] V, ContDiff ℝ n g ∧ (∀ y, (g y).IsInvertible) ∧ EqOn g G K := by
  obtain ⟨χ, hχ, hχr, hχ1, -, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  refine ⟨fun y ↦ χ y • G y + (1 - χ y) • ContinuousLinearMap.id 𝕜 V, ?_, fun y ↦ ?_,
    fun y hy ↦ by simp [(hχ1 y hy).self_of_nhds]⟩
  · -- `χ G` is `C^n` because `χ` is supported in `U`, where `G` is `C^n`.
    have hχn : ContDiff ℝ n χ := hχ.of_le (mod_cast le_top)
    exact (contDiffOn_univ.1 (TauCeti.contDiffOn_smul_of_tsupport_subset hχn.contDiffOn
      (hG.mono inter_subset_right) hU hχU)).add ((contDiff_const.sub hχn).smul contDiff_const)
  -- The real part of `⟪g v, v⟫` is `χ re ⟪G v, v⟫ + (1 - χ) ‖v‖²`, positive for `v ≠ 0`.
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2 <|
    (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv0 ↦ ?_
  obtain ⟨h0, h1⟩ : χ y ∈ Icc 0 1 := hχr ⟨y, rfl⟩
  have hre : RCLike.re ⟪(χ y • G y + (1 - χ y) • ContinuousLinearMap.id 𝕜 V) v, v⟫_𝕜 =
      χ y * RCLike.re ⟪G y v, v⟫_𝕜 + (1 - χ y) * ‖v‖ ^ 2 := by
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      inner_smul_left, map_add, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  have hpos' : 0 < χ y * RCLike.re ⟪G y v, v⟫_𝕜 + (1 - χ y) * ‖v‖ ^ 2 := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add, sub_zero, one_mul]
      exact pow_pos (norm_pos_iff.2 hv0) 2
    · exact add_pos_of_pos_of_nonneg
        (mul_pos h (hpos y (hχU (subset_tsupport _ h.ne')) v hv0))
        (mul_nonneg (sub_nonneg.2 h1) (sq_nonneg _))
  rw [← hre, hv, inner_zero_left, map_zero] at hpos'
  exact hpos'.false
