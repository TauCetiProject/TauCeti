/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Nonlinear
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Plum's existence theorem for compact perturbations

Let `X` and `Y` be real Banach spaces, `L₀ : X →L[ℝ] Y` bijective and `N : X → Y` a compact map:
continuous, with relatively compact images of bounded sets (`TauCeti.IsCompactMap`). For
`F = L₀ + N`, an approximate zero `ω`, `L = L₀ + N'(ω)` and `0 ≤ α`, suppose that `‖F ω‖ ≤ δ` and
`‖v‖ ≤ K ‖L v‖` for all `v`. Plum's theorem turns a verified inequality `δ ≤ α / K - G(α)`, with
`G` a bound for the linearization remainder of `N`, into the existence of a zero of `F` in the
closed ball of radius `α` about `ω`. Unlike the dense-range case
(`TauCeti.exists_zero_of_plum_denseRange`), no contraction is needed: the zero is `ω + v` for a
fixed point `v` of the Newton-type map `v ↦ -L⁻¹ (F ω + N(ω + v) - N ω - N'(ω) v)`, which has one
by Schauder's theorem.

## Main results

* `TauCeti.IsCompactMap.exists_mem_closedBall_add_eq_zero`: if `N'` is a compact operator,
  `L = L₀ + N'` satisfies `‖v‖ ≤ K ‖L v‖` for all `v`, and `K ‖L₀ ω + N(ω + v) - N' v‖ ≤ α` for
  `‖v‖ ≤ α`, where `0 ≤ α`, then `L₀ + N` has a zero in the closed ball of radius `α` about `ω`.
* `TauCeti.exists_zero_of_plum_remainder`: **Plum's theorem with a remainder majorant.** If
  `‖N(ω + v) - N ω - N'(ω) v‖ ≤ G(‖v‖)` for `‖v‖ ≤ α`, with `G` nondecreasing on `[0, α]`, and
  `δ ≤ α / K - G(α)`, then `L₀ u + N u = 0` for some `u` with `‖u - ω‖ ≤ α`.
* `TauCeti.exists_zero_of_plum_compact`: **Plum's theorem, compact case.** If `N` is
  differentiable on the closed ball, `‖N'(ω + v) - N'(ω)‖ ≤ g(‖v‖)` there, with `g` nondecreasing
  on `[0, α]`, and `δ ≤ α / K - ∫₀^α g`, then `L₀ + N` has a zero `u` with `‖u - ω‖ ≤ α`, and
  `L₀ + N'(u)` is bijective when `K g(α) < 1`.

The bijectivity of `L = L₀ + N'(ω)` follows from `‖v‖ ≤ K ‖L v‖`: `N'(ω)` is compact
(`TauCeti.IsCompactMap.isCompactOperator_fderiv`), so `L` is an injective compact perturbation of an
invertible operator
(`ContinuousLinearMap.isInvertible_add_of_isCompactOperator_of_forall_norm_le`).

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer, 2019, §6.1, Theorem 6.2 (case (1)),
  Remark 6.3 and Theorem 6.4; Definition 12.3, p. 425 (compact maps).
* M. Plum, *Computer-assisted proofs for semilinear elliptic boundary value problems*,
  Japan J. Indust. Appl. Math. 26 (2009), 419–442, Theorem 1.
-/

public section

open Metric Set Filter Topology

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace IsCompactMap

variable {N : X → Y}

/-- **Zeros of compact perturbations.** Let `L₀` be bijective, `N` a compact map, `N'` a
compact operator, for instance the derivative of `N` at `ω`, and `‖v‖ ≤ K ‖L₀ v + N' v‖` for all
`v`. If `0 ≤ α` and `K ‖L₀ ω + N(ω + v) - N' v‖ ≤ α` for `‖v‖ ≤ α`, then `L₀ u + N u = 0` for
some `u` with `‖u - ω‖ ≤ α`. The zero is `ω + v` for a fixed point `v` of the map
`v ↦ -(L₀ + N')⁻¹ (L₀ ω + N(ω + v) - N' v)`, which has one by Schauder's theorem. -/
theorem exists_mem_closedBall_add_eq_zero [CompleteSpace X] [CompleteSpace Y] {L₀ : X →L[ℝ] Y}
    (hL₀ : Function.Bijective L₀) (hN : IsCompactMap N) {ω : X} {N' : X →L[ℝ] Y}
    (hN' : IsCompactOperator N') {K α : ℝ} (hα : 0 ≤ α) (hKL : ∀ v, ‖v‖ ≤ K * ‖L₀ v + N' v‖)
    (hT : ∀ v, ‖v‖ ≤ α → K * ‖L₀ ω + N (ω + v) - N' v‖ ≤ α) :
    ∃ u ∈ closedBall ω α, L₀ u + N u = 0 := by
  -- `L = L₀ + N'` is invertible, with `‖L⁻¹ y‖ ≤ K ‖y‖`
  have hLi : (L₀ + N').IsInvertible :=
    ContinuousLinearMap.isInvertible_add_of_isCompactOperator_of_forall_norm_le hL₀ hN' hKL
  have hinv (y : Y) : ‖(L₀ + N').inverse y‖ ≤ K * ‖y‖ :=
    ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le hLi.bijective.2 hKL y
  set T : X → X := fun v ↦ -(L₀ + N').inverse (L₀ ω + N (ω + v) - N' v)
  have hTc : Continuous T := by
    refine ((L₀ + N').inverse.continuous.comp ?_).neg
    exact (continuous_const.add (hN.continuous.comp (continuous_const.add continuous_id))).sub
      N'.continuous
  have hTmaps : MapsTo T (closedBall 0 α) (closedBall 0 α) := fun v hv ↦ by
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_neg]
    exact (hinv _).trans (hT v hv)
  -- the image of `T` lies in the continuous image of a product of two compact sets
  have hK₁ := hN.isCompact_closure_image (isBounded_closedBall (x := ω) (r := α))
  have hK₂ := hN'.isCompact_closure_image_closedBall α
  have hTK : IsCompact (closure (T '' closedBall 0 α)) := by
    refine ((hK₁.prod hK₂).image (f := fun p : Y × Y ↦ -(L₀ + N').inverse (L₀ ω + p.1 - p.2))
      (by fun_prop)).closure_of_subset ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(N (ω + v), N' v), ⟨subset_closure ⟨ω + v, ?_, rfl⟩, subset_closure ⟨v, hv, rfl⟩⟩,
      rfl⟩
    simpa [mem_closedBall_iff_norm] using hv
  obtain ⟨v, hv, hfix⟩ := schauderFixedPoint_closedConvex_continuousOn isClosed_closedBall
    (convex_closedBall 0 α) ⟨0, mem_closedBall_self hα⟩ hTc.continuousOn hTmaps hTK
  refine ⟨ω + v, by simpa [mem_closedBall_iff_norm] using hv, ?_⟩
  -- from `v = T v`: `(L₀ + N') v = -(L₀ ω + N (ω + v) - N' v)`
  have hLv : (L₀ + N') (T v) = -(L₀ ω + N (ω + v) - N' v) := by
    simp only [T, map_neg, hLi.self_apply_inverse]
  rw [hfix.eq, add_apply] at hLv
  have hsplit : L₀ (ω + v) + N (ω + v) = (L₀ v + N' v) + (L₀ ω + N (ω + v) - N' v) := by
    rw [map_add]
    abel
  rw [hsplit, hLv, neg_add_cancel]

end IsCompactMap

/-- **Plum's theorem with a remainder majorant.** For `F = L₀ + N` with `L₀` bijective and `N` a
compact map with derivative `N'` at `ω`, let `‖F ω‖ ≤ δ`, `‖v‖ ≤ K ‖L₀ v + N' v‖` for all `v`, and
`‖N(ω + v) - N ω - N' v‖ ≤ G(‖v‖)` for `‖v‖ ≤ α`, with `G` nondecreasing on `[0, α]`. If
`0 ≤ α` and `δ ≤ α / K - G(α)`, then `F u = 0` for some `u` with `‖u - ω‖ ≤ α`.
See Nakao, Plum and Watanabe, Theorem 6.4. -/
theorem exists_zero_of_plum_remainder [CompleteSpace X] [CompleteSpace Y] (L₀ : X →L[ℝ] Y)
    (hL₀ : Function.Bijective L₀) (N : X → Y) (hN : IsCompactMap N) (ω : X) (N' : X →L[ℝ] Y)
    (hN' : HasFDerivAt N N' ω) (G : ℝ → ℝ) {K δ α : ℝ} (hα : 0 ≤ α)
    (hG : MonotoneOn G (Icc 0 α)) (hδ : ‖L₀ ω + N ω‖ ≤ δ) (hKL : ∀ v, ‖v‖ ≤ K * ‖L₀ v + N' v‖)
    (hrem : ∀ v, ‖v‖ ≤ α → ‖N (ω + v) - N ω - N' v‖ ≤ G ‖v‖) (hαδ : δ ≤ α / K - G α) :
    ∃ u ∈ Metric.closedBall ω α, L₀ u + N u = 0 := by
  refine hN.exists_mem_closedBall_add_eq_zero hL₀ (hN.isCompactOperator_fderiv hN') hα hKL
    fun v hv ↦ ?_
  have hle : ‖L₀ ω + N (ω + v) - N' v‖ ≤ δ + G α :=
    calc ‖L₀ ω + N (ω + v) - N' v‖ = ‖(L₀ ω + N ω) + (N (ω + v) - N ω - N' v)‖ := by
          congr 1
          abel
      _ ≤ δ + G α := (norm_add_le _ _).trans (add_le_add hδ ((hrem v hv).trans
          (hG ⟨norm_nonneg v, hv⟩ ⟨hα, le_rfl⟩ hv)))
  -- for `K ≤ 0` the bound is trivial; for `0 < K` it is `δ ≤ α / K - G(α)`
  rcases le_or_gt K 0 with hK | hK
  · exact (mul_nonpos_of_nonpos_of_nonneg hK (norm_nonneg _)).trans hα
  · rw [le_sub_iff_add_le, le_div_iff₀ hK] at hαδ
    nlinarith

/-- **Plum's theorem, compact case.** For `F = L₀ + N` with `L₀` bijective and `N` a compact map
differentiable on the closed ball of radius `α` about `ω`, let `‖F ω‖ ≤ δ`,
`‖v‖ ≤ K ‖L₀ v + N'(ω) v‖` for all `v`, and `‖N'(ω + v) - N'(ω)‖ ≤ g(‖v‖)` for `‖v‖ ≤ α`, with
`g` nondecreasing on `[0, α]`. If `0 ≤ α` and `δ ≤ α / K - ∫₀^α g`, then `F u = 0` for some `u`
with `‖u - ω‖ ≤ α`, and `F'(u) = L₀ + N'(u)` is bijective when `K g(α) < 1`.
See Nakao, Plum and Watanabe, Theorem 6.2 (case (1)) and Remark 6.3. -/
theorem exists_zero_of_plum_compact [CompleteSpace X] [CompleteSpace Y] (L₀ : X →L[ℝ] Y)
    (hL₀ : Function.Bijective L₀) (N : X → Y) (hN : IsCompactMap N)
    (ω : X) (g : ℝ → ℝ) {K δ α : ℝ} (hα : 0 ≤ α)
    (hNd : ∀ z ∈ closedBall ω α, DifferentiableAt ℝ N z) (hg : MonotoneOn g (Icc 0 α))
    (hδ : ‖L₀ ω + N ω‖ ≤ δ)
    (hKL : ∀ v, ‖v‖ ≤ K * ‖L₀ v + fderiv ℝ N ω v‖)
    (hgN : ∀ v, ‖v‖ ≤ α → ‖fderiv ℝ N (ω + v) - fderiv ℝ N ω‖ ≤ g ‖v‖)
    (hαδ : δ ≤ α / K - ∫ t in (0 : ℝ)..α, g t) :
    ∃ u ∈ Metric.closedBall ω α, L₀ u + N u = 0 ∧
      (K * g α < 1 → Function.Bijective (L₀ + fderiv ℝ N u)) := by
  have hN' := (hNd ω (mem_closedBall_self hα)).hasFDerivAt
  -- the constant `∫₀^α g` majorizes the remainder on the closed ball
  have hrem (v : X) (hv : ‖v‖ ≤ α) :
      ‖N (ω + v) - N ω - fderiv ℝ N ω v‖ ≤ ∫ t in (0 : ℝ)..α, g t := by
    simpa only [add_sub_cancel_left] using norm_sub_sub_fderiv_le_integral_of_mem_closedBall hg hNd
      hgN (x := ω + v) (by simpa [mem_closedBall_iff_norm] using hv)
  obtain ⟨u, hu, hFu⟩ := exists_zero_of_plum_remainder L₀ hL₀ N hN ω (fderiv ℝ N ω)
    hN' (fun _ ↦ ∫ t in (0 : ℝ)..α, g t) hα monotoneOn_const hδ hKL hrem hαδ
  refine ⟨u, hu, hFu, fun hKg ↦ ?_⟩
  -- `F'(u)` is within `g(α)` of `F'(ω)`, which is invertible with `‖F'(ω)⁻¹‖ ≤ K`
  have hLi : (L₀ + fderiv ℝ N ω).IsInvertible :=
    ContinuousLinearMap.isInvertible_add_of_isCompactOperator_of_forall_norm_le hL₀
      (hN.isCompactOperator_fderiv hN') hKL
  have hdiff : ‖(L₀ + fderiv ℝ N u) - (L₀ + fderiv ℝ N ω)‖ ≤ g α := by
    simpa only [add_sub_add_left_eq_sub] using norm_fderiv_sub_le_of_mem_closedBall hg hgN hu
  refine (ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt hLi.bijective.2 hKL ?_).bijective
  rcases le_or_gt K 0 with hK | hK
  · exact (mul_nonpos_of_nonpos_of_nonneg hK (norm_nonneg _)).trans_lt one_pos
  · exact (mul_le_mul_of_nonneg_left hdiff hK.le).trans_lt hKg

end TauCeti
