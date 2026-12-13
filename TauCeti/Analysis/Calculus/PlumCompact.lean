/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Plum's existence theorem for compact perturbations

Let `X` and `Y` be real Banach spaces, `L₀ : X →L[ℝ] Y` bijective and `N : X → Y` a compact map:
continuous, with relatively compact images of bounded sets (`TauCeti.IsCompactMap`). For
`F = L₀ + N`, an approximate zero `ω` and `L = L₀ + N'(ω)`, suppose that `‖F ω‖ ≤ δ` and
`‖v‖ ≤ K ‖L v‖` for all `v`. Plum's theorem turns a verified inequality `δ ≤ α / K - G(α)`, with
`G` a bound for the linearization remainder of `N`, into the existence of a zero of `F` in the
closed ball of radius `α` about `ω`. Unlike the dense-range case
(`TauCeti.exists_zero_of_plum_denseRange`), no contraction is needed: the zero is a fixed point of
the Newton-type map `v ↦ -L⁻¹ (F ω + N(ω + v) - N ω - N'(ω) v)` given by Schauder's theorem.

## Main definitions

* `TauCeti.IsCompactMap N`: `N` is continuous and maps bounded sets to relatively compact sets.

## Main results

* `TauCeti.IsCompactMap.isCompactOperator_fderiv`: the derivative of a compact map with values in
  a Banach space is a compact operator.
* `TauCeti.IsCompactMap.exists_mem_closedBall_add_eq_zero`: if `L = L₀ + N'(ω)` satisfies
  `‖v‖ ≤ K ‖L v‖` and the Newton-type map sends the closed ball of radius `α` into itself, then
  `L₀ + N` has a zero in the closed ball of radius `α` about `ω`.
* `TauCeti.exists_zero_of_plum_remainder`: **Plum's theorem with a remainder majorant.** If
  `‖N(ω + v) - N ω - N'(ω) v‖ ≤ G(‖v‖)` for `‖v‖ ≤ α`, with `G` nondecreasing on `[0, α]`, and
  `δ ≤ α / K - G(α)`, then `L₀ u + N u = 0` for some `u` with `‖u - ω‖ ≤ α`.
* `TauCeti.exists_zero_of_plum_compact`: **Plum's theorem, compact case.** If `N` is
  differentiable on the closed ball, `‖N'(ω + v) - N'(ω)‖ ≤ g(‖v‖)` there, with `g` nondecreasing
  on `[0, α]`, and `δ ≤ α / K - ∫₀^α g`, then `L₀ + N` has a zero `u` with `‖u - ω‖ ≤ α`, and
  `L₀ + N'(u)` is bijective when `K g(α) < 1`.

The bijectivity of `L = L₀ + N'(ω)` follows from `‖v‖ ≤ K ‖L v‖`: `N'(ω)` is compact, so `L` is
an injective compact perturbation of an invertible operator
(`ContinuousLinearMap.IsInvertible.isInvertible_add_of_isCompactOperator_of_injective`).

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer, 2019, §6.1, Theorem 6.2 and Remark 6.3.
* M. Plum, *Computer-assisted proofs for semilinear elliptic boundary value problems*,
  Japan J. Indust. Appl. Math. 26 (2009), 419–442, Theorem 1.
-/

public section

open Metric Set Filter Topology

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- A compact map: continuous, and sending bounded sets to relatively compact sets. -/
def IsCompactMap (N : X → Y) : Prop :=
  Continuous N ∧ ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (N '' s))

/-- Unfolding `IsCompactMap`. -/
theorem isCompactMap_iff {N : X → Y} :
    IsCompactMap N ↔
      Continuous N ∧ ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (N '' s)) :=
  Iff.rfl

namespace IsCompactMap

variable {N : X → Y}

/-- A compact map is continuous. -/
theorem continuous (hN : IsCompactMap N) : Continuous N :=
  hN.1

/-- A compact map sends bounded sets to sets with compact closure. -/
theorem isCompact_closure_image (hN : IsCompactMap N) {s : Set X}
    (hs : Bornology.IsBounded s) : IsCompact (closure (N '' s)) :=
  hN.2 s hs

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- **Derivatives of compact maps are compact.** If a compact map `N` into a Banach space has
derivative `N'` at `ω`, then `N'` is a compact operator: on the unit ball, `N'` is uniformly
within `ε` of the difference quotients `(N(ω + ρ x) - N ω) / ρ` for small `ρ`, which form a
totally bounded set. -/
theorem isCompactOperator_fderiv [CompleteSpace Y] (hN : IsCompactMap N) {ω : X}
    {N' : X →L[ℝ] Y} (hN' : HasFDerivAt N N' ω) : IsCompactOperator N' := by
  refine (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).2
    ⟨ball 0 1, ball_mem_nhds _ one_pos, ?_⟩
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closure
  refine TotallyBounded.closure (Metric.totallyBounded_iff.2 fun ε hε ↦ ?_)
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff_ball.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hN').def (half_pos hε))
  -- the difference quotients on the ball of radius `ρ` form a totally bounded set
  set q : Y → Y := fun y ↦ ρ⁻¹ • (y - N ω)
  have hq : UniformContinuous q :=
    (uniformContinuous_id.sub uniformContinuous_const).const_smul ρ⁻¹
  have htb : TotallyBounded (q '' (N '' ball ω ρ)) :=
    ((hN.isCompact_closure_image isBounded_ball).totallyBounded.subset subset_closure).image hq
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 htb (ε / 2) (half_pos hε)
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hρx : ρ • x ∈ ball (0 : X) ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hx1
  have hmem : q (N (ω + ρ • x)) ∈ q '' (N '' ball ω ρ) :=
    mem_image_of_mem q (mem_image_of_mem N (by simpa using hρx))
  obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.1 (hcover hmem)
  refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
  -- `N' x - q (N (ω + ρ x)) = -ρ⁻¹ (N (ω + ρ x) - N ω - N' (ρ x))`
  have hclose : dist (N' x) (q (N (ω + ρ • x))) < ε / 2 := by
    have heq : N' x - q (N (ω + ρ • x)) = -(ρ⁻¹ • (N (ω + ρ • x) - N ω - N' (ρ • x))) := by
      simp only [q, map_smul, smul_sub, inv_smul_smul₀ hρ.ne']
      abel
    rw [dist_eq_norm, heq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
    have hb := hrem (ρ • x) hρx
    rw [norm_smul, Real.norm_of_nonneg hρ.le] at hb
    calc ρ⁻¹ * ‖N (ω + ρ • x) - N ω - N' (ρ • x)‖ ≤ ρ⁻¹ * (ε / 2 * (ρ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hρ.le)
      _ = ε / 2 * ‖x‖ := by field_simp
      _ < ε / 2 := mul_lt_of_lt_one_right (half_pos hε) hx1
  rw [mem_ball] at hdist ⊢
  linarith [dist_triangle (N' x) (q (N (ω + ρ • x))) y]

/-- **Zeros of compact perturbations.** Let `L₀` be bijective, `N` a compact map with derivative
`N'` at `ω`, and `‖v‖ ≤ K ‖L₀ v + N' v‖` for all `v`. If
`K ‖L₀ ω + N(ω + v) - N' v‖ ≤ α` for `‖v‖ ≤ α`, then `L₀ u + N u = 0` for some `u` with
`‖u - ω‖ ≤ α`. The zero is `ω + v` for a fixed point `v` of the map
`v ↦ -(L₀ + N')⁻¹ (L₀ ω + N(ω + v) - N' v)`, which has one by Schauder's theorem. -/
theorem exists_mem_closedBall_add_eq_zero [CompleteSpace X] [CompleteSpace Y] {L₀ : X →L[ℝ] Y}
    (hL₀ : Function.Bijective L₀) (hN : IsCompactMap N) {ω : X} {N' : X →L[ℝ] Y}
    (hN' : HasFDerivAt N N' ω) {K α : ℝ} (hα : 0 ≤ α) (hKL : ∀ v, ‖v‖ ≤ K * ‖L₀ v + N' v‖)
    (hT : ∀ v, ‖v‖ ≤ α → K * ‖L₀ ω + N (ω + v) - N' v‖ ≤ α) :
    ∃ u ∈ closedBall ω α, L₀ u + N u = 0 := by
  -- `L = L₀ + N'` is invertible, with `‖L⁻¹ y‖ ≤ K ‖y‖`
  have hL₀i : L₀.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective L₀
    (LinearMap.ker_eq_bot.2 hL₀.1) (LinearMap.range_eq_top.2 hL₀.2), rfl⟩
  have hLi : (L₀ + N').IsInvertible :=
    hL₀i.isInvertible_add_of_isCompactOperator_of_injective (hN.isCompactOperator_fderiv hN')
      (ContinuousLinearMap.injective_of_forall_norm_le (f := L₀ + N') hKL)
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
  have hK₂ := (hN.isCompactOperator_fderiv hN').isCompact_closure_image_closedBall α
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

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- **Plum's theorem with a remainder majorant.** For `F = L₀ + N` with `L₀` bijective and `N` a
compact map with derivative `N'` at `ω`, let `‖F ω‖ ≤ δ`, `‖v‖ ≤ K ‖L₀ v + N' v‖` for all `v`, and
`‖N(ω + v) - N ω - N' v‖ ≤ G(‖v‖)` for `‖v‖ ≤ α`, with `G` nondecreasing on `[0, α]`. If
`0 ≤ α` and `δ ≤ α / K - G(α)`, then `F u = 0` for some `u` with `‖u - ω‖ ≤ α`. -/
theorem exists_zero_of_plum_remainder [CompleteSpace X] [CompleteSpace Y] (L₀ : X →L[ℝ] Y)
    (hL₀ : Function.Bijective L₀) (N : X → Y) (hN : IsCompactMap N) (ω : X) (N' : X →L[ℝ] Y)
    (hN' : HasFDerivAt N N' ω) (G : ℝ → ℝ) {K δ α : ℝ} (hα : 0 ≤ α)
    (hG : MonotoneOn G (Icc 0 α)) (hδ : ‖L₀ ω + N ω‖ ≤ δ) (hKL : ∀ v, ‖v‖ ≤ K * ‖L₀ v + N' v‖)
    (hrem : ∀ v, ‖v‖ ≤ α → ‖N (ω + v) - N ω - N' v‖ ≤ G ‖v‖) (hαδ : δ ≤ α / K - G α) :
    ∃ u ∈ Metric.closedBall ω α, L₀ u + N u = 0 := by
  refine hN.exists_mem_closedBall_add_eq_zero hL₀ hN' hα hKL fun v hv ↦ ?_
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
with `‖u - ω‖ ≤ α`, and `F'(u) = L₀ + N'(u)` is bijective when `K g(α) < 1`. -/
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
  have hg0 (t : ℝ) (ht : t ∈ Icc 0 α) : 0 ≤ g t :=
    (norm_nonneg _).trans ((hgN 0 (by simpa using hα)).trans
      (by simpa using hg ⟨le_rfl, hα⟩ ht ht.1))
  -- the remainder is at most `∫₀^‖v‖ g ≤ ∫₀^α g`, a constant majorant on `[0, α]`
  have hrem (v : X) (hv : ‖v‖ ≤ α) :
      ‖N (ω + v) - N ω - fderiv ℝ N ω v‖ ≤ ∫ t in (0 : ℝ)..α, g t := by
    refine (norm_add_sub_sub_fderiv_le_integral ω v
      (fun w hw ↦ hNd _ (by simpa [mem_closedBall_iff_norm] using hw.trans hv))
      (hg.mono (Icc_subset_Icc_right hv)) (fun w hw ↦ hgN w (hw.trans hv))).trans ?_
    refine intervalIntegral.integral_mono_interval le_rfl (norm_nonneg _) hv
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        hg0 t ⟨ht.1.le, ht.2⟩) ?_
    exact (hg.mono (uIcc_of_le hα).le).intervalIntegrable
  obtain ⟨u, hu, hFu⟩ := exists_zero_of_plum_remainder L₀ hL₀ N hN ω (fderiv ℝ N ω)
    (hNd ω (mem_closedBall_self hα)).hasFDerivAt (fun _ ↦ ∫ t in (0 : ℝ)..α, g t) hα
    monotoneOn_const hδ hKL hrem hαδ
  refine ⟨u, hu, hFu, fun hKg ↦ ?_⟩
  -- `F'(u)` is within `g(α)` of `F'(ω)`, which is invertible with `‖F'(ω)⁻¹‖ ≤ K`
  have hL₀i : L₀.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective L₀
    (LinearMap.ker_eq_bot.2 hL₀.1) (LinearMap.range_eq_top.2 hL₀.2), rfl⟩
  have hLi : (L₀ + fderiv ℝ N ω).IsInvertible :=
    hL₀i.isInvertible_add_of_isCompactOperator_of_injective
      (hN.isCompactOperator_fderiv (hNd ω (mem_closedBall_self hα)).hasFDerivAt)
      (ContinuousLinearMap.injective_of_forall_norm_le (f := L₀ + fderiv ℝ N ω) hKL)
  have hdiff : ‖(L₀ + fderiv ℝ N u) - (L₀ + fderiv ℝ N ω)‖ ≤ g α := by
    have hu' := mem_closedBall_iff_norm.1 hu
    simpa using (hgN (u - ω) hu').trans (hg ⟨norm_nonneg _, hu'⟩ ⟨hα, le_rfl⟩ hu')
  refine (ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt hLi.bijective.2 hKL ?_).bijective
  rcases le_or_gt K 0 with hK | hK
  · exact (mul_nonpos_of_nonpos_of_nonneg hK (norm_nonneg _)).trans_lt one_pos
  · exact (mul_le_mul_of_nonneg_left hdiff hK.le).trans_lt hKg

end TauCeti
