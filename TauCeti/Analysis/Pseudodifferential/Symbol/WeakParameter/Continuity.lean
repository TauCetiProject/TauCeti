/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuity of weakly parameter-dependent symbols in the parameter

A weakly parameter-dependent symbol `a(x, ξ, r)` (`TauCeti.WeakParameterSymbol`) is holomorphic in
the reciprocal spectral parameter `r ∈ R`, and its derivative `∂_r a` is a symbol of order `m + d`
with estimates uniform in `r`. By the mean value theorem, `a` is therefore Lipschitz in `r` along
every segment in `R`, with a Lipschitz constant that costs `d` frequency orders:

`‖∂ₓ^α ∂_ξ^β a(x, ξ, r) - ∂ₓ^α ∂_ξ^β a(x, ξ, r₀)‖ ≤ C ⟨ξ⟩ ^ (m + d - |β|) ‖r - r₀‖`

for `x` in a compact set (`TauCeti.WeakParameterSymbol.exists_norm_mixedDeriv_eval_sub_le`).
Two consequences are recorded here.

* `TauCeti.WeakParameterSymbol.continuousOn_coefficient`: the coefficient is jointly continuous in
  `(x, ξ)` and `r ∈ R`, although no joint regularity is part of the definition of the class.
* `TauCeti.WeakParameterSymbol.continuousOn_inclusion_eval`: for `m < m'`, the values
  `a(·, ·, r)` (`TauCeti.WeakParameterSymbol.eval`), viewed as symbols of order `m'`, depend
  continuously on `r ∈ R` in the topology of `S^{m'}`. At large frequencies the order gap
  `m < m'` makes the difference small, and at bounded frequencies the Lipschitz estimate does.
  This is the counterpart of `TauCeti.ParameterSymbol.continuousOn_inclusion_toSymbol` for the
  strongly parameter-dependent class. With `TauCeti.Symbol.continuous_quantizeSobolev` it makes
  the quantizations `Op(a(r)) : H^s → H^{s - m'}` continuous in `r` in operator norm, which is
  what integrating them against the parameter needs.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {d m m' : ℝ}

/-! ### Lipschitz estimates in the parameter -/

/-- The values of `a` are Lipschitz in the parameter along segments in `R`, with a constant
`C ⟨ξ⟩ ^ (m + d)` on a compact set of positions. -/
private theorem exists_norm_coefficient_sub_le (a : WeakParameterSymbol n R V W d m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ (ξ : CoordinateSpace n) (r₀ r : ℂ), segment ℝ r₀ r ⊆ R →
      ‖a.coefficient (x, ξ) r - a.coefficient (x, ξ) r₀‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m + d) / 2) * ‖r - r₀‖ := by
  obtain ⟨C, hC0, hC⟩ := a.exists_bound K hK 1 [] []
  refine ⟨C, hC0, fun x hx ξ r₀ r hseg ↦ ?_⟩
  refine (convex_segment r₀ r).norm_image_sub_le_of_norm_deriv_le (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) (left_mem_segment ℝ r₀ r) (right_mem_segment ℝ r₀ r)
  · exact (a.differentiableOn_coefficient (x, ξ) z (hseg hz)).differentiableAt
      (R.isOpen.mem_nhds (hseg hz))
  · simpa [mixedDeriv_nil_nil, iteratedDeriv_one] using hC x hx ξ z (hseg hz)

/-- **Joint continuity.** The coefficient `a(x, ξ, r)` is jointly continuous in the point
`(x, ξ)` and the parameter `r ∈ R`. -/
theorem continuousOn_coefficient (a : WeakParameterSymbol n R V W d m) :
    ContinuousOn (fun q : (CoordinateSpace n × CoordinateSpace n) × ℂ ↦ a.coefficient q.1 q.2)
      (univ ×ˢ R) := by
  rintro ⟨p₀, r₀⟩ ⟨-, hr₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 R.isOpen r₀ hr₀
  obtain ⟨C, -, hC⟩ := a.exists_norm_coefficient_sub_le (isCompact_closedBall p₀.1 1)
  -- In the point, at the fixed parameter `r₀`, the coefficient is smooth.
  have h₁ : Tendsto (fun q : (CoordinateSpace n × CoordinateSpace n) × ℂ ↦ a.coefficient q.1 r₀)
      (𝓝 (p₀, r₀)) (𝓝 (a.coefficient p₀ r₀)) :=
    ((a.contDiff_coefficient_apply hr₀).continuous.tendsto p₀).comp continuous_fst.continuousAt
  -- In the parameter, the Lipschitz estimate is locally uniform in the point.
  have h₂ : Tendsto (fun q : (CoordinateSpace n × CoordinateSpace n) × ℂ ↦
      a.coefficient q.1 q.2 - a.coefficient q.1 r₀) (𝓝 (p₀, r₀)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hg : Continuous fun q : (CoordinateSpace n × CoordinateSpace n) × ℂ ↦
        C * (1 + ‖q.1.2‖ ^ 2) ^ ((m + d) / 2) * ‖q.2 - r₀‖ :=
      (continuous_const.mul ((by fun_prop : Continuous fun q :
        (CoordinateSpace n × CoordinateSpace n) × ℂ ↦ 1 + ‖q.1.2‖ ^ 2).rpow_const
          fun _ ↦ Or.inl (by positivity))).mul (by fun_prop)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hg.tendsto (p₀, r₀))
    have hx : ∀ᶠ q : (CoordinateSpace n × CoordinateSpace n) × ℂ in 𝓝 (p₀, r₀),
        q.1.1 ∈ closedBall p₀.1 1 :=
      (continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds
        (closedBall_mem_nhds p₀.1 one_pos)
    have hr : ∀ᶠ q : (CoordinateSpace n × CoordinateSpace n) × ℂ in 𝓝 (p₀, r₀),
        q.2 ∈ ball r₀ δ :=
      continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds r₀ hδ)
    filter_upwards [hx, hr] with q hqx hqr
    exact hC q.1.1 hqx q.1.2 r₀ q.2
      (((convex_ball r₀ δ).segment_subset (mem_ball_self hδ) hqr).trans hball)
  have h := h₂.add h₁
  simp only [sub_add_cancel, zero_add] at h
  exact h

variable [CompleteSpace W]

/-- **Lipschitz estimates.** On a compact set `K` of positions, the derivatives
`∂ₓ^α ∂_ξ^β a(x, ξ, r)` are Lipschitz in the parameter along every segment in `R`, with a
constant `C ⟨ξ⟩ ^ (m + d - |β|)`: one derivative in the parameter costs `d` frequency orders. -/
theorem exists_norm_mixedDeriv_eval_sub_le (a : WeakParameterSymbol n R V W d m)
    (α β : List (Fin n)) {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ (ξ : CoordinateSpace n) (r₀ r : ℂ), segment ℝ r₀ r ⊆ R →
      ‖mixedDeriv α β (a.eval r).coefficient x ξ - mixedDeriv α β (a.eval r₀).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m + d - β.length) / 2) * ‖r - r₀‖ := by
  induction α using List.reverseRecOn generalizing a with
  | nil =>
    induction β using List.reverseRecOn generalizing m a with
    | nil => simpa [mixedDeriv_nil_nil] using a.exists_norm_coefficient_sub_le hK
    | append_singleton β j ih =>
      -- One more frequency derivative is a frequency derivative of order `m - 1`.
      obtain ⟨C, hC0, hC⟩ := ih (frequencyDeriv j a)
      refine ⟨C, hC0, fun x hx ξ r₀ r hseg ↦ ?_⟩
      simp only [← Symbol.mixedDeriv_frequencyDeriv, ← eval_frequencyDeriv]
      convert hC x hx ξ r₀ r hseg using 4
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
  | append_singleton α j ih =>
    -- One more position derivative is a position derivative of the same order.
    obtain ⟨C, hC0, hC⟩ := ih (spatialDeriv j a)
    refine ⟨C, hC0, fun x hx ξ r₀ r hseg ↦ ?_⟩
    simp only [← Symbol.mixedDeriv_spatialDeriv, ← eval_spatialDeriv]
    exact hC x hx ξ r₀ r hseg

omit [CompleteSpace W] in
/-- **Large frequencies.** For `m < m'`, beyond some radius the derivatives
`∂ₓ^α ∂_ξ^β a(x, ξ, r)` at any two parameters differ by at most `ε ⟨ξ⟩ ^ (m' - |β|)`, since each
is at most `C ⟨ξ⟩ ^ (m - |β|)`. -/
private theorem exists_norm_mixedDeriv_eval_sub_le_of_le_norm (a : WeakParameterSymbol n R V W d m)
    (h : m < m') {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α β : List (Fin n)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ r₀ ∈ R, ∀ r ∈ R, ∀ x ∈ K, ∀ ξ : CoordinateSpace n, ρ ≤ ‖ξ‖ →
      ‖mixedDeriv α β (a.eval r).coefficient x ξ - mixedDeriv α β (a.eval r₀).coefficient x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  obtain ⟨C, -, hC⟩ := a.exists_bound K hK 0 α β
  have hval (z : ℂ) (hz : z ∈ R) (x : CoordinateSpace n) (hx : x ∈ K) (ξ : CoordinateSpace n) :
      ‖mixedDeriv α β (a.eval z).coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
    have hcoef : (a.eval z).coefficient = fun p ↦ iteratedDeriv 0 (a.coefficient p) z :=
      funext fun p ↦ by simp
    simpa [hcoef] using hC x hx ξ z hz
  -- The factor `2 C ⟨ξ⟩ ^ (m - m')` tends to `0`.
  have ht : Tendsto (fun ρ : ℝ ↦ 2 * C * (1 + ρ ^ 2) ^ ((m - m') / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ 1 + ρ ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 := (tendsto_rpow_neg_atTop (y := (m' - m) / 2) (by linarith)).comp h1
    simpa [Function.comp_def, show -((m' - m) / 2) = (m - m') / 2 by ring] using
      h2.const_mul (2 * C)
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  refine ⟨ρ, fun r₀ hr₀ r hr x hx ξ hξ ↦ ?_⟩
  have hB : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  calc _ ≤ ‖mixedDeriv α β (a.eval r).coefficient x ξ‖ +
        ‖mixedDeriv α β (a.eval r₀).coefficient x ξ‖ := norm_sub_le _ _
    _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) + C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
      add_le_add (hval r hr x hx ξ) (hval r₀ hr₀ x hx ξ)
    _ = 2 * C * (1 + ‖ξ‖ ^ 2) ^ ((m - m') / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
      rw [mul_assoc (2 * C), ← Real.rpow_add hB]
      ring_nf
    _ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) :=
      mul_le_mul_of_nonneg_right (hρ ‖ξ‖ hξ) (by positivity)

/-- **Bounded frequencies.** Near a parameter `r₀ ∈ R`, the derivatives `∂ₓ^α ∂_ξ^β a(x, ξ, r)` and
`∂ₓ^α ∂_ξ^β a(x, ξ, r₀)` differ by at most `ε ⟨ξ⟩ ^ (m' - |β|)` at the positions of a compact set
and the frequencies of a ball, by the Lipschitz estimate. -/
private theorem eventually_norm_mixedDeriv_eval_sub_le_of_norm_le
    (a : WeakParameterSymbol n R V W d m) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (α β : List (Fin n)) {r₀ : ℂ} (hr₀ : r₀ ∈ R) {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    ∀ᶠ r in 𝓝 r₀, ∀ x ∈ K, ∀ ξ : CoordinateSpace n, ‖ξ‖ ≤ ρ →
      ‖mixedDeriv α β (a.eval r).coefficient x ξ - mixedDeriv α β (a.eval r₀).coefficient x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  obtain ⟨L, hL0, hL⟩ := a.exists_norm_mixedDeriv_eval_sub_le α β hK
  -- Below the radius the Lipschitz estimate loses at most the factor `⟨ρ⟩ ^ |m + d - m'|`.
  set M := L * (1 + ρ ^ 2) ^ (|m + d - m'| / 2)
  have hM : 0 ≤ M := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 R.isOpen r₀ hr₀
  have hη : 0 < ε / (M + 1) := by positivity
  filter_upwards [ball_mem_nhds r₀ (lt_min hδ hη)] with r hr x hx ξ hξ
  have hseg : segment ℝ r₀ r ⊆ R :=
    ((convex_ball r₀ δ).segment_subset (mem_ball_self hδ)
      (ball_subset_ball (min_le_left _ _) hr)).trans hball
  have hrr₀ : ‖r - r₀‖ ≤ ε / (M + 1) :=
    (dist_eq_norm r r₀ ▸ (lt_min_iff.1 (mem_ball.1 hr)).2).le
  have hB : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hpow : (1 + ‖ξ‖ ^ 2) ^ ((m + d - m') / 2) ≤ (1 + ρ ^ 2) ^ (|m + d - m'| / 2) := by
    have hξρ : ‖ξ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξ 2
    calc (1 + ‖ξ‖ ^ 2) ^ ((m + d - m') / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (|m + d - m'| / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖])
            (by linarith [le_abs_self (m + d - m')])
      _ ≤ (1 + ρ ^ 2) ^ (|m + d - m'| / 2) := Real.rpow_le_rpow hB.le (by linarith) (by positivity)
  have hsplit : (1 + ‖ξ‖ ^ 2) ^ ((m + d - β.length) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((m + d - m') / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
    rw [← Real.rpow_add hB]
    ring_nf
  have hw : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by positivity
  calc _ ≤ L * (1 + ‖ξ‖ ^ 2) ^ ((m + d - β.length) / 2) * ‖r - r₀‖ := hL x hx ξ r₀ r hseg
    _ = L * (1 + ‖ξ‖ ^ 2) ^ ((m + d - m') / 2) * ‖r - r₀‖ *
          (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
      rw [hsplit]
      ring
    _ ≤ M * (ε / (M + 1)) * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
      gcongr
      exact mul_le_mul_of_nonneg_left hpow hL0
    _ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hw
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith

/-- **Continuity in the parameter.** For `m < m'`, the values `a(·, ·, r)` of a weakly
parameter-dependent symbol of frequency order `m`, viewed as symbols of order `m'`, depend
continuously on `r ∈ R` in the topology of `S^{m'}`. -/
theorem continuousOn_inclusion_eval (a : WeakParameterSymbol n R V W d m) (h : m < m') :
    ContinuousOn (fun r ↦ Symbol.inclusion h.le (a.eval r)) R := by
  intro r₀ hr₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, Symbol.withSeminorms.tendsto_nhds]
  rintro ⟨K, α, β⟩ ε hε
  rw [Symbol.seminormFamily_apply]
  -- Split the frequencies at a radius `ρ` beyond which the order gap makes both terms small.
  obtain ⟨ρ, hρ⟩ :=
    a.exists_norm_mixedDeriv_eval_sub_le_of_le_norm h K.isCompact α β (half_pos hε)
  filter_upwards [a.eventually_norm_mixedDeriv_eval_sub_le_of_norm_le K.isCompact α β hr₀
    (half_pos hε) ρ, R.isOpen.mem_nhds hr₀] with r hr hrR
  refine (Symbol.seminorm_le_bound K α β _ (half_pos hε).le fun x hx ξ ↦ ?_).trans_lt
    (half_lt_self hε)
  have hneg : ContDiff ℝ ∞ (-(Symbol.inclusion h.le (a.eval r₀)).coefficient) :=
    (Symbol.contDiff_coefficient _).neg
  rw [Symbol.coefficient_sub, sub_eq_add_neg, mixedDeriv_add (Symbol.contDiff_coefficient _) hneg,
    mixedDeriv_neg, ← sub_eq_add_neg, Symbol.coefficient_inclusion, Symbol.coefficient_inclusion]
  rcases le_or_gt ρ ‖ξ‖ with hξ | hξ
  · exact hρ r₀ hr₀ r hrR x hx ξ hξ
  · exact hr x hx ξ hξ.le

end WeakParameterSymbol

end TauCeti
