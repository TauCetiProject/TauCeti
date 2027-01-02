/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue.Quadratic

/-!
# Continuity and differentiability of weakly parameter-dependent symbols in the parameter

A weakly parameter-dependent symbol `a(x, ξ, r)` (`TauCeti.WeakParameterSymbol`) is holomorphic in
the reciprocal spectral parameter `r ∈ R`, and its derivative `∂_r a` is a symbol of order `m + d`
with estimates uniform in `r`. By the mean value theorem, `a` is therefore Lipschitz in `r` along
every segment in `R`, with a Lipschitz constant that costs `d` frequency orders:

`‖∂ₓ^α ∂_ξ^β a(x, ξ, r) - ∂ₓ^α ∂_ξ^β a(x, ξ, r₀)‖ ≤ C ⟨ξ⟩ ^ (m + d - |β|) ‖r - r₀‖`

for `x` in a compact set (`TauCeti.WeakParameterSymbol.exists_norm_mixedDeriv_eval_sub_le`).
Applied to `∂_r a`, this bounds the error of the first-order Taylor polynomial of `a` in `r` by
`C ⟨ξ⟩ ^ (m + 2 d - |β|) ‖r - r₀‖ ^ 2`
(`TauCeti.WeakParameterSymbol.exists_norm_mixedDeriv_eval_sub_sub_le`).
Two consequences of the Lipschitz estimate are recorded here.

* `TauCeti.WeakParameterSymbol.continuousOn_coefficient`: the coefficient is jointly continuous in
  `(x, ξ)` and `r ∈ R`, although no joint regularity is part of the definition of the class.
* `TauCeti.WeakParameterSymbol.continuousOn_inclusion_eval`: for `m < m'`, the values
  `a(·, ·, r)` (`TauCeti.WeakParameterSymbol.eval`), viewed as symbols of order `m'`, depend
  continuously on `r ∈ R` in the topology of `S^{m'}`. At large frequencies the order gap
  `m < m'` makes the difference small (`TauCeti.Symbol.tendsto_inclusion_of_eventually_bound`),
  and at bounded frequencies the Lipschitz estimate does.
  This is the counterpart of `TauCeti.ParameterSymbol.continuousOn_inclusion_toSymbol` for the
  strongly parameter-dependent class. With `TauCeti.Symbol.continuous_quantizeSobolev` it makes
  the quantizations `Op(a(r)) : H^s → H^{s - m'}` continuous in `r` in operator norm, which is
  what integrating them against the parameter needs.

The Taylor estimate gives the differentiability of the values in a symbol class of higher order:

* `TauCeti.WeakParameterSymbol.hasDerivAt_clm_inclusion_eval`: for `M ≥ m, m + 2 d`, the values
  `a(·, ·, r)`, viewed as symbols of order `M`, are complex differentiable in `r ∈ R` under every
  continuous linear map to a normed space, with derivative `∂_r a(·, ·, r)`.
* `TauCeti.WeakParameterSymbol.hasDerivAt_mixedDeriv_iteratedDeriv_coefficient`: in particular,
  under the mixed derivatives `∂_x^α ∂_ξ^β` at a point, so the parameter derivatives `∂_r^j a`
  commute with all mixed derivatives in the point.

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

/-- The values of `a` agree with their first-order Taylor polynomials in the parameter along
segments in `R`, up to `C ⟨ξ⟩ ^ (m + 2 d)` times the square of the increment, on a compact set of
positions. -/
private theorem exists_norm_coefficient_sub_sub_le (a : WeakParameterSymbol n R V W d m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ (ξ : CoordinateSpace n) (r₀ r : ℂ), segment ℝ r₀ r ⊆ R →
      ‖a.coefficient (x, ξ) r - a.coefficient (x, ξ) r₀ -
          (r - r₀) • iteratedDeriv 1 (a.coefficient (x, ξ)) r₀‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m + 2 * d) / 2) * ‖r - r₀‖ ^ 2 := by
  -- The quadratic mean value inequality, from the Lipschitz estimate for `∂_r a`.
  obtain ⟨C, hC0, hC⟩ := (parameterDeriv a).exists_norm_coefficient_sub_le hK
  refine ⟨C / 2, by positivity, fun x hx ξ r₀ r hseg ↦ ?_⟩
  set f := a.coefficient (x, ξ)
  have hr₀ := left_mem_segment ℝ r₀ r
  have h := (convex_segment r₀ r).norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le
    (f := f) (f' := fun z ↦ .toSpanSingleton ℂ (deriv f z)) (φ := .toSpanSingleton ℂ (deriv f r₀))
    (z := r₀) (L := C * (1 + ‖ξ‖ ^ 2) ^ ((m + 2 * d) / 2))
    (fun z hz ↦ ((a.differentiableOn_coefficient (x, ξ) z (hseg hz)).differentiableAt
      (R.isOpen.mem_nhds (hseg hz))).hasDerivAt.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ ?_) hr₀ (right_mem_segment ℝ r₀ r)
  · rw [iteratedDeriv_one]
    exact h.trans_eq (by rw [sub_self, norm_zero]; ring)
  · have h := hC x hx ξ r₀ z (((convex_segment r₀ r).segment_subset hr₀ hz).trans hseg)
    rw [coefficient_parameterDeriv _ _ (hseg hz), coefficient_parameterDeriv _ _ (hseg hr₀)] at h
    rw [← ContinuousLinearMap.toSpanSingleton_sub, ContinuousLinearMap.norm_toSpanSingleton]
    exact h.trans_eq (by ring_nf)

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

/-- **Taylor estimates.** On a compact set `K` of positions, the derivatives
`∂ₓ^α ∂_ξ^β a(x, ξ, r)` agree with their first-order Taylor polynomials in the parameter along every
segment in `R`, up to `C ⟨ξ⟩ ^ (m + 2 d - |β|)` times the square of the increment. -/
theorem exists_norm_mixedDeriv_eval_sub_sub_le (a : WeakParameterSymbol n R V W d m)
    (α β : List (Fin n)) {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ (ξ : CoordinateSpace n) (r₀ r : ℂ) (hr₀ : r₀ ∈ R),
      segment ℝ r₀ r ⊆ R →
        ‖mixedDeriv α β (a.eval r).coefficient x ξ - mixedDeriv α β (a.eval r₀).coefficient x ξ -
            (r - r₀) • mixedDeriv α β (a.iteratedDerivSymbol 1 hr₀).coefficient x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m + 2 * d - β.length) / 2) * ‖r - r₀‖ ^ 2 := by
  induction α using List.reverseRecOn generalizing a with
  | nil =>
    induction β using List.reverseRecOn generalizing m a with
    | nil =>
      obtain ⟨C, hC0, hC⟩ := a.exists_norm_coefficient_sub_sub_le hK
      exact ⟨C, hC0, fun x hx ξ r₀ r _ hseg ↦ by
        simpa [mixedDeriv_nil_nil] using hC x hx ξ r₀ r hseg⟩
    | append_singleton β j ih =>
      -- One more frequency derivative is a frequency derivative of order `m - 1`.
      obtain ⟨C, hC0, hC⟩ := ih (frequencyDeriv j a)
      refine ⟨C, hC0, fun x hx ξ r₀ r hr₀ hseg ↦ ?_⟩
      have h := hC x hx ξ r₀ r hr₀ hseg
      rw [iteratedDerivSymbol_frequencyDeriv, Symbol.coefficient_inclusion] at h
      simp only [eval_frequencyDeriv, Symbol.mixedDeriv_frequencyDeriv] at h
      refine h.trans_eq ?_
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring_nf
  | append_singleton α j ih =>
    -- One more position derivative is a position derivative of the same order.
    obtain ⟨C, hC0, hC⟩ := ih (spatialDeriv j a)
    refine ⟨C, hC0, fun x hx ξ r₀ r hr₀ hseg ↦ ?_⟩
    simpa only [iteratedDerivSymbol_spatialDeriv, eval_spatialDeriv,
      Symbol.mixedDeriv_spatialDeriv] using hC x hx ξ r₀ r hr₀ hseg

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
  refine ContinuousAt.continuousWithinAt (Symbol.tendsto_inclusion_of_eventually_bound h
    (fun K α β ↦ ?_) fun K α β ρ ε hε ↦
      a.eventually_norm_mixedDeriv_eval_sub_le_of_norm_le K.isCompact α β hr₀ hε ρ)
  obtain ⟨C, -, hC⟩ := a.exists_bound_eval K.isCompact α β
  exact ⟨C, .of_forall fun r ↦ hC r⟩

/-! ### Differentiability in the parameter -/

/-- In every seminorm of the symbols of an order `M ≥ m, m + 2 d`, the values `a(·, ·, r)`
agree with their first-order Taylor polynomials at `r₀ ∈ R` up to a multiple of the square of the
increment. -/
private theorem exists_eventually_seminorm_eval_sub_sub_le (a : WeakParameterSymbol n R V W d m)
    {M : ℝ} (h₀ : m ≤ M) (h₁ : m + 2 * d ≤ M) {r₀ : ℂ} (hr₀ : r₀ ∈ R)
    (K : TopologicalSpace.Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝 r₀,
      Symbol.seminorm K α β (Symbol.inclusion h₀ (a.eval r) - Symbol.inclusion h₀ (a.eval r₀) -
        (r - r₀) • Symbol.inclusion (by push_cast; linarith) (a.iteratedDerivSymbol 1 hr₀)) ≤
          C * ‖r - r₀‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := a.exists_norm_mixedDeriv_eval_sub_sub_le α β K.isCompact
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 R.isOpen r₀ hr₀
  refine ⟨C, ?_⟩
  filter_upwards [ball_mem_nhds r₀ hδ] with r hr
  refine Symbol.seminorm_le_bound K α β _ (by positivity) fun x hx ξ ↦ ?_
  have h := hC x hx ξ r₀ r hr₀
    (((convex_ball r₀ δ).segment_subset (mem_ball_self hδ) hr).trans hball)
  have hw : (1 + ‖ξ‖ ^ 2) ^ ((m + 2 * d - β.length) / 2) ≤
      (1 + ‖ξ‖ ^ 2) ^ ((M - β.length) / 2) := rpow_weight_le_rpow_weight ξ (by linarith)
  calc _ = _ := by
        rw [← Symbol.mixedDerivCLM_apply, map_sub, map_sub, map_smul]
        simp only [Symbol.mixedDerivCLM_apply, Symbol.coefficient_inclusion]
    _ ≤ _ := h
    _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((M - β.length) / 2) * ‖r - r₀‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **Differentiability in the parameter.** Viewed as a symbol of an order `M ≥ m, m + 2 d`, the
value `a(·, ·, r)` is complex differentiable in `r ∈ R` under every continuous linear map `Λ` to a
normed space, and its derivative is the symbol `∂_r a(·, ·, r)`. For `d > 0` the order `m` itself
is not enough in general, since `∂_r a` only has order `m + d`. -/
theorem hasDerivAt_clm_inclusion_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : WeakParameterSymbol n R V W d m) {M : ℝ} (h₀ : m ≤ M) (h₁ : m + 2 * d ≤ M)
    (Λ : Symbol n V W M →L[ℂ] E) {r₀ : ℂ} (hr₀ : r₀ ∈ R) :
    HasDerivAt (fun r ↦ Λ (Symbol.inclusion h₀ (a.eval r)))
      (Λ (Symbol.inclusion (by push_cast; linarith) (a.iteratedDerivSymbol 1 hr₀))) r₀ := by
  obtain ⟨s, C, hC, h⟩ := Symbol.exists_le_sum_seminorm_of_continuous
    ((normSeminorm ℂ E).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  choose D hD using fun i : TopologicalSpace.Compacts (CoordinateSpace n) × List (Fin n) ×
    List (Fin n) ↦ a.exists_eventually_seminorm_eval_sub_sub_le h₀ h₁ hr₀ i.1 i.2.1 i.2.2
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun r ↦ ‖r - r₀‖ ^ 2)
    (.of_bound (C * ∑ i ∈ s, D i) ?_) ?_
  · filter_upwards [(eventually_all_finset s).2 fun i _ ↦ hD i] with r hr
    rw [← map_sub, ← map_smul, ← map_sub, Real.norm_of_nonneg (by positivity), mul_assoc,
      Finset.sum_mul]
    exact (h _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr) hC)
  · exact Asymptotics.isLittleO_norm_left.1 (by
      simpa using Asymptotics.isLittleO_pow_sub_sub r₀ (one_lt_two))

/-- **Parameter derivatives commute with the derivatives in the position and the frequency.** For a
weakly parameter-dependent symbol `a`, the function `r ↦ ∂_x^α ∂_ξ^β ∂_r^j a(x, ξ, r)` has the
derivative `∂_x^α ∂_ξ^β ∂_r^{j + 1} a(x, ξ, r)`. -/
theorem hasDerivAt_mixedDeriv_iteratedDeriv_coefficient (a : WeakParameterSymbol n R V W d m)
    (j : ℕ) (α β : List (Fin n)) (x ξ : CoordinateSpace n) {r : ℂ} (hr : r ∈ R) :
    HasDerivAt (fun r ↦ mixedDeriv α β (fun p ↦ iteratedDeriv j (a.coefficient p) r) x ξ)
      (mixedDeriv α β (fun p ↦ iteratedDeriv (j + 1) (a.coefficient p) r) x ξ) r := by
  induction j generalizing m with
  | zero =>
    have h := a.hasDerivAt_clm_inclusion_eval (M := max m (m + 2 * d)) (le_max_left _ _)
      (le_max_right _ _) (Symbol.mixedDerivCLM n V W _ α β x ξ) hr
    simp only [Symbol.mixedDerivCLM_apply, Symbol.coefficient_inclusion] at h
    rw [funext (coefficient_iteratedDerivSymbol a 1 hr)] at h
    simpa only [funext (coefficient_eval a _), iteratedDeriv_zero, zero_add] using h
  | succ j ih =>
    have hs (k : ℕ) (p) {z : ℂ} (hz : z ∈ R) :
        iteratedDeriv k ((parameterDeriv a).coefficient p) z =
          iteratedDeriv (k + 1) (a.coefficient p) z := by
      have h := congrArg (fun s ↦ s.coefficient p) (iteratedDerivSymbol_parameterDeriv a k hz)
      rwa [coefficient_iteratedDerivSymbol, Symbol.coefficient_inclusion,
        coefficient_iteratedDerivSymbol] at h
    have h := ih (parameterDeriv a)
    simp only [hs (j + 1) _ hr] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [R.isOpen.mem_nhds hr] with z hz
    simp only [hs j _ hz]

end WeakParameterSymbol

end TauCeti
