/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Exponential weights on the strip

The weight `e^{-a |s|}`, for `a > 0`, lies in every `Lᵖ` of the strip `ℝ × [0, 1]`
(`TauCeti.StripSobolev.memLp_exp_neg_mul_abs_fst`). Since translation in the `s` direction
preserves the strip measure, so do its translates `e^{-a |s ± R|}`, with an `Lᵖ` norm that does not
depend on `R`. Hence functions `F_k` bounded, for every `δ > 0` and eventually in `k`, by `δ` times
the two bumps `e^{-a |s + R_k|} + e^{-a |s - R_k|}` eventually lie in `Lᵖ` and tend to zero there,
however the centres `±R_k` move (`TauCeti.StripSobolev.eventually_memLp_and_tendsto_eLpNorm_of_le`).
This is how pointwise exponential bounds near a broken trajectory, whose two levels sit at
`s = ∓R_k`, become `Lᵖ` bounds.

The file closes with the elementary inequalities used to produce such pointwise bounds: on a
window `|a| ≤ T` an `ε`-bound is a bound by `ε e^{κ T / 2} e^{-κ |a| / 2}`
(`TauCeti.StripSobolev.le_mul_add_of_le_of_abs_le`), beyond it `e^{-κ a}` gains the factor
`e^{-κ T / 2}` (`TauCeti.StripSobolev.exp_neg_mul_le_of_le`), and the window size `T` can be chosen
so that this factor beats any constant
(`TauCeti.StripSobolev.exists_le_and_mul_exp_neg_le`). A bound by a multiple of `e^{-κ |s|}` near
the ends of the strip extends to the whole strip for a continuous function
(`TauCeti.StripSobolev.exists_forall_le_mul_exp_of_le_abs`), and it persists when the rate `κ` is
lowered (`TauCeti.StripSobolev.mul_exp_neg_mul_abs_le`).
-/

public section

open Filter Set Topology MeasureTheory Real
open scoped ENNReal

namespace TauCeti.StripSobolev

/-- The weight `e^{-a |s|}` lies in every `Lᵖ`, `p ≠ 0`, of the strip `ℝ × [0, 1]` for `a > 0`. -/
theorem memLp_exp_neg_mul_abs_fst {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (fun z : ℝ × ℝ ↦ exp (-(a * |z.1|))) p stripMeasure := by
  rw [stripMeasure_eq_prod]
  exact (memLp_exp_neg_mul_abs ha p hp).comp_fst _

/-- **`Lᵖ` bounds by two exponential bumps.** Let `F_k` be functions on the strip such that for
every `δ > 0`, eventually `‖F_k‖ ≤ δ (e^{-a |s + R_k|} + e^{-a |s - R_k|})` on the strip, and
that `F_k` is eventually almost everywhere strongly measurable. Then `F_k` eventually lies in
`Lᵖ`, and its `Lᵖ` norm tends to zero: by translation invariance of the
strip measure, the two bumps have an `Lᵖ` norm independent of `R_k`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_of_le {E ι : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {F : ι → ℝ × ℝ → E} {R : ι → ℝ} {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) (hp : p ≠ 0)
    (hF : ∀ᶠ k in l, AEStronglyMeasurable (F k) stripMeasure)
    (h : ∀ δ > 0, ∀ᶠ k in l, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      ‖F k z‖ ≤ δ * (exp (-(a * |z.1 + R k|)) + exp (-(a * |z.1 - R k|)))) :
    (∀ᶠ k in l, MemLp (F k) p stripMeasure) ∧
      Tendsto (fun k ↦ eLpNorm (F k) p stripMeasure) l (𝓝 0) := by
  have hh := memLp_exp_neg_mul_abs_fst ha p hp
  -- The translate of the weight by `c` along the strip has the same `Lᵖ` norm as the weight.
  have htr (c : ℝ) : MemLp (fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + c|))) p stripMeasure ∧
      eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + c|))) p stripMeasure =
        eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1|))) p stripMeasure :=
    ⟨hh.comp_measurePreserving (measurePreserving_add_strip c),
      eLpNorm_comp_measurePreserving hh.aestronglyMeasurable (measurePreserving_add_strip c)⟩
  set G : ℝ → ℝ × ℝ → ℝ := fun c z ↦ exp (-(a * |z.1 + c|)) + exp (-(a * |z.1 - c|))
  have hG (c : ℝ) : G c = (fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + c|))) +
      fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + -c|)) := by
    funext z
    simp [G, sub_eq_add_neg]
  have hGm (c : ℝ) : MemLp (G c) p stripMeasure := by
    rw [hG]
    exact (htr c).1.add (htr (-c)).1
  set N := eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1|))) p stripMeasure
  have hGn (c : ℝ) : eLpNorm (G c) p stripMeasure ≤ ENNReal.LpAddConst p * (N + N) := by
    rw [hG]
    refine (eLpNorm_add_le' p).trans_eq ?_
    rw [(htr c).2, (htr (-c)).2]
  have hstrip : ∀ᵐ z ∂stripMeasure, z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)
  have hGpos (c : ℝ) (z : ℝ × ℝ) : 0 ≤ G c z := by positivity
  refine ⟨((h 1 one_pos).and hF).mono fun k ⟨hk, hFk⟩ ↦
      (hGm (R k)).of_le hFk (hstrip.mono fun z hz ↦ ?_), ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  · rw [Real.norm_of_nonneg (hGpos _ _)]
    simpa using hk z hz
  have hA : ENNReal.LpAddConst p * (N + N) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top p).ne
      (ENNReal.add_ne_top.2 ⟨hh.eLpNorm_ne_top, hh.eLpNorm_ne_top⟩)
  obtain ⟨c, hc, hcε⟩ := ENNReal.exists_pos_mul_lt hA hε.ne'
  have hc1 : min c 1 ≠ ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have hδ : 0 < (min c 1).toReal := ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1
  filter_upwards [h _ hδ, hF] with k hk hFk
  calc eLpNorm (F k) p stripMeasure ≤ eLpNorm ((min c 1).toReal • G (R k)) p stripMeasure :=
        eLpNorm_mono_ae_real hFk (hstrip.mono fun z hz ↦ hk z hz)
    _ = ENNReal.ofReal (min c 1).toReal * eLpNorm (G (R k)) p stripMeasure := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hδ.le]
    _ ≤ c * (ENNReal.LpAddConst p * (N + N)) := by
        rw [ENNReal.ofReal_toReal hc1]
        exact mul_le_mul' (min_le_left _ _) (hGn _)
    _ ≤ ε := hcε.le

/-! ### Elementary inequalities for exponential weights -/

/-- Beyond distance `T`, the weight `e^{-κ a}` is at most `e^{-κ T / 2}` times `e^{-κ a / 2}`. -/
theorem exp_neg_mul_le_of_le {κ T a : ℝ} (hκ : 0 ≤ κ) (ha : T ≤ a) :
    exp (-(κ * a)) ≤ exp (-(κ / 2 * T)) * exp (-(κ / 2 * a)) := by
  rw [← exp_add, exp_le_exp]
  nlinarith

/-- Within distance `T`, the weight `e^{-κ a / 2}` is at least `e^{-κ T / 2}`. -/
theorem one_le_exp_mul_exp_neg_of_le {κ T a : ℝ} (hκ : 0 ≤ κ) (ha : a ≤ T) :
    1 ≤ exp (κ / 2 * T) * exp (-(κ / 2 * a)) := by
  rw [← exp_add]
  exact one_le_exp (by nlinarith)

/-- On the neck, `e^{-κ (R - |s|)}` is the larger of `e^{-κ (s + R)}` and `e^{-κ (R - s)}`. -/
theorem mul_exp_neg_mul_sub_abs_le {C : ℝ} (hC : 0 ≤ C) (κ R s : ℝ) :
    C * exp (-(κ * (R - |s|))) ≤ C * exp (-(κ * (s + R))) + C * exp (-(κ * (R - s))) := by
  rcases abs_cases s with ⟨hs, -⟩ | ⟨hs, -⟩
  · rw [hs]
    linarith [mul_nonneg hC (exp_pos (-(κ * (s + R)))).le]
  · rw [hs, sub_neg_eq_add, add_comm R]
    linarith [mul_nonneg hC (exp_pos (-(κ * (R - s)))).le]

/-- Lowering the rate and taking the absolute value of the constant weakens an exponential bound. -/
theorem mul_exp_neg_mul_abs_le {κ κ' C s : ℝ} (hκ : κ ≤ κ') :
    C * exp (-(κ' * |s|)) ≤ |C| * exp (-(κ * |s|)) :=
  mul_le_mul (le_abs_self _) (exp_le_exp.2
    (neg_le_neg (mul_le_mul_of_nonneg_right hκ (abs_nonneg s)))) (exp_pos _).le (abs_nonneg _)

/-- A continuous function on the plane that is at most `C e^{-κ |s|}` on the strip `ℝ × [0, 1]` for
`|s| ≥ R` is at most `C' e^{-κ |s|}` on the whole strip, for some `C'`. -/
theorem exists_forall_le_mul_exp_of_le_abs {f : ℝ × ℝ → ℝ} (hf : Continuous f) {κ C R : ℝ}
    (h : ∀ s, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1, f (s, t) ≤ C * exp (-(κ * |s|))) :
    ∃ C', ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, f (s, t) ≤ C' * exp (-(κ * |s|)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-R) R ×ˢ Icc (0 : ℝ) 1))
    |>.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C (|M| * exp (|κ| * R)), fun s t ht ↦ ?_⟩
  rcases le_total R |s| with hs | hs
  · exact (h s hs t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · have hκ : κ * |s| ≤ |κ| * R :=
      mul_le_mul (le_abs_self κ) hs (abs_nonneg s) (abs_nonneg κ)
    calc f (s, t) ≤ |M| := (le_abs_self _).trans
          ((hM _ ⟨abs_le.1 hs, ht⟩).trans (le_abs_self M))
      _ ≤ |M| * (exp (|κ| * R) * exp (-(κ * |s|))) := by
          rw [← exp_add]
          exact le_mul_of_one_le_right (abs_nonneg _) (one_le_exp (by linarith))
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

/-- **The weight bound on the windows.** If `J ≤ ε` and `|a| ≤ T` or `|b| ≤ T`, then `J` is at
most `(ε e^{κ T / 2} + K e^{-κ T / 2}) (e^{-κ |a| / 2} + e^{-κ |b| / 2})` for `κ, ε, K ≥ 0`. -/
theorem le_mul_add_of_le_of_abs_le {J ε K κ T a b : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (h : J ≤ ε) (hab : |a| ≤ T ∨ |b| ≤ T) :
    J ≤ (ε * exp (κ / 2 * T) + K * exp (-(κ / 2 * T))) *
      (exp (-(κ / 2 * |a|)) + exp (-(κ / 2 * |b|))) := by
  have hEa : 0 ≤ exp (-(κ / 2 * |a|)) := (exp_pos _).le
  have hEb : 0 ≤ exp (-(κ / 2 * |b|)) := (exp_pos _).le
  have hK₁ : 0 ≤ ε * exp (κ / 2 * T) := mul_nonneg hε (exp_pos _).le
  have hK₂ : 0 ≤ K * exp (-(κ / 2 * T)) := mul_nonneg hK (exp_pos _).le
  rcases hab with hab | hab
  · have h1 := mul_le_mul_of_nonneg_left (one_le_exp_mul_exp_neg_of_le hκ hab) hε
    nlinarith [mul_nonneg hK₂ (add_nonneg hEa hEb), mul_nonneg hK₁ hEb]
  · have h1 := mul_le_mul_of_nonneg_left (one_le_exp_mul_exp_neg_of_le hκ hab) hε
    nlinarith [mul_nonneg hK₂ (add_nonneg hEa hEb), mul_nonneg hK₁ hEa]

/-- **Choosing the window size.** For `κ, δ > 0`, every constant `A` and every bound `M`, there
is a window size `T ≥ M` whose exponential tail `A e^{-κ T}` is at most `δ`, together with the
`ε > 0` for which `ε e^{κ T} = δ`. -/
theorem exists_le_and_mul_exp_neg_le {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (A M : ℝ) :
    ∃ T, M ≤ T ∧ A * exp (-(κ * T)) ≤ δ ∧ ∃ ε > 0, ε * exp (κ * T) = δ := by
  have htail : Tendsto (fun T ↦ A * exp (-(κ * T))) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hκ))).const_mul A)
  obtain ⟨T, hTδ, hT⟩ := ((htail.eventually (ge_mem_nhds hδ)).and (eventually_ge_atTop M)).exists
  exact ⟨T, hT, hTδ, δ / exp (κ * T), by positivity, div_mul_cancel₀ _ (exp_pos _).ne'⟩

end TauCeti.StripSobolev
