/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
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
(`TauCeti.StripSobolev.exists_forall_le_mul_exp_of_le_abs`), two such bounds near the ends hold at a
common rate and with a common constant
(`TauCeti.StripSobolev.exists_pos_eventually_le_mul_exp_of_forall_le_mul_exp_abs`), and the
difference of two maps with the same exponential asymptotics has such a bound together with its
first derivatives
(`TauCeti.StripSobolev.exists_forall_norm_jet_sub_le_exp`).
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

/-- A continuous function on the plane that is at most `C e^{-κ |s|}` on the strip `ℝ × [0, 1]` for
`|s| ≥ R` is at most `C' e^{-κ |s|}` on the whole strip, for some `C'`. -/
theorem exists_forall_le_mul_exp_of_le_abs {f : ℝ × ℝ → ℝ} (hf : Continuous f) {κ C R : ℝ}
    (h : ∀ s, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1, f (s, t) ≤ C * exp (-(κ * |s|))) :
    ∃ C', ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, f (s, t) ≤ C' * exp (-(κ * |s|)) := by
  -- The supremum `g s` of `f (s, ·)` over `[0, 1]` is continuous and bounds `f (s, t)`.
  set g : ℝ → ℝ := fun s ↦ sSup ((fun t ↦ f (s, t)) '' Icc 0 1)
  have hg : Continuous g := isCompact_Icc.continuous_sSup (f := fun s t ↦ f (s, t)) hf
  have hfg (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f (s, t) ≤ g s :=
    le_csSup (isCompact_Icc.bddAbove_image (hf.comp (.prodMk_right s)).continuousOn) ⟨t, ht, rfl⟩
  have hev : ∀ᶠ s in cocompact ℝ, g s ≤ C * exp (-(κ * ‖s‖)) := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with s hs
    rw [Real.norm_eq_abs] at hs ⊢
    refine csSup_le ((nonempty_Icc.2 zero_le_one).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h s hs t ht
  obtain ⟨C', hC'⟩ := exists_forall_le_mul_exp_of_eventually_le hg hev
  simp only [Real.norm_eq_abs] at hC'
  exact ⟨C', fun s t ht ↦ (hfg s ht).trans (hC' s)⟩

/-- **A common rate for two exponential estimates at the ends.** Let `a₁ s t` and `b₁ s t` be at
most `C₁ e^{-κ₁ |s|}` for `s ≤ -R₁` and for `s ≥ R₁` respectively, and `a₂ s t` and `b₂ s t` at most
`C₂ e^{-κ₂ |s|}` for `s ≤ -R₂` and for `s ≥ R₂`, for all `t` in a set `I`, with `κ₁, κ₂ > 0`. Then
for one `κ > 0` and one `C` the `aᵢ s t` are at most `C e^{κ s}` near `-∞` and the `bᵢ s t` at most
`C e^{-κ s}` near `∞`, uniformly in `t ∈ I`. -/
theorem exists_pos_eventually_le_mul_exp_of_forall_le_mul_exp_abs {ι : Type*} {I : Set ι}
    {a₁ b₁ a₂ b₂ : ℝ → ι → ℝ} {κ₁ κ₂ C₁ C₂ R₁ R₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (h₁ : ∀ s, ∀ t ∈ I, (s ≤ -R₁ → a₁ s t ≤ C₁ * exp (-(κ₁ * |s|))) ∧
      (R₁ ≤ s → b₁ s t ≤ C₁ * exp (-(κ₁ * |s|))))
    (h₂ : ∀ s, ∀ t ∈ I, (s ≤ -R₂ → a₂ s t ≤ C₂ * exp (-(κ₂ * |s|))) ∧
      (R₂ ≤ s → b₂ s t ≤ C₂ * exp (-(κ₂ * |s|)))) :
    ∃ κ > 0, ∃ C, (∀ᶠ s in atBot, ∀ t ∈ I, a₁ s t ≤ C * exp (κ * s)) ∧
      (∀ᶠ s in atTop, ∀ t ∈ I, b₁ s t ≤ C * exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ I, a₂ s t ≤ C * exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ I, b₂ s t ≤ C * exp (-(κ * s)) := by
  -- Weaken both estimates to the smaller rate and the larger constant.
  have hle {κ' C' : ℝ} (hκ' : min κ₁ κ₂ ≤ κ') (hC' : C' ≤ max |C₁| |C₂|) (s : ℝ) :
      C' * exp (-(κ' * |s|)) ≤ max |C₁| |C₂| * exp (-(min κ₁ κ₂ * |s|)) :=
    mul_exp_neg_mul_le_mul_exp_neg_mul hC' ((abs_nonneg _).trans (le_max_left _ _)) hκ'
      (abs_nonneg s)
  have hC₁ : C₁ ≤ max |C₁| |C₂| := (le_abs_self _).trans (le_max_left _ _)
  have hC₂ : C₂ ≤ max |C₁| |C₂| := (le_abs_self _).trans (le_max_right _ _)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max |C₁| |C₂|, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_le_atBot (-R₁), eventually_le_atBot 0] with s hs hs0 t ht
    simpa [abs_of_nonpos hs0] using ((h₁ s t ht).1 hs).trans (hle (min_le_left _ _) hC₁ s)
  · filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa [abs_of_nonneg hs0] using ((h₁ s t ht).2 hs).trans (hle (min_le_left _ _) hC₁ s)
  · filter_upwards [eventually_le_atBot (-R₂), eventually_le_atBot 0] with s hs hs0 t ht
    simpa [abs_of_nonpos hs0] using ((h₂ s t ht).1 hs).trans (hle (min_le_right _ _) hC₂ s)
  · filter_upwards [eventually_ge_atTop R₂, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa [abs_of_nonneg hs0] using ((h₂ s t ht).2 hs).trans (hle (min_le_right _ _) hC₂ s)

/-- **The difference of two maps with the same exponential asymptotics.** Let `u` and `v` be `C¹`
maps that converge exponentially with their derivatives at both ends of the strip `ℝ × [0, 1]`, to
the same values `y₋(t)`, `y₊(t)` and derivatives `Λ₋(t)`, `Λ₊(t)`, at the rates `κ₁` and `κ₂`. Then
the jet of `v - u` is at most `C e^{-min(κ₁, κ₂) |s|}` on the strip. -/
theorem exists_forall_norm_jet_sub_le_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {ym yp : ℝ → V}
    {Λm Λp : ℝ → ℝ × ℝ →L[ℝ] V} {κ₁ κ₂ C₁ C₂ R₁ R₂ : ℝ}
    (hdu : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -R₁ → ‖u (s, t) - ym t‖ + ‖fderiv ℝ u (s, t) - Λm t‖ ≤ C₁ * exp (-(κ₁ * |s|))) ∧
      (R₁ ≤ s → ‖u (s, t) - yp t‖ + ‖fderiv ℝ u (s, t) - Λp t‖ ≤ C₁ * exp (-(κ₁ * |s|))))
    (hdv : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -R₂ → ‖v (s, t) - ym t‖ + ‖fderiv ℝ v (s, t) - Λm t‖ ≤ C₂ * exp (-(κ₂ * |s|))) ∧
      (R₂ ≤ s → ‖v (s, t) - yp t‖ + ‖fderiv ℝ v (s, t) - Λp t‖ ≤ C₂ * exp (-(κ₂ * |s|)))) :
    ∃ C, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖jet (v - u) (s, t)‖ ≤ C * exp (-(min κ₁ κ₂ * |s|)) := by
  set κ := min κ₁ κ₂
  -- The jet of `v - u` is bounded by the distances of `u` and `v` to the common limit, so it decays
  -- at the slower of the two rates wherever both distances do.
  have hend {z : ℝ × ℝ} {y : V} {Λ : ℝ × ℝ →L[ℝ] V}
      (h₂ : ‖v z - y‖ + ‖fderiv ℝ v z - Λ‖ ≤ C₂ * exp (-(κ₂ * |z.1|)))
      (h₁ : ‖u z - y‖ + ‖fderiv ℝ u z - Λ‖ ≤ C₁ * exp (-(κ₁ * |z.1|))) :
      ‖jet (v - u) z‖ ≤ |C₂| * exp (-(κ * |z.1|)) + |C₁| * exp (-(κ * |z.1|)) :=
    (norm_jet_sub_le_add (hv.differentiable (by simp) z)
      (hu.differentiable (by simp) z) y Λ).trans (add_le_add
      (h₂.trans (mul_exp_neg_mul_le_mul_exp_neg_mul (le_abs_self _) (abs_nonneg _)
        (min_le_right _ _) (abs_nonneg _)))
      (h₁.trans (mul_exp_neg_mul_le_mul_exp_neg_mul (le_abs_self _) (abs_nonneg _)
        (min_le_left _ _) (abs_nonneg _))))
  refine exists_forall_le_mul_exp_of_le_abs (R := max R₁ R₂) (C := |C₂| + |C₁|)
    (continuous_jet (hv.sub hu)).norm fun s hs t ht ↦ ?_
  rw [add_mul]
  rcases le_abs'.1 hs with hs | hs
  · exact hend ((hdv s t ht).1 (by linarith [le_max_right R₁ R₂]))
      ((hdu s t ht).1 (by linarith [le_max_left R₁ R₂]))
  · exact hend ((hdv s t ht).2 ((le_max_right _ _).trans hs))
      ((hdu s t ht).2 ((le_max_left _ _).trans hs))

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
