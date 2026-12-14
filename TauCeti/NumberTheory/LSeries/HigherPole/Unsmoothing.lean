/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HigherPole.Smoothed.Limit

/-!
# Monotone unsmoothing and Delange's theorem for poles of integer order

Let `α` be nonnegative and nondecreasing on `(0, ∞)`, and put
`J(t) = w_k(t) exp (-a t) α(t)`, where `w_k = delangeWeight k`. Suppose that for every bandwidth
`λ > 0` the smoothings `∫ t in (0, ∞), J(t) K_λ(t - T)` by the squared-sinc kernel
`K_λ = squaredSinc λ` exist and tend to `C` as `T → ∞`. Then `J(t) → C`, and since
`w_k(t) t ^ k → 1`, also `α(t) / (exp (a t) t ^ k) → C`. This is `monotoneUnsmoothing`; no
growth bound on `α` is assumed, the bound on `J` is derived.

Combined with `delangeSmoothedLimit`, which provides these smoothed limits with `C = A / k!` when
the Laplace transform of `α` satisfies `PoleBoundary F a k A`, this gives Delange's theorem
`delangeLaplace`: `α(t) ~ (A / k!) exp (a t) t ^ k`.

The argument compares `J` with its smoothing on a window of half-width `h`. On
`(T, T + 2h]` monotonicity of `α`, the slow variation of `w_k` and the factor `exp (-a t)` give
`J(t) ≥ exp (-h) exp (-2|a|h) J(T)` for large `T`, and the kernel `K_λ` has mass at least
`1 - 2 / (π λ h)` on `[-h, h]`; this bounds `J(T)` from above by the smoothing centred at
`T + h`. On `(T - 2h, T]` the reverse comparison, together with the tail bound of the kernel
and a global bound for `J`, bounds `J(T)` from below by the smoothing centred at `T - h`. The
bandwidth `λ = h⁻²` makes both errors tend to zero with `h`.

## Main results

* `TauCeti.HigherPoleTauberian.monotoneUnsmoothing`: smoothed limits at every bandwidth give
  `α(t) / (exp (a t) t ^ k) → C`.
* `TauCeti.HigherPoleTauberian.delangeLaplace`: Delange's theorem for a pole of order `k + 1`.

## References

* H. Delange, *Généralisation du théorème de Ikehara*, Ann. Sci. École Norm. Sup. (3) **71**
  (1954), 213–242: §3.4.1–3.4.2, pp. 227–228 (the bound for the counting function and the two
  inequalities obtained from monotonicity), and Theorem III, §5.2.1, pp. 235–238, for an integral
  exponent.
-/

public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace TauCeti.HigherPoleTauberian

/-! ### Windows of the squared-sinc kernel -/

/-- The mass of the translated kernel `K_λ(· - c)` on `(c - h, c + h]` is that of `K_λ` on
`[-h, h]`. -/
private theorem integral_Ioc_squaredSinc_sub (ell c : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∫ t in Ioc (c - h) (c + h), squaredSinc ell (t - c) = ∫ v in -h..h, squaredSinc ell v := by
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_right,
    sub_sub_cancel_left, add_sub_cancel_left]

/-- The mass of the translated kernel `K_λ(· - c)` on `{t | h ≤ |t - c|}` is that of `K_λ` on
`{v | h ≤ |v|}`. -/
private theorem integral_squaredSinc_sub_tail (ell c h : ℝ) :
    ∫ t in {t | h ≤ |t - c|}, squaredSinc ell (t - c) =
      ∫ v in {v | h ≤ |v|}, squaredSinc ell v := by
  rw [← integral_indicator (measurableSet_le measurable_const (by fun_prop)),
    ← integral_indicator (measurableSet_le measurable_const continuous_abs.measurable),
    ← integral_sub_right_eq_self ({v : ℝ | h ≤ |v|}.indicator (squaredSinc ell)) c]
  simp only [indicator_apply, mem_ofPred_eq]

variable {ell c h B M : ℝ} {f : ℝ → ℝ}

/-- **Lower window bound.** If `f ≥ 0` on `(0, ∞)` and `f ≥ B ≥ 0` on the window
`(c - h, c + h] ⊆ (0, ∞)`, then the smoothing of `f` by `K_λ(· - c)` is at least
`B (1 - 2 / (π λ h))`. -/
private theorem mul_le_integral_mul_squaredSinc_sub (hell : 0 < ell) (hh : 0 < h) (hch : h ≤ c)
    (hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t)
    (hf : IntegrableOn (fun t ↦ f t * squaredSinc ell (t - c)) (Ioi 0)) (hB : 0 ≤ B)
    (hBf : ∀ t ∈ Ioc (c - h) (c + h), B ≤ f t) :
    B * (1 - 2 / (π * ell * h)) ≤ ∫ t in Ioi 0, f t * squaredSinc ell (t - c) := by
  have hW : Ioc (c - h) (c + h) ⊆ Ioi 0 := fun t ht ↦ mem_Ioi.2 (by linarith [ht.1])
  have hK : Integrable fun t ↦ squaredSinc ell (t - c) :=
    (integrable_squaredSinc ell).comp_sub_right c
  calc B * (1 - 2 / (π * ell * h))
      ≤ B * ∫ t in Ioc (c - h) (c + h), squaredSinc ell (t - c) := by
        rw [integral_Ioc_squaredSinc_sub ell c hh.le]
        exact mul_le_mul_of_nonneg_left (one_sub_le_intervalIntegral_squaredSinc hell hh) hB
    _ = ∫ t in Ioc (c - h) (c + h), B * squaredSinc ell (t - c) := (integral_const_mul _ _).symm
    _ ≤ ∫ t in Ioc (c - h) (c + h), f t * squaredSinc ell (t - c) :=
        setIntegral_mono_on (hK.integrableOn.const_mul B) (hf.mono_set hW) measurableSet_Ioc
          fun t ht ↦ mul_le_mul_of_nonneg_right (hBf t ht) (squaredSinc_nonneg hell.le _)
    _ ≤ ∫ t in Ioi 0, f t * squaredSinc ell (t - c) :=
        setIntegral_mono_set hf ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _
          fun t ht ↦ mul_nonneg (hf0 t ht) (squaredSinc_nonneg hell.le _))) (ae_of_all _ hW)

/-- **Upper window bound.** If `0 ≤ f ≤ M` on `(0, ∞)` and `f ≤ B` on the window
`(c - h, c + h] ⊆ (0, ∞)`, with `B ≥ 0`, then the smoothing of `f` by `K_λ(· - c)` is at most
`B + M (2 / (π λ h))`. -/
private theorem integral_mul_squaredSinc_sub_le (hell : 0 < ell) (hh : 0 < h) (hch : h ≤ c)
    (hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) (hfM : ∀ t ∈ Ioi (0 : ℝ), f t ≤ M)
    (hf : IntegrableOn (fun t ↦ f t * squaredSinc ell (t - c)) (Ioi 0)) (hB : 0 ≤ B)
    (hfB : ∀ t ∈ Ioc (c - h) (c + h), f t ≤ B) :
    ∫ t in Ioi 0, f t * squaredSinc ell (t - c) ≤ B + M * (2 / (π * ell * h)) := by
  have hW : Ioc (c - h) (c + h) ⊆ Ioi 0 := fun t ht ↦ mem_Ioi.2 (by linarith [ht.1])
  have hK : Integrable fun t ↦ squaredSinc ell (t - c) :=
    (integrable_squaredSinc ell).comp_sub_right c
  have hKnn : ∀ t, 0 ≤ squaredSinc ell (t - c) := fun t ↦ squaredSinc_nonneg hell.le _
  have hc : c ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
  have hM : 0 ≤ M := (hf0 c hc).trans (hfM c hc)
  -- Outside the window, `|t - c| ≥ h`.
  have hout : Ioi 0 \ Ioc (c - h) (c + h) ⊆ {t | h ≤ |t - c|} := by
    intro t ht
    simp only [Set.mem_sdiff, mem_Ioc, not_and_or, not_lt, not_le] at ht
    rw [mem_ofPred_eq, le_abs]
    rcases ht.2 with ht | ht
    · right
      linarith
    · left
      linarith
  rw [← integral_inter_add_sdiff measurableSet_Ioc hf, inter_eq_right.2 hW]
  gcongr ?_ + ?_
  · calc ∫ t in Ioc (c - h) (c + h), f t * squaredSinc ell (t - c)
        ≤ ∫ t in Ioc (c - h) (c + h), B * squaredSinc ell (t - c) :=
          setIntegral_mono_on (hf.mono_set hW) (hK.integrableOn.const_mul B) measurableSet_Ioc
            fun t ht ↦ mul_le_mul_of_nonneg_right (hfB t ht) (hKnn t)
      _ = B * ∫ t in Ioc (c - h) (c + h), squaredSinc ell (t - c) := integral_const_mul _ _
      _ ≤ B * ∫ t, squaredSinc ell (t - c) :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hK (ae_of_all _ hKnn)) hB
      _ = B := by rw [integral_sub_right_eq_self (squaredSinc ell) c, squaredSinc_mass hell,
          mul_one]
  · calc ∫ t in Ioi 0 \ Ioc (c - h) (c + h), f t * squaredSinc ell (t - c)
        ≤ ∫ t in Ioi 0 \ Ioc (c - h) (c + h), M * squaredSinc ell (t - c) :=
          setIntegral_mono_on (hf.mono_set sdiff_subset) (hK.integrableOn.const_mul M)
            (measurableSet_Ioi.diff measurableSet_Ioc)
            fun t ht ↦ mul_le_mul_of_nonneg_right (hfM t ht.1) (hKnn t)
      _ ≤ ∫ t in {t | h ≤ |t - c|}, M * squaredSinc ell (t - c) :=
          setIntegral_mono_set (hK.const_mul M).integrableOn
            (ae_of_all _ fun t ↦ mul_nonneg hM (hKnn t)) (ae_of_all _ hout)
      _ = M * ∫ v in {v | h ≤ |v|}, squaredSinc ell v := by
          rw [integral_const_mul, integral_squaredSinc_sub_tail]
      _ ≤ M * (2 / (π * ell * h)) :=
          mul_le_mul_of_nonneg_left (integral_squaredSinc_tail_le hell.le hh) hM

/-! ### Comparing the weighted function on a window -/

variable {α : ℝ → ℝ} {a C : ℝ} {k : ℕ}

/-- For every `h > 0`, eventually `w_k(T + s)` lies between `exp (-h) w_k(T)` and `exp h w_k(T)`
for all `|s| ≤ 2h`. -/
private theorem eventually_delangeWeight_add_mem (k : ℕ) (hh : 0 < h) :
    ∀ᶠ T in atTop, 0 < T ∧ ∀ s ∈ Icc (-(2 * h)) (2 * h),
      Real.exp (-h) * delangeWeight k T ≤ delangeWeight k (T + s) ∧
        delangeWeight k (T + s) ≤ Real.exp h * delangeWeight k T := by
  have hε : 0 < 1 - Real.exp (-h) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  -- `2 - exp (-h) ≤ exp h`, as `exp h + exp (-h) ≥ (1 + h) + (1 - h)`.
  have hsum : 2 - Real.exp (-h) ≤ Real.exp h := by
    linarith [Real.add_one_le_exp h, Real.add_one_le_exp (-h)]
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_delangeWeight_add_div k (2 * h)) _ hε, eventually_gt_atTop 0]
    with T hT hT0
  refine ⟨hT0, fun s hs ↦ ?_⟩
  have hw := delangeWeight_pos (k := k) hT0
  have hd := hT s hs
  rw [Real.dist_eq, abs_lt] at hd
  constructor
  · rw [← le_div_iff₀ hw]
    linarith
  · rw [← div_le_iff₀ hw]
    linarith

/-- `exp (-a t)` changes by at most the factor `exp (2|a|h)` when `|t - T| ≤ 2h`. -/
private theorem exp_neg_mul_le_exp_mul_exp_neg_mul {t T : ℝ} (htT : |t - T| ≤ 2 * h) :
    Real.exp (-a * t) ≤ Real.exp (2 * |a| * h) * Real.exp (-a * T) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have := (le_abs_self (a * (T - t))).trans_eq (abs_mul a (T - t))
  have := mul_le_mul_of_nonneg_left ((abs_sub_comm T t).le.trans htT) (abs_nonneg a)
  linarith

/-- The weighted function `J = w_k exp (-a ·) α` is nonnegative on `(0, ∞)` when `α` is. -/
private theorem delangeWeight_mul_exp_mul_nonneg (hα0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ α t) :
    ∀ t ∈ Ioi (0 : ℝ), 0 ≤ delangeWeight k t * Real.exp (-a * t) * α t := fun t ht ↦
  mul_nonneg (mul_nonneg (delangeWeight_nonneg (mem_Ioi.1 ht).le) (Real.exp_pos _).le) (hα0 t ht)

/-- On `(T, T + 2h]`, eventually `J(t) ≥ exp (-h) exp (-2|a|h) J(T)`, with
`J = w_k exp (-a ·) α`, so `J(T)` is bounded by the smoothing centred at `T + h`. -/
private theorem eventually_mul_le_integral (hα : MonotoneOn α (Ioi 0))
    (hα0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ α t)
    (hint : ∀ T : ℝ, IntegrableOn (fun t ↦
      delangeWeight k t * Real.exp (-a * t) * α t * squaredSinc ell (t - T)) (Ioi 0))
    (hell : 0 < ell) (hh : 0 < h) :
    ∀ᶠ T in atTop, Real.exp (-h) * Real.exp (-(2 * |a| * h)) *
        (delangeWeight k T * Real.exp (-a * T) * α T) * (1 - 2 / (π * ell * h)) ≤
      ∫ t in Ioi 0, delangeWeight k t * Real.exp (-a * t) * α t *
        squaredSinc ell (t - (T + h)) := by
  filter_upwards [eventually_delangeWeight_add_mem k hh] with T ⟨hT, hw⟩
  have hT' : T ∈ Ioi (0 : ℝ) := mem_Ioi.2 hT
  refine mul_le_integral_mul_squaredSinc_sub hell hh (by linarith)
    (delangeWeight_mul_exp_mul_nonneg hα0) (hint _)
    (mul_nonneg (by positivity) (delangeWeight_mul_exp_mul_nonneg hα0 T hT')) fun t ht ↦ ?_
  have ht₁ : T < t := by linarith [ht.1]
  have ht₂ : t ≤ T + 2 * h := by linarith [ht.2]
  have htT : |t - T| ≤ 2 * h := by rw [abs_le]; constructor <;> linarith
  have ht0 : t ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
  have hwt := (hw (t - T) ⟨by linarith, by linarith⟩).1
  rw [add_sub_cancel] at hwt
  have hexp : Real.exp (-(2 * |a| * h)) * Real.exp (-a * T) ≤ Real.exp (-a * t) := by
    have := exp_neg_mul_le_exp_mul_exp_neg_mul (a := a) (h := h)
      (show |T - t| ≤ 2 * h by rwa [abs_sub_comm])
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact this
  have hwt0 := delangeWeight_nonneg (k := k) (mem_Ioi.1 ht0).le
  calc Real.exp (-h) * Real.exp (-(2 * |a| * h)) *
        (delangeWeight k T * Real.exp (-a * T) * α T)
      = (Real.exp (-h) * delangeWeight k T) *
          (Real.exp (-(2 * |a| * h)) * Real.exp (-a * T)) * α T := by ring
    _ ≤ delangeWeight k t * Real.exp (-a * t) * α t :=
      mul_le_mul (mul_le_mul hwt hexp (by positivity) hwt0) (hα hT' ht0 ht₁.le) (hα0 T hT')
        (mul_nonneg hwt0 (Real.exp_pos _).le)

/-- On `(T - 2h, T]`, eventually `J(t) ≤ exp h exp (2|a|h) J(T)`, so with a global bound `M` for
`J`, the smoothing centred at `T - h` is at most `exp h exp (2|a|h) J(T) + M (2 / (π λ h))`. -/
private theorem eventually_integral_le (hα : MonotoneOn α (Ioi 0))
    (hα0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ α t)
    (hJM : ∀ t ∈ Ioi (0 : ℝ), delangeWeight k t * Real.exp (-a * t) * α t ≤ M)
    (hint : ∀ T : ℝ, IntegrableOn (fun t ↦
      delangeWeight k t * Real.exp (-a * t) * α t * squaredSinc ell (t - T)) (Ioi 0))
    (hell : 0 < ell) (hh : 0 < h) :
    ∀ᶠ T in atTop, ∫ t in Ioi 0, delangeWeight k t * Real.exp (-a * t) * α t *
        squaredSinc ell (t - (T - h)) ≤
      Real.exp h * Real.exp (2 * |a| * h) * (delangeWeight k T * Real.exp (-a * T) * α T) +
        M * (2 / (π * ell * h)) := by
  filter_upwards [eventually_delangeWeight_add_mem k hh, eventually_ge_atTop (2 * h)]
    with T ⟨hT, hw⟩ hT2
  have hT' : T ∈ Ioi (0 : ℝ) := mem_Ioi.2 hT
  refine integral_mul_squaredSinc_sub_le hell hh (by linarith)
    (delangeWeight_mul_exp_mul_nonneg hα0) hJM (hint _)
    (mul_nonneg (by positivity) (delangeWeight_mul_exp_mul_nonneg hα0 T hT')) fun t ht ↦ ?_
  have ht₁ : T - 2 * h < t := by linarith [ht.1]
  have ht₂ : t ≤ T := by linarith [ht.2]
  have htT : |t - T| ≤ 2 * h := by rw [abs_le]; constructor <;> linarith
  have ht0 : t ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
  have hwt := (hw (t - T) ⟨by linarith, by linarith⟩).2
  rw [add_sub_cancel] at hwt
  have hwT0 : 0 ≤ Real.exp h * delangeWeight k T :=
    mul_nonneg (Real.exp_pos _).le (delangeWeight_nonneg hT.le)
  calc delangeWeight k t * Real.exp (-a * t) * α t
      ≤ (Real.exp h * delangeWeight k T) *
          (Real.exp (2 * |a| * h) * Real.exp (-a * T)) * α T :=
        mul_le_mul (mul_le_mul hwt (exp_neg_mul_le_exp_mul_exp_neg_mul htT) (Real.exp_pos _).le
          hwT0) (hα ht0 hT' ht₂) (hα0 t ht0) (mul_nonneg hwT0 (by positivity))
    _ = Real.exp h * Real.exp (2 * |a| * h) * (delangeWeight k T * Real.exp (-a * T) * α T) := by
        ring

/-! ### Monotone unsmoothing -/

/-- The weighted function `J = w_k exp (-a ·) α` is bounded on `(0, ∞)` as soon as one of its
smoothings converges. -/
private theorem exists_delangeWeight_mul_exp_mul_le (hα : MonotoneOn α (Ioi 0))
    (hα0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ α t)
    (hint : ∀ T : ℝ, IntegrableOn (fun t ↦
      delangeWeight k t * Real.exp (-a * t) * α t * squaredSinc 1 (t - T)) (Ioi 0))
    (hlim : Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
      delangeWeight k t * Real.exp (-a * t) * α t * squaredSinc 1 (t - T)) atTop (𝓝 C)) :
    ∃ M, ∀ t ∈ Ioi (0 : ℝ), delangeWeight k t * Real.exp (-a * t) * α t ≤ M := by
  -- With `λ = 1` and `h = 2`, the comparison factor is positive since `π > 1`.
  set q : ℝ := Real.exp (-2) * Real.exp (-(2 * |a| * 2)) * (1 - 2 / (π * 1 * 2)) with hq_def
  have hq : 0 < q := by
    have : 2 / (π * 1 * 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [two_le_pi]
    have := sub_pos.2 this
    positivity
  have hshift : Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0, delangeWeight k t * Real.exp (-a * t) * α t *
      squaredSinc 1 (t - (T + 2))) atTop (𝓝 C) :=
    hlim.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((eventually_mul_le_integral hα hα0 hint one_pos
    two_pos).and (hshift.eventually (gt_mem_nhds (lt_add_one C))))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T₁)
    (f := fun t ↦ delangeWeight k t * Real.exp (-a * t)) (by fun_prop)
  refine ⟨max ((C + 1) / q) (B * α T₁), fun t ht ↦ ?_⟩
  rcases le_or_gt T₁ t with htT | htT
  · refine le_max_of_le_left ((le_div_iff₀ hq).2 ?_)
    obtain ⟨h₁, h₂⟩ := hT₁ t htT
    rw [hq_def]
    linarith
  · refine le_max_of_le_right ?_
    have hT₁0 : T₁ ∈ Ioi (0 : ℝ) := mem_Ioi.2 ((mem_Ioi.1 ht).trans htT)
    have hBt := hB t ⟨(mem_Ioi.1 ht).le, htT.le⟩
    rw [Real.norm_eq_abs] at hBt
    exact mul_le_mul ((le_abs_self _).trans hBt) (hα ht hT₁0 htT.le) (hα0 t ht)
      ((abs_nonneg _).trans hBt)

/-- Smoothed limits at every bandwidth give the limit of `J = w_k exp (-a ·) α` itself. -/
private theorem tendsto_delangeWeight_mul_exp_mul (hα : MonotoneOn α (Ioi 0))
    (hα0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ α t)
    (hsmooth : ∀ ell : ℝ, 0 < ell →
      (∀ T : ℝ, IntegrableOn (fun t ↦
        delangeWeight k t * Real.exp (-a * t) * α t * squaredSinc ell (t - T)) (Ioi 0)) ∧
      Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
        delangeWeight k t * Real.exp (-a * t) * α t * squaredSinc ell (t - T)) atTop (𝓝 C)) :
    Tendsto (fun t ↦ delangeWeight k t * Real.exp (-a * t) * α t) atTop (𝓝 C) := by
  obtain ⟨M, hM⟩ := exists_delangeWeight_mul_exp_mul_le hα hα0 (hsmooth 1 one_pos).1
    (hsmooth 1 one_pos).2
  -- With bandwidth `λ = h⁻²` the kernel error `2 / (π λ h)` is `2h / π`.
  have herr : ∀ h : ℝ, 0 < h → 2 / (π * (h ^ 2)⁻¹ * h) = 2 * h / π := fun h hh ↦ by
    field_simp
  -- Moving the centre of the kernel to infinity preserves the smoothed limit.
  have hshift : ∀ ell : ℝ, 0 < ell → ∀ f : ℝ → ℝ, Tendsto f atTop atTop →
      Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0, delangeWeight k t * Real.exp (-a * t) * α t *
        squaredSinc ell (t - f T)) atTop (𝓝 C) :=
    fun ell hell _ hf ↦ (hsmooth ell hell).2.comp hf
  rw [tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · -- Lower bound: compare with the smoothing centred at `T - h`.
    set c := (u + C) / 2
    have hcont : Continuous fun h : ℝ ↦
        c - M * (2 * h / π) - u * (Real.exp h * Real.exp (2 * |a| * h)) := by fun_prop
    obtain ⟨h, hpos, hh⟩ := ((hcont.tendsto 0).eventually (lt_mem_nhds (show 0 < c -
      M * (2 * 0 / π) - u * (Real.exp 0 * Real.exp (2 * |a| * 0)) by
        simp only [c, mul_zero, zero_div, sub_zero, Real.exp_zero, mul_one]
        linarith))).exists_gt
    have hell : 0 < (h ^ 2)⁻¹ := by positivity
    have hsub : Tendsto (fun T : ℝ ↦ T - h) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-h) tendsto_id).congr fun T ↦ (sub_eq_add_neg T h).symm
    filter_upwards [eventually_integral_le hα hα0 hM (hsmooth _ hell).1 hell hpos,
      (hshift _ hell _ hsub).eventually (lt_mem_nhds (show c < C by simp only [c]; linarith))]
      with T h₁ h₂
    rw [herr h hpos] at h₁
    have hQ : 0 < Real.exp h * Real.exp (2 * |a| * h) := by positivity
    exact lt_of_mul_lt_mul_left (by nlinarith) hQ.le
  · -- Upper bound: compare with the smoothing centred at `T + h`.
    set c := (C + u) / 2
    have hcont : Continuous fun h : ℝ ↦
        Real.exp (-h) * Real.exp (-(2 * |a| * h)) * (1 - 2 * h / π) := by fun_prop
    have hq1 : Real.exp (-0) * Real.exp (-(2 * |a| * 0)) * (1 - 2 * 0 / π) = 1 := by simp
    obtain ⟨h, hpos, hq, hcq⟩ := ((hcont.tendsto 0).eventually (lt_mem_nhds (show (0 : ℝ) < _ by
      rw [hq1]; exact one_pos))).and (((hcont.tendsto 0).const_mul u).eventually
      (lt_mem_nhds (show c < u * _ by rw [hq1, mul_one]; simp only [c]; linarith)))
      |>.exists_gt
    have hell : 0 < (h ^ 2)⁻¹ := by positivity
    have hadd : Tendsto (fun T : ℝ ↦ T + h) atTop atTop :=
      tendsto_atTop_add_const_right _ h tendsto_id
    filter_upwards [eventually_mul_le_integral hα hα0 (hsmooth _ hell).1 hell hpos,
      (hshift _ hell _ hadd).eventually
        (gt_mem_nhds (show C < c by simp only [c]; linarith))] with T h₁ h₂
    rw [herr h hpos] at h₁
    exact lt_of_mul_lt_mul_right (by nlinarith) hq.le

/-- **Monotone unsmoothing.** Let `α` be nonnegative and nondecreasing on `(0, ∞)`, and suppose
that for every bandwidth `λ > 0` the smoothings
`∫ t in (0, ∞), w_k(t) exp (-a t) α(t) K_λ(t - T)` exist and tend to `C` as `T → ∞`, where
`w_k = delangeWeight k` and `K_λ = squaredSinc λ`. Then `α(t) / (exp (a t) t ^ k) → C`.

No growth bound on `α` is assumed, and `a` and `C` are arbitrary real numbers (the hypotheses
force `C ≥ 0`). See Delange (1954), §3.4.1–3.4.2. -/
theorem monotoneUnsmoothing (hα : MonotoneOn α (Ioi 0)) (hα0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ α t)
    (hsmooth : ∀ ell : ℝ, 0 < ell →
      (∀ T : ℝ, IntegrableOn (fun t ↦
        delangeWeight k t * Real.exp (-a * t) * α t * squaredSinc ell (t - T)) (Ioi 0)) ∧
      Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
        delangeWeight k t * Real.exp (-a * t) * α t * squaredSinc ell (t - T)) atTop (𝓝 C)) :
    Tendsto (fun t ↦ α t / (Real.exp (a * t) * t ^ k)) atTop (𝓝 C) := by
  have h := (tendsto_delangeWeight_mul_exp_mul hα hα0 hsmooth).div
    (tendsto_delangeWeight_mul_pow_atTop k) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hw := (delangeWeight_pos (k := k) ht).ne'
  rw [Pi.div_apply, neg_mul, Real.exp_neg]
  field_simp

/-- **Delange's theorem for a pole of integer order `k + 1`.** Let `α` be nonnegative and
nondecreasing on `(0, ∞)`, with Laplace transform `F` on `Re s > a`, and let `F` satisfy
`PoleBoundary F a k A`. Then `α(t) / (exp (a t) t ^ k) → A / k!`, that is,
`α(t) ~ (A / k!) exp (a t) t ^ k` when `A ≠ 0`.

No growth bound on `α` is assumed. See Delange (1954), Theorem III, §5.2.1, with the integral
exponent `k + 1`. -/
theorem delangeLaplace {F : ℂ → ℂ} {A : ℝ} (hα : MonotoneOn α (Ioi 0))
    (hα0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ α t)
    (hF : ∀ s : ℂ, a < s.re → HasLaplace (fun t ↦ (α t : ℂ)) s (F s))
    (hboundary : PoleBoundary F a k A) :
    Tendsto (fun t ↦ α t / (Real.exp (a * t) * t ^ k)) atTop (𝓝 (A / k.factorial)) :=
  monotoneUnsmoothing hα hα0 fun _ hell ↦ delangeSmoothedLimit hF hboundary
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hα0)) hell

end TauCeti.HigherPoleTauberian
