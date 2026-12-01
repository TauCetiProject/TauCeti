/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.MetricSpace.LogLipschitz
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.ODE.Gronwall.LogLipschitz
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Order.ProjIcc

/-!
# Existence of integral curves of log-Lipschitz fields

Let `v : ℝ → E → E` be a time-dependent field on a Banach space which is continuous in time and
log-Lipschitz in space (`TauCeti.LogLipschitzWith`), uniformly on a time interval `[a, b]`. Then
through every point there is, at every time of `[a, b]`, an integral curve defined on all of
`[a, b]` (`TauCeti.exists_isIntegralCurveOn_of_logLipschitzWith`). It is unique by
`IsIntegralCurveOn.eqOn_Icc_of_logLipschitz`. As `v` need not be Lipschitz, the Picard–Lindelöf
theorem does not apply. As `E` may be infinite-dimensional, neither does Peano's theorem.

Two approximate integral curves stay close: if the velocities of `γ₁` and `γ₂` differ from the
field along them by at most `ε₁` and `ε₂`, then `dist (γ₁ t) (γ₂ t)` is at most
`exp (1 - s) * (dist (γ₁ a) (γ₂ a) + (ε₁ + ε₂)) ^ s` with `s = exp (-(C + 1) (t - a))`, as long as
the initial distance and the defects are small
(`IsIntegralCurveOn.dist_le_exp_mul_rpow_of_dist_le`). With `ε₂ = 0` this bounds the change in an
integral curve when the field changes by at most `ε₁`.

## The argument

Existence follows Tonelli. The equation with a time lag `h > 0`,

`γ(t) = x + ∫ s in a..t, v s (γ (s - h))`,

determines its solution one time step after another. At most linear growth of the field bounds
the velocities of these solutions independently of `h`, so the lag changes the field along the
curve by an amount that tends to `0` with `h`. The solutions are therefore approximate integral
curves with defect tending to `0`. The estimate above makes them converge uniformly, and their
limit is an integral curve.

## References

* L. Tonelli, *Sulle equazioni funzionali del tipo di Volterra*, Bull. Calcutta Math. Soc. 20
  (1928), 31–48.
* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 3, §3.1 (flows of log-Lipschitz vector fields).
-/

public section

open Filter Function MeasureTheory Real Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ≥0}

/-- **Approximate integral curves of a log-Lipschitz field.** Let the fields `v s` be log-Lipschitz
with constant `C` for `s ∈ (a, t)`. Let `γ₁` and `γ₂` be curves on `[a, t]` whose velocities
differ from the field `v` along them by at most `ε₁` and `ε₂`. If
`r = dist (γ₁ a) (γ₂ a) + (ε₁ + ε₂)` is less than `exp (1 - exp ((C + 1) (t - a)))`, then at time
`t` their distance is at most `exp (1 - exp (-(C + 1) (t - a))) * r ^ exp (-(C + 1) (t - a))`. -/
theorem IsIntegralCurveOn.dist_le_exp_mul_rpow_of_dist_le {γ₁ γ₂ : ℝ → E} {v u₁ u₂ : ℝ → E → E}
    {a t : ℝ} {ε₁ ε₂ : ℝ≥0} (hat : a ≤ t)
    (h₁ : IsIntegralCurveOn γ₁ u₁ (Icc a t)) (h₂ : IsIntegralCurveOn γ₂ u₂ (Icc a t))
    (hv : ∀ s ∈ Ioo a t, TauCeti.LogLipschitzWith C (v s))
    (hε₁ : ∀ s ∈ Ioo a t, dist (u₁ s (γ₁ s)) (v s (γ₁ s)) ≤ ε₁)
    (hε₂ : ∀ s ∈ Ioo a t, dist (u₂ s (γ₂ s)) (v s (γ₂ s)) ≤ ε₂)
    (h₀ : dist (γ₁ a) (γ₂ a) + (ε₁ + ε₂) < exp (1 - exp ((C + 1) * (t - a)))) :
    dist (γ₁ t) (γ₂ t) ≤ exp (1 - exp (-((C + 1) * (t - a)))) *
      (dist (γ₁ a) (γ₂ a) + (ε₁ + ε₂)) ^ exp (-((C + 1) * (t - a))) := by
  have h := h₁.dist_add_le_exp_mul_rpow (δ := ε₁ + ε₂) (C := C + 1) hat h₂ (fun s hs hr ↦ ?_)
    (by simpa using h₀)
  · simp only [NNReal.coe_add, NNReal.coe_one] at h
    exact (le_add_of_nonneg_right (by positivity)).trans h
  -- The modulus `ℓ` absorbs the defects: `ε ≤ ℓ(r + ε)` and `ℓ(r) ≤ ℓ(r + ε)` if `r + ε ≤ 1`.
  set r := dist (γ₁ s) (γ₂ s)
  set ε : ℝ≥0 := ε₁ + ε₂ with hε
  have hr0 : 0 ≤ r := dist_nonneg
  have hle : r ≤ r + ε := le_add_of_nonneg_right ε.coe_nonneg
  have hrε : r + ε ≤ (r + ε) * (1 - log (r + ε)) :=
    le_mul_of_one_le_right (by positivity) (by linarith [log_nonpos (by positivity) hr])
  calc dist (u₁ s (γ₁ s)) (u₂ s (γ₂ s))
      ≤ dist (u₁ s (γ₁ s)) (v s (γ₁ s)) + dist (v s (γ₁ s)) (v s (γ₂ s)) +
          dist (v s (γ₂ s)) (u₂ s (γ₂ s)) := dist_triangle4 _ _ _ _
    _ ≤ ε₁ + C * ((r + ε) * (1 - log (r + ε))) + ε₂ := by
        gcongr
        · exact hε₁ s hs
        · exact (hv s hs).dist_le_of_dist_le hle hr
        · exact (dist_comm _ _).trans_le (hε₂ s hs)
    _ ≤ (C + 1 : ℝ≥0) * ((r + ε) * (1 - log (r + ε))) := by
        have hε' : (ε : ℝ) = ε₁ + ε₂ := by simp [hε]
        push_cast
        linarith

namespace TauCeti

section Tonelli

/-- The Picard iterates, starting from the constant `x`, of the equation
`γ(t) = x + ∫ s in a..t, w s (γ (s - h))` with time lag `h`. They are frozen at `x` before
time `a`. -/
private noncomputable def lagIterate (w : ℝ → E → E) (a h : ℝ) (x : E) : ℕ → ℝ → E
  | 0, _ => x
  | n + 1, t => x + ∫ s in a..max a t, w s (lagIterate w a h x n (s - h))

variable {w : ℝ → E → E} {a b h : ℝ} {x : E}

private theorem lagIterate_of_le (n : ℕ) {t : ℝ} (ht : t ≤ a) : lagIterate w a h x n t = x := by
  cases n with
  | zero => rfl
  | succ n => simp [lagIterate, max_eq_left ht]

/-- Each iteration is stationary for one more time step. -/
private theorem lagIterate_succ_eq (hh : 0 ≤ h) (n : ℕ) {t : ℝ} (ht : t ≤ a + n * h) :
    lagIterate w a h x (n + 1) t = lagIterate w a h x n t := by
  induction n generalizing t with
  | zero =>
    have hta : t ≤ a := by simpa using ht
    exact (lagIterate_of_le _ hta).trans (lagIterate_of_le _ hta).symm
  | succ n ih =>
    rw [lagIterate, lagIterate]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (le_max_left _ _)] at hs
    rw [ih]
    have : 0 ≤ n * h := by positivity
    push_cast at ht
    linarith [hs.2.trans (max_le (by linarith : a ≤ a + n * h + h) (by linarith))]

private theorem continuous_lagIterate (hw : Continuous (uncurry w)) (n : ℕ) :
    Continuous (lagIterate w a h x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous fun s ↦ w s (lagIterate w a h x n (s - h)) :=
      hw.comp (continuous_id.prodMk (ih.comp (continuous_id.sub continuous_const)))
    exact continuous_const.add ((intervalIntegral.continuous_primitive
      (fun _ _ ↦ hc.intervalIntegrable _ _) a).comp (continuous_const.max continuous_id))

/-- A curve growing at most like `exp (L (t - a))` has lagged velocities with the same growth. -/
private theorem norm_lag_le (hLL : ∀ s, LogLipschitzWith C (w s)) (hh : 0 ≤ h) {A : ℝ≥0}
    (hA : ∀ s ∈ Icc a b, ‖w s x‖ ≤ A) {γ : ℝ → E}
    (hγ : ∀ t ≤ b, dist (γ t) x + 1 ≤ exp ((A + C) * (max a t - a))) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖w s (γ (s - h))‖ ≤ (A + C) * exp ((A + C) * (s - a)) := by
  have hsa := sub_nonneg.2 hs.1
  have h1 : 1 ≤ exp ((A + C) * (s - a)) := one_le_exp (by positivity)
  have h2 : dist (γ (s - h)) x + 1 ≤ exp ((A + C) * (s - a)) := by
    refine (hγ _ (by linarith [hs.2])).trans ?_
    gcongr
    exact max_le hs.1 (by linarith)
  calc ‖w s (γ (s - h))‖ ≤ ‖w s x‖ + dist (w s (γ (s - h))) (w s x) := by
        rw [dist_eq_norm]
        exact norm_le_norm_add_norm_sub' _ _
    _ ≤ A * exp ((A + C) * (s - a)) + C * exp ((A + C) * (s - a)) := by
        gcongr
        · exact (hA s hs).trans (le_mul_of_one_le_right A.coe_nonneg h1)
        · exact ((hLL s).dist_le_mul_add_one _ _).trans (by gcongr)
    _ = (A + C) * exp ((A + C) * (s - a)) := by ring

/-- Grönwall's bound on the lagged iterates, independent of the lag. -/
private theorem dist_lagIterate_le (hLL : ∀ s, LogLipschitzWith C (w s)) (hh : 0 ≤ h) {A : ℝ≥0}
    (hA : ∀ s ∈ Icc a b, ‖w s x‖ ≤ A) (n : ℕ) {t : ℝ} (ht : t ≤ b) :
    dist (lagIterate w a h x n t) x + 1 ≤ exp ((A + C) * (max a t - a)) := by
  have hpos (t : ℝ) : 1 ≤ exp ((A + C) * (max a t - a)) := one_le_exp (by
    have := sub_nonneg.2 (le_max_left a t)
    positivity)
  induction n generalizing t with
  | zero => simpa [lagIterate] using hpos t
  | succ n ih =>
    rcases le_total t a with hta | hat
    · simpa [lagIterate_of_le _ hta] using hpos t
    rw [lagIterate, dist_self_add_left, max_eq_right hat, ← le_sub_iff_add_le]
    have hint : ∫ s in a..t, (A + C : ℝ) * exp ((A + C) * (s - a)) =
        exp ((A + C) * (t - a)) - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ exp ((A + C) * (s - a)))]
      · simp
      · intro s _
        simpa [mul_comm] using (((hasDerivAt_id' s).sub_const a).const_mul (A + C : ℝ)).exp
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← hint]
    exact intervalIntegral.norm_integral_le_of_norm_le hat
      (ae_of_all _ fun s hs ↦ norm_lag_le hLL hh hA (fun _ ↦ ih) ⟨hs.1.le, hs.2.trans ht⟩)
      (Continuous.intervalIntegrable (by fun_prop) _ _)

variable (hw : Continuous (uncurry w)) (hLL : ∀ s, LogLipschitzWith C (w s))

include hw hLL

/-- A jointly continuous field which is uniformly log-Lipschitz in space has approximate integral
curves with arbitrarily small defect: the solutions of the equation with a small time lag. -/
private theorem exists_approximate_isIntegralCurveOn (a b : ℝ) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ u : ℝ → E, γ a = x ∧ ContinuousOn u (Icc a b) ∧
      (∀ t ∈ Icc a b, γ t = x + ∫ s in a..t, u s) ∧
      ∀ s ∈ Icc a b, dist (u s) (w s (γ s)) ≤ ε := by
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (hw.comp (Continuous.prodMk_left x)).continuousOn
  set A : ℝ≥0 := A₀.toNNReal
  have hA (s : ℝ) (hs : s ∈ Icc a b) : ‖w s x‖ ≤ A := (hA₀ s hs).trans (le_coe_toNNReal A₀)
  -- All velocities are bounded by `M`, and the field varies by at most `ε` over distances below
  -- `δ`. The lag `h` is such that a curve moves by less than `δ` in time `h`.
  set M : ℝ := (A + C) * exp ((A + C) * (b - a))
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformEquicontinuous_iff.1
    (LogLipschitzWith.uniformEquicontinuous hLL) ε hε
  set h : ℝ := δ / (M + 1)
  have hh : 0 < h := by positivity
  have hMh : M * h < δ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / h)
  rw [div_le_iff₀ hh] at hn
  set γ := lagIterate w a h x n
  set u : ℝ → E := fun s ↦ w s (γ (s - h))
  have hu : Continuous u := hw.comp (continuous_id.prodMk
    ((continuous_lagIterate hw n).comp (continuous_id.sub continuous_const)))
  have huM (s : ℝ) (hs : s ∈ Icc a b) : ‖u s‖ ≤ M :=
    (norm_lag_le hLL hh.le hA (fun _ ↦ dist_lagIterate_le hLL hh.le hA n) hs).trans (by
      dsimp only [M]
      gcongr
      exact hs.2)
  have hγa (t : ℝ) (ht : t ≤ a) : γ t = x := lagIterate_of_le n ht
  -- After `n ≥ (b - a) / h` iterations the lagged equation holds on `[a, b]`.
  have hγ (t : ℝ) (ht : t ∈ Icc a b) : γ t = x + ∫ s in a..t, u s := by
    refine (lagIterate_succ_eq hh.le n (by linarith [ht.2])).symm.trans ?_
    rw [lagIterate, max_eq_right ht.1]
  refine ⟨γ, u, hγa a le_rfl, hu.continuousOn, hγ, fun s hs ↦ (hδε _ _ ?_ s).le⟩
  -- Between the times `max a (s - h)` and `s` the curve moves by at most `M h`.
  have hr : max a (s - h) ∈ Icc a s := ⟨le_max_left _ _, max_le hs.1 (by linarith)⟩
  have hlag : γ (s - h) = γ (max a (s - h)) := by
    rcases le_total a (s - h) with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', hγa _ h', hγa a le_rfl]
  rw [hlag, hγ _ ⟨hr.1, hr.2.trans hs.2⟩, hγ s hs, dist_add_left, dist_comm, dist_eq_norm,
    intervalIntegral.integral_interval_sub_left (hu.intervalIntegrable _ _)
      (hu.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun r hr' ↦ ?_).trans_lt
    (lt_of_le_of_lt ?_ hMh)
  · rw [uIoc_of_le hr.2] at hr'
    exact huM r ⟨hr.1.trans hr'.1.le, hr'.2.trans hs.2⟩
  · rw [abs_of_nonneg (sub_nonneg.2 hr.2)]
    gcongr
    linarith [le_max_right a (s - h)]

omit hw in
/-- Approximate integral curves from the same point with defects tending to `0` form a uniform
Cauchy sequence. -/
private theorem uniformCauchySeqOn_of_tendsto_defect {γ u : ℕ → ℝ → E} {e : ℕ → ℝ≥0}
    (he : Tendsto e atTop (𝓝 0)) (hγa : ∀ n, γ n a = x)
    (hγ : ∀ n, IsIntegralCurveOn (γ n) (fun s _ ↦ u n s) (Icc a b))
    (hdef : ∀ n, ∀ s ∈ Icc a b, dist (u n s) (w s (γ n s)) ≤ e n) :
    UniformCauchySeqOn γ atTop (Icc a b) := by
  intro U hU
  obtain ⟨η, hη, hηU⟩ := Metric.mem_uniformity_dist.1 hU
  have hsum : Tendsto (fun p : ℕ × ℕ ↦ (e p.1 + e p.2 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 (he.comp tendsto_fst)).add
      (NNReal.tendsto_coe.2 (he.comp tendsto_snd))
  -- On all of `[a, b]` the distance is at most the Hölder bound at time `b`.
  have hlim := (hsum.rpow_const (p := exp (-((C + 1) * (b - a))))
    (.inr (exp_nonneg _))).const_mul (exp (1 - exp (-((C + 1) * (b - a)))))
  rw [zero_rpow (exp_pos _).ne', mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), hsum.eventually (gt_mem_nhds one_pos),
    hsum.eventually (gt_mem_nhds (exp_pos (1 - exp ((C + 1) * (b - a)))))] with p h₁ h₂ h₃ t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hd : dist (γ p.1 a) (γ p.2 a) = 0 := by rw [hγa, hγa, dist_self]
  have h := ((hγ p.1).mono hsub).dist_le_exp_mul_rpow_of_dist_le (v := w) ht.1
    ((hγ p.2).mono hsub) (fun s _ ↦ hLL s) (ε₁ := e p.1) (ε₂ := e p.2)
    (fun s hs ↦ hdef p.1 s (hsub (Ioo_subset_Icc_self hs)))
    (fun s hs ↦ hdef p.2 s (hsub (Ioo_subset_Icc_self hs))) (by
      rw [hd, zero_add]
      refine h₃.trans_le ?_
      gcongr
      exact ht.2)
  rw [hd, zero_add] at h
  refine hηU (h.trans_lt (lt_of_le_of_lt 
    (monotone_exp_one_sub_exp_neg_mul_rpow (by positivity) h₂.le ?_) h₁))
  gcongr
  exact ht.2

/-- **Forward existence.** Approximate integral curves with defects tending to `0` converge
uniformly, and their limit is an integral curve. -/
private theorem exists_isIntegralCurveOn_of_continuous [CompleteSpace E] (hab : a ≤ b) (x : E) :
    ∃ γ : ℝ → E, γ a = x ∧ IsIntegralCurveOn γ w (Icc a b) := by
  obtain ⟨e, -, he₀, he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  choose γ u hγa hu hγu hdef using fun n ↦
    exists_approximate_isIntegralCurveOn hw hLL a b x (NNReal.coe_pos.2 (he₀ n))
  -- A primitive of a continuous function on `[a, b]` has that function as its velocity.
  have hprim {g q : ℝ → E} (hq : ContinuousOn q (Icc a b))
      (hg : ∀ t ∈ Icc a b, g t = x + ∫ s in a..t, q s) :
      IsIntegralCurveOn g (fun s _ ↦ q s) (Icc a b) := fun t ht ↦
    ((intervalIntegral.hasDerivWithinAt_integral hq (left_mem_Icc.2 hab) ht).const_add
      x).congr_of_mem hg ht
  have hγ (n : ℕ) := hprim (hu n) (hγu n)
  have hcauchy := uniformCauchySeqOn_of_tendsto_defect hLL he hγa hγ hdef
  have hlim (t : ℝ) (ht : t ∈ Icc a b) : ∃ y, Tendsto (γ · t) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hcauchy.cauchySeq ht)
  choose! Γ hΓ using hlim
  have hunif := hcauchy.tendstoUniformlyOn_of_tendsto hΓ
  have hΓc : ContinuousOn Γ (Icc a b) :=
    hunif.continuousOn (Frequently.of_forall fun n ↦ (hγ n).continuousOn)
  -- The velocities converge uniformly to the field along the limit.
  have hvel : TendstoUniformlyOn u (fun s ↦ w s (Γ s)) atTop (Icc a b) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ ?_
    obtain ⟨δ, hδ, hδη⟩ := Metric.uniformEquicontinuous_iff.1
      (LogLipschitzWith.uniformEquicontinuous hLL) (η / 2) (half_pos hη)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ,
      (NNReal.tendsto_coe.2 he).eventually (gt_mem_nhds (half_pos hη))] with n hn₁ hn₂ s hs
    linarith [dist_triangle (w s (Γ s)) (w s (γ n s)) (u n s), hδη _ _ (hn₁ s hs) s,
      hdef n s hs, dist_comm (u n s) (w s (γ n s))]
  -- So the integral equation passes to the limit.
  have hΓu (t : ℝ) (ht : t ∈ Icc a b) : Γ t = x + ∫ s in a..t, w s (Γ s) := by
    have hsub : uIcc a t ⊆ Icc a b := uIcc_subset_Icc (left_mem_Icc.2 hab) ht
    exact tendsto_nhds_unique ((hΓ t ht).congr fun n ↦ hγu n t ht)
      ((TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
        (.of_forall fun n ↦ (hu n).mono hsub) (hvel.mono hsub)).const_add x)
  exact ⟨Γ, by simpa using hΓu a (left_mem_Icc.2 hab),
    hprim (hw.comp_continuousOn (continuousOn_id.prodMk hΓc)) hΓu⟩

end Tonelli

variable {v : ℝ → E → E} {a b : ℝ}

omit [NormedSpace ℝ E] in
/-- A field which is continuous in time and uniformly log-Lipschitz in space on `[a, b]` agrees on
`[a, b]` with a jointly continuous field on all of `ℝ × E` with the same log-Lipschitz bound. -/
private theorem exists_continuous_logLipschitzWith_eqOn (hab : a ≤ b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLL : ∀ s ∈ Icc a b, LogLipschitzWith C (v s)) :
    ∃ w : ℝ → E → E, Continuous (uncurry w) ∧ (∀ s, LogLipschitzWith C (w s)) ∧
      EqOn w v (Icc a b) := by
  obtain ⟨clamp, hc, hmem, hfix⟩ := exists_continuous_retraction_Icc hab
  exact ⟨fun s ↦ v (clamp s), (LogLipschitzWith.continuousOn_uncurry hLL hcont).comp_continuous
    ((hc.comp continuous_fst).prodMk continuous_snd) fun p ↦ ⟨hmem p.1, mem_univ _⟩,
    fun s ↦ hLL _ (hmem s), fun s hs ↦ congrArg v (hfix hs)⟩

variable [CompleteSpace E]

/-- The existence theorem with the value prescribed at the left endpoint. -/
private theorem exists_isIntegralCurveOn_left (hab : a ≤ b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLL : ∀ s ∈ Icc a b, LogLipschitzWith C (v s))
    (x : E) : ∃ γ : ℝ → E, γ a = x ∧ IsIntegralCurveOn γ v (Icc a b) := by
  obtain ⟨w, hw, hwLL, hwv⟩ := exists_continuous_logLipschitzWith_eqOn hab hcont hLL
  obtain ⟨γ, hγa, hγ⟩ := exists_isIntegralCurveOn_of_continuous hw hwLL hab x
  exact ⟨γ, hγa, fun t ht ↦ hwv ht ▸ hγ t ht⟩

/-- The existence theorem with the value prescribed at the right endpoint, by reversing time. -/
private theorem exists_isIntegralCurveOn_right (hab : a ≤ b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLL : ∀ s ∈ Icc a b, LogLipschitzWith C (v s))
    (x : E) : ∃ γ : ℝ → E, γ b = x ∧ IsIntegralCurveOn γ v (Icc a b) := by
  have hneg {s : ℝ} (hs : s ∈ Icc (-b) (-a)) : -s ∈ Icc a b :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨γ, hγb, hγ⟩ := exists_isIntegralCurveOn_left (v := fun s y ↦ -v (-s) y)
    (neg_le_neg hab) (fun y ↦ ((hcont y).comp continuousOn_neg fun _ ↦ hneg).neg)
    (fun s hs ↦ logLipschitzWith_iff.2 fun p q hpq ↦ by
      simpa using (hLL _ (hneg hs)).dist_le hpq) x
  refine ⟨γ ∘ (· * -1), by simpa using hγb, fun t ht ↦ ?_⟩
  have hsub : Icc a b ⊆ {t | t * -1 ∈ Icc (-b) (-a)} := fun s hs ↦ by simpa [and_comm] using hs
  simpa using (hγ.comp_mul (-1)).mono hsub t ht

/-- **Existence of integral curves of a log-Lipschitz field.** On a Banach space, let `v` be
continuous in time and log-Lipschitz in space, with a uniform constant, on `[a, b]`. For every
time `c ∈ [a, b]` and every point `x` there is an integral curve on `[a, b]` with value `x` at
time `c`. It is unique by `IsIntegralCurveOn.eqOn_Icc_of_logLipschitz`. -/
theorem exists_isIntegralCurveOn_of_logLipschitzWith {c : ℝ} (hc : c ∈ Icc a b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLL : ∀ s ∈ Icc a b, LogLipschitzWith C (v s))
    (x : E) : ∃ γ : ℝ → E, γ c = x ∧ IsIntegralCurveOn γ v (Icc a b) := by
  -- Solve back to time `a`, then forward from there; by uniqueness the second curve meets `x`.
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
  obtain ⟨γ₁, hγ₁c, hγ₁⟩ := exists_isIntegralCurveOn_right hc.1 (fun y ↦ (hcont y).mono hsub)
    (fun s hs ↦ hLL s (hsub hs)) x
  obtain ⟨γ₂, hγ₂a, hγ₂⟩ := exists_isIntegralCurveOn_left (hc.1.trans hc.2) hcont hLL (γ₁ a)
  refine ⟨γ₂, ?_, hγ₂⟩
  rw [← hγ₁c]
  exact (hγ₂.mono hsub).eqOn_Icc_of_logLipschitz_of_left hγ₁
    (fun s hs hd ↦ (hLL s (hsub (Ioo_subset_Icc_self hs))).dist_le hd) hγ₂a
    (right_mem_Icc.2 hc.1)

end TauCeti
