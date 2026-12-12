/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Analysis.SpecialFunctions.Log.PosLog

/-!
# Integral curves of log-Lipschitz fields

A time-dependent field `v : ℝ → E → E` is *log-Lipschitz* with constant `C` at small scales if

`dist (v t p) (v t q) ≤ C ℓ(dist p q)` whenever `dist p q ≤ 1`, with `ℓ(r) = r (1 - log r)`.

On `[0, 1]` the modulus `ℓ` agrees with `r (1 + log⁺ r⁻¹)`. Such a field need not be Lipschitz,
so the Grönwall comparison of `TauCeti.Analysis.ODE.Gronwall.IntegralCurve` does not apply; but
`ℓ` satisfies Osgood's condition `∫₀¹ dr / ℓ(r) = ∞`
(`TauCeti.not_intervalIntegrable_mul_one_sub_log_inv`), and integral curves are still unique.
This is the regularity of the Biot–Savart velocity `K₂ ⋆ ω` of a two-dimensional incompressible
flow with vorticity `ω ∈ L¹ ∩ L∞` (Yudovich theory), which is log-Lipschitz but in general not
Lipschitz.

The results only use the modulus along the two curves being compared: the hypotheses bound
`dist (v s (γ₁ s)) (v s (γ₂ s))` by `C ℓ(dist (γ₁ s) (γ₂ s))` whenever `dist (γ₁ s) (γ₂ s) ≤ 1`.

The quantitative form is a Hölder estimate with an exponent decaying in time. If `γ₁` and `γ₂`
are integral curves on `[a, t]` with `r₀ = dist (γ₁ a) (γ₂ a)` below the threshold
`exp (1 - exp (C (t - a)))`, then

`dist (γ₁ t) (γ₂ t) ≤ exp (1 - exp (-C (t - a))) * r₀ ^ exp (-C (t - a))`

(`IsIntegralCurveOn.dist_le_exp_mul_dist_rpow`). The right side is the solution of the comparison
equation `B' = C B (1 - log B)`, `B a = r₀`. For `r₀ > 0`, with `s = exp (-C (t - a))` it equals
`exp (1 - s (1 - log r₀))`, so `1 - log B` decays like `s`; for `r₀ = 0` the solution is `B ≡ 0`.
The threshold on `r₀` is the condition that this solution stays below `1` up to time `t`, where
the modulus `ℓ` is in force. For a family of integral curves `γ_x` with `γ_x a = x`, this says
that `x ↦ γ_x t` is Hölder continuous with exponent `exp (-C (t - a))` at small scales, with
constant `exp (1 - exp (-C (t - a))) ≤ e`. Since the bound tends to `0` with `r₀`, it gives
uniqueness: two integral curves on `[a, b]` that agree at one time agree on `[a, b]`
(`IsIntegralCurveOn.eqOn_Icc_of_logLipschitz`, and its forward form
`IsIntegralCurveOn.eqOn_Icc_of_logLipschitz_of_left`). The modulus is only needed at interior
times: the comparison is started at interior times tending to the initial time.

The same estimate holds backward in time
(`IsIntegralCurveOn.dist_left_le_exp_mul_dist_rpow`). It is also stable under perturbations: for
integral curves of two different fields, whose velocities differ by at most `C ℓ(r + δ)` when the
curves are at distance `r` with `r + δ ≤ 1`, it holds for `r + δ` in place of `r`
(`IsIntegralCurveOn.dist_add_le_exp_mul_rpow`). The other estimates are derived from this one.

The same comparison gives Osgood's lemma for an integral inequality: a continuous `D ≥ 0` with
`D t ≤ ∫ s in a..t, C ℓ(D s)`, where `ℓ(r) = r (1 + log⁺ r⁻¹)` agrees with `r (1 - log r)` on
`[0, 1]`, vanishes (`TauCeti.eqOn_zero_of_le_integral_mul_one_add_posLog_inv`). It applies to
quantities that are not distances of two integral curves, such as the distance of two flows
averaged against a density. Its form for a sequence, `D (n + 1) t ≤ ∫ s in a..t, C ℓ(D n s)` with
`D n` nonincreasing in `n` and uniformly Lipschitz, gives `D n → 0` uniformly
(`TauCeti.tendstoUniformlyOn_zero_of_le_integral_mul_one_add_posLog_inv`): this is the
convergence of Picard iterations for equations with a log-Lipschitz nonlinearity.

## The argument

The comparison is a barrier argument (`image_norm_le_of_norm_deriv_right_lt_deriv_boundary`)
applied to `γ₁ - γ₂`. The boundary is `B - δ`, for the explicit solution of `B' = c B (1 - log B)`
with `c > C` and initial value `x ≥ r₀`, `x > 0`, where `r₀ = dist (γ₁ a) (γ₂ a) + δ`. The slack
`c > C` makes the barrier strict at contact points. Letting `(c, x) → (C, r₀)` along `c = C + η`,
`x = r₀ + η` gives the estimate, since the barrier is continuous in `(c, x)` in the form
`exp (1 - s) * x ^ s` with `s > 0`, including at `x = 0`. The estimate and uniqueness backward in
time follow by reversing time (`IsIntegralCurveOn.comp_mul`).

## References

* W. F. Osgood, *Beweis der Existenz einer Lösung der Differentialgleichung dy/dx = f(x, y) ohne
  Hinzunahme der Cauchy-Lipschitz'schen Bedingung*, Monatsh. Math. Phys. 9 (1898), 331–345.
* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 3, §3.1 (Osgood's lemma and flows of log-Lipschitz vector
  fields).
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8, §8.2 (particle trajectories of Yudovich solutions).
-/

public section

open Set Filter Real
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `r ∈ [0, 1]`, the Hölder bound `exp (1 - exp (-x)) * r ^ exp (-x)` of
`IsIntegralCurveOn.dist_le_exp_mul_dist_rpow`, at `x = C (t - a)`, increases with `x`. -/
theorem Real.monotone_exp_one_sub_exp_neg_mul_rpow {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    Monotone fun x : ℝ ↦ exp (1 - exp (-x)) * r ^ exp (-x) := by
  intro x y hxy
  beta_reduce
  gcongr ?_ * ?_
  · gcongr
  · exact rpow_le_rpow_of_exponent_ge' hr₀ hr₁ (exp_nonneg _) (by gcongr)

/-- For `C ≥ 0` and `r ∈ [0, 1]`, the Hölder bound
`exp (1 - exp (-C (t - a))) * r ^ exp (-C (t - a))` of
`IsIntegralCurveOn.dist_le_exp_mul_dist_rpow` increases with the time `t`. -/
theorem Real.monotone_exp_one_sub_exp_neg_mul_sub_mul_rpow {C r : ℝ} (hC : 0 ≤ C) (a : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    Monotone fun t : ℝ ↦ exp (1 - exp (-(C * (t - a)))) * r ^ exp (-(C * (t - a))) :=
  fun _ _ hst ↦ monotone_exp_one_sub_exp_neg_mul_rpow hr₀ hr₁ (by gcongr)

/-- For `C ≥ 0`, the threshold `exp (1 - exp (C (t - a)))` of
`IsIntegralCurveOn.dist_le_exp_mul_dist_rpow` decreases with the time `t`. -/
theorem Real.antitone_exp_one_sub_exp_mul_sub {C : ℝ} (hC : 0 ≤ C) (a : ℝ) :
    Antitone fun t : ℝ ↦ exp (1 - exp (C * (t - a))) :=
  fun _ _ hst ↦ by beta_reduce; gcongr

/-- **Barrier step.** For `c > C`, `c ≥ 0` and `x > 0` with `dist (γ₁ a) (γ₂ a) + δ ≤ x`, the
distance of the two curves, increased by `δ`, stays below the solution `exp (1 - s) * x ^ s`,
`s = exp (-c (t - a))`, of `B' = c B (1 - log B)`, as long as that solution stays below `1`. -/
private theorem dist_add_le_exp_one_sub_mul_rpow_of_lt
    {γ₁ γ₂ : ℝ → E} {v w : ℝ → E → E} {a b C c x δ : ℝ}
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a b)) (h₂ : IsIntegralCurveOn γ₂ w (Icc a b))
    (hv : ∀ s ∈ Ico a b, dist (γ₁ s) (γ₂ s) + δ ≤ 1 → dist (v s (γ₁ s)) (w s (γ₂ s)) ≤
      C * ((dist (γ₁ s) (γ₂ s) + δ) * (1 - log (dist (γ₁ s) (γ₂ s) + δ))))
    (hCc : C < c) (hc : 0 ≤ c) (hx₀ : 0 < x) (h₀ : dist (γ₁ a) (γ₂ a) + δ ≤ x)
    (hb : exp (1 - exp (-(c * (b - a)))) * x ^ exp (-(c * (b - a))) ≤ 1) {t : ℝ}
    (ht : t ∈ Icc a b) :
    dist (γ₁ t) (γ₂ t) + δ ≤ exp (1 - exp (-(c * (t - a)))) * x ^ exp (-(c * (t - a))) := by
  rw [rpow_def_of_pos hx₀, ← exp_add] at hb ⊢
  set B : ℝ → ℝ := fun t ↦ exp (1 - exp (-(c * (t - a))) + log x * exp (-(c * (t - a))))
  -- The barrier at time `b` is at most `1`, which forces `log x < 1`.
  have hL : 0 < 1 - log x := by
    have hb' := exp_le_one_iff.1 hb
    exact pos_of_mul_pos_right (a := exp (-(c * (b - a)))) (by linarith) (exp_pos _).le
  have hB' (t : ℝ) : HasDerivAt B (B t * (c * exp (-(c * (t - a))) * (1 - log x))) t := by
    have h0 : HasDerivAt (fun t ↦ -(c * (t - a))) (-c) t := by
      simpa only [mul_one, neg_mul] using ((hasDerivAt_id' t).sub_const a).const_mul (-c)
    convert ((h0.exp.const_sub 1).add (h0.exp.const_mul (log x))).exp using 1
    simp only [B, Pi.add_apply]
    ring
  -- The barrier increases in time, so it stays below `1` on `[a, b]`.
  have hB1 (t : ℝ) (ht : t ∈ Icc a b) : B t ≤ 1 := by
    refine le_trans (exp_le_exp.2 ?_) hb
    have : c * (t - a) ≤ c * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hc
    have : exp (-(c * (b - a))) * (1 - log x) ≤ exp (-(c * (t - a))) * (1 - log x) := by gcongr
    linarith
  have hBa : B a = x := by simp [B, exp_log hx₀]
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun t ↦ γ₁ t - γ₂ t)
    (f' := fun t ↦ v t (γ₁ t) - w t (γ₂ t)) (B := fun t ↦ B t - δ)
    (h₁.continuousOn.sub h₂.continuousOn)
    (fun t ht ↦ ((h₁ t (Ico_subset_Icc_self ht)).sub
      (h₂ t (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by rw [hBa, ← dist_eq_norm]; linarith) (fun t ↦ (hB' t).sub_const δ) (fun t ht heq ↦ ?_) ht
  · rw [dist_eq_norm]
    exact le_sub_iff_add_le.1 key
  -- At a contact point `dist (γ₁ t) (γ₂ t) + δ = B t ≤ 1`, the modulus gives a velocity below
  -- `B' t`.
  have hd : dist (γ₁ t) (γ₂ t) + δ = B t := by rw [dist_eq_norm, heq, sub_add_cancel]
  have hlogB : log (B t) = 1 - exp (-(c * (t - a))) + log x * exp (-(c * (t - a))) := log_exp _
  have hpos : 0 < B t * (exp (-(c * (t - a))) * (1 - log x)) := by positivity
  rw [← dist_eq_norm]
  calc dist (v t (γ₁ t)) (w t (γ₂ t))
      ≤ C * ((dist (γ₁ t) (γ₂ t) + δ) * (1 - log (dist (γ₁ t) (γ₂ t) + δ))) :=
        hv t ht (hd ▸ hB1 t (Ico_subset_Icc_self ht))
    _ = C * (B t * (exp (-(c * (t - a))) * (1 - log x))) := by rw [hd, hlogB]; ring
    _ < c * (B t * (exp (-(c * (t - a))) * (1 - log x))) := mul_lt_mul_of_pos_right hCc hpos
    _ = B t * (c * exp (-(c * (t - a))) * (1 - log x)) := by ring

/-- The estimate of `IsIntegralCurveOn.dist_add_le_exp_mul_rpow`, with the modulus required on
`[a, t)`: the limit of the barrier step as `(c, x) → (C, r₀)`, where
`r₀ = dist (γ₁ a) (γ₂ a) + δ`. -/
private theorem IsIntegralCurveOn.dist_add_le_exp_mul_rpow_of_Ico {γ₁ γ₂ : ℝ → E}
    {v w : ℝ → E → E} {a t : ℝ} {C δ : ℝ≥0} (hat : a ≤ t)
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a t)) (h₂ : IsIntegralCurveOn γ₂ w (Icc a t))
    (hv : ∀ s ∈ Ico a t, dist (γ₁ s) (γ₂ s) + δ ≤ 1 → dist (v s (γ₁ s)) (w s (γ₂ s)) ≤
      C * ((dist (γ₁ s) (γ₂ s) + δ) * (1 - log (dist (γ₁ s) (γ₂ s) + δ))))
    (h₀ : dist (γ₁ a) (γ₂ a) + δ < exp (1 - exp (C * (t - a)))) :
    dist (γ₁ t) (γ₂ t) + δ ≤
      exp (1 - exp (-(C * (t - a)))) * (dist (γ₁ a) (γ₂ a) + δ) ^ exp (-(C * (t - a))) := by
  set r₀ := dist (γ₁ a) (γ₂ a) + δ
  -- The barrier with rate `C + η` and initial value `r₀ + η`, at time `t`.
  set Φ : ℝ → ℝ := fun η ↦
    exp (1 - exp (-((C + η) * (t - a)))) * (r₀ + η) ^ exp (-((C + η) * (t - a))) with hΦ
  have hcont : ContinuousAt Φ 0 := by
    have hs : Continuous fun η : ℝ ↦ exp (-((C + η) * (t - a))) := by fun_prop
    exact ((continuous_const.sub hs).rexp.continuousAt).mul
      ((continuous_const.add continuous_id).continuousAt.rpow hs.continuousAt
        (.inr (exp_pos _)))
  have hΦ0 : Φ 0 = exp (1 - exp (-(C * (t - a)))) * r₀ ^ exp (-(C * (t - a))) := by
    simp only [hΦ, add_zero]
  -- The limiting barrier stays below `1` up to time `t`.
  have hlt : Φ 0 < 1 := by
    rw [hΦ0]
    have hr₀_nonneg : 0 ≤ r₀ := by positivity
    rcases hr₀_nonneg.eq_or_lt with h | h
    · rw [← h, zero_rpow (exp_pos _).ne', mul_zero]
      exact one_pos
    rw [rpow_def_of_pos h, ← exp_add, Real.exp_lt_one_iff, exp_neg]
    have hlog : log r₀ < 1 - exp (C * (t - a)) := (log_lt_iff_lt_exp h).2 h₀
    have : 1 < (exp (C * (t - a)))⁻¹ * (1 - log r₀) :=
      (lt_inv_mul_iff₀ (exp_pos _)).2 (by rw [mul_one]; linarith)
    linarith
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), dist (γ₁ t) (γ₂ t) + δ ≤ Φ η := by
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds hlt)), self_mem_nhdsWithin]
      with η hη1 (hη : 0 < η)
    exact dist_add_le_exp_one_sub_mul_rpow_of_lt h₁ h₂ hv (lt_add_of_pos_right _ hη)
      (by positivity) (by positivity) (le_add_of_nonneg_right hη.le) hη1.le (right_mem_Icc.2 hat)
  have hlim := (hcont.continuousWithinAt (s := Ioi 0)).tendsto
  rw [hΦ0] at hlim
  exact ge_of_tendsto hlim hev

/-- **Perturbed Hölder stability.** Let `γ₁` and `γ₂` be integral curves on `[a, t]` of two fields
`v` and `w`. For `δ ≥ 0`, put `r = dist (γ₁ s) (γ₂ s) + δ` and suppose that
`dist (v s (γ₁ s)) (w s (γ₂ s)) ≤ C ℓ(r)`, with `ℓ(r) = r (1 - log r)`, whenever `r ≤ 1` and
`s ∈ (a, t)`. If `r < exp (1 - exp (C (t - a)))` at time `a`, then at time `t` it is at most
`exp (1 - exp (-C (t - a))) * r₀ ^ exp (-C (t - a))`, where `r₀` is its value at time `a`.

For `δ = 0` and `v = w` this is `IsIntegralCurveOn.dist_le_exp_mul_dist_rpow`. If `1 ≤ C`, a
positive `δ` absorbs a defect `ε ≤ δ`: since `ℓ` increases on `[0, 1]` and `ε ≤ ℓ(r)` for
`r ∈ [δ, 1]`, the hypothesis holds when the velocities differ by at most
`(C - 1) ℓ(dist (γ₁ s) (γ₂ s)) + ε`. -/
theorem IsIntegralCurveOn.dist_add_le_exp_mul_rpow {γ₁ γ₂ : ℝ → E} {v w : ℝ → E → E}
    {a t : ℝ} {C δ : ℝ≥0} (hat : a ≤ t)
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a t)) (h₂ : IsIntegralCurveOn γ₂ w (Icc a t))
    (hv : ∀ s ∈ Ioo a t, dist (γ₁ s) (γ₂ s) + δ ≤ 1 → dist (v s (γ₁ s)) (w s (γ₂ s)) ≤
      C * ((dist (γ₁ s) (γ₂ s) + δ) * (1 - log (dist (γ₁ s) (γ₂ s) + δ))))
    (h₀ : dist (γ₁ a) (γ₂ a) + δ < exp (1 - exp (C * (t - a)))) :
    dist (γ₁ t) (γ₂ t) + δ ≤
      exp (1 - exp (-(C * (t - a)))) * (dist (γ₁ a) (γ₂ a) + δ) ^ exp (-(C * (t - a))) := by
  rcases hat.eq_or_lt with rfl | hat
  · simp
  -- Start the comparison at times `a' ∈ (a, t)` and let `a' → a`.
  have hcw {u : ℝ → E → E} {γ : ℝ → E} (h : IsIntegralCurveOn γ u (Icc a t)) :
      ContinuousWithinAt γ (Ioi a) a :=
    (h.continuousOn a (left_mem_Icc.2 hat.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hat)
  have hd : Tendsto (fun s ↦ dist (γ₁ s) (γ₂ s) + (δ : ℝ)) (𝓝[>] a)
      (𝓝 (dist (γ₁ a) (γ₂ a) + δ)) :=
    Tendsto.add_const _ ((hcw h₁).dist (hcw h₂))
  have he : Tendsto (fun s ↦ exp (-(C * (t - s)))) (𝓝[>] a) (𝓝 (exp (-(C * (t - a))))) :=
    ((by fun_prop : Continuous fun s ↦ exp (-(C * (t - s)))).continuousWithinAt).tendsto
  -- The Hölder bound from time `s` tends to the Hölder bound from time `a` as `s → a`.
  have hg := (tendsto_const_nhds (x := (1 : ℝ)).sub he).rexp.mul (hd.rpow he (.inr (exp_pos _)))
  -- Eventually the distance at time `s` is below the threshold of the estimate on `[s, t]`.
  have hthr := hd.eventually_lt
    ((by fun_prop : Continuous fun s ↦ exp (1 - exp (C * (t - s)))).continuousWithinAt.tendsto) h₀
  refine ge_of_tendsto hg ?_
  filter_upwards [hthr, Ioo_mem_nhdsGT hat] with s hs hs'
  have hsub : Icc s t ⊆ Icc a t := Icc_subset_Icc_left hs'.1.le
  exact dist_add_le_exp_mul_rpow_of_Ico hs'.2.le (h₁.mono hsub) (h₂.mono hsub)
    (fun r hr ↦ hv r ⟨hs'.1.trans_le hr.1, hr.2⟩) hs

/-- **Hölder stability of integral curves of a log-Lipschitz field.** Let `γ₁` and `γ₂` be
integral curves of `v` on `[a, t]` such that `dist (v s (γ₁ s)) (v s (γ₂ s)) ≤ C ℓ(r)` with
`r = dist (γ₁ s) (γ₂ s)` and `ℓ(r) = r (1 - log r)` whenever `r ≤ 1` and `s ∈ (a, t)`. If the
curves start at distance `r₀ < exp (1 - exp (C (t - a)))`, then at time `t` their distance is at
most `exp (1 - exp (-C (t - a))) * r₀ ^ exp (-C (t - a))`.

This is the explicit solution of `B' = C B (1 - log B)` with `B a = r₀`, and the threshold on `r₀`
says that this solution stays below `1` on `[a, t]`. -/
theorem IsIntegralCurveOn.dist_le_exp_mul_dist_rpow {γ₁ γ₂ : ℝ → E} {v : ℝ → E → E}
    {a t : ℝ} {C : ℝ≥0} (hat : a ≤ t)
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a t)) (h₂ : IsIntegralCurveOn γ₂ v (Icc a t))
    (hv : ∀ s ∈ Ioo a t, dist (γ₁ s) (γ₂ s) ≤ 1 →
      dist (v s (γ₁ s)) (v s (γ₂ s)) ≤ C * (dist (γ₁ s) (γ₂ s) * (1 - log (dist (γ₁ s) (γ₂ s)))))
    (h₀ : dist (γ₁ a) (γ₂ a) < exp (1 - exp (C * (t - a)))) :
    dist (γ₁ t) (γ₂ t) ≤
      exp (1 - exp (-(C * (t - a)))) * dist (γ₁ a) (γ₂ a) ^ exp (-(C * (t - a))) := by
  simpa using h₁.dist_add_le_exp_mul_rpow (δ := 0) hat h₂ (by simpa using hv) (by simpa using h₀)

/-- **Hölder stability backward in time.** Let `γ₁` and `γ₂` be integral curves of `v` on `[a, b]`
such that `dist (v s (γ₁ s)) (v s (γ₂ s)) ≤ C ℓ(r)` with `r = dist (γ₁ s) (γ₂ s)` and
`ℓ(r) = r (1 - log r)` whenever `r ≤ 1` and `s ∈ (a, b)`. If the curves are at distance
`r₁ < exp (1 - exp (C (b - a)))` at time `b`, then at time `a` their distance is at most
`exp (1 - exp (-C (b - a))) * r₁ ^ exp (-C (b - a))`. -/
theorem IsIntegralCurveOn.dist_left_le_exp_mul_dist_rpow {γ₁ γ₂ : ℝ → E} {v : ℝ → E → E}
    {a b : ℝ} {C : ℝ≥0} (hab : a ≤ b)
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a b)) (h₂ : IsIntegralCurveOn γ₂ v (Icc a b))
    (hv : ∀ s ∈ Ioo a b, dist (γ₁ s) (γ₂ s) ≤ 1 →
      dist (v s (γ₁ s)) (v s (γ₂ s)) ≤ C * (dist (γ₁ s) (γ₂ s) * (1 - log (dist (γ₁ s) (γ₂ s)))))
    (hb : dist (γ₁ b) (γ₂ b) < exp (1 - exp (C * (b - a)))) :
    dist (γ₁ a) (γ₂ a) ≤
      exp (1 - exp (-(C * (b - a)))) * dist (γ₁ b) (γ₂ b) ^ exp (-(C * (b - a))) := by
  -- Reverse time and apply the forward estimate on `[-b, -a]`.
  have hsub : Icc (-b) (-a) ⊆ (· * -1) ⁻¹' Icc a b := by
    simp
  have h := IsIntegralCurveOn.dist_le_exp_mul_dist_rpow (neg_le_neg hab)
    ((h₁.comp_mul (-1)).mono hsub) ((h₂.comp_mul (-1)).mono hsub) (C := C) (fun s hs hd ↦ by
      simpa only [Function.comp_apply, Pi.smul_apply, neg_one_smul, dist_neg_neg] using
        hv (s * -1) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hd)
  simp only [Function.comp_apply, neg_mul_neg, mul_one, neg_sub_neg] at h
  exact h hb

/-- **Forward uniqueness of integral curves of a log-Lipschitz field.** Let `γ₁` and `γ₂` be
integral curves of `v` on `[a, b]` such that `dist (v s (γ₁ s)) (v s (γ₂ s)) ≤ C ℓ(r)` with
`r = dist (γ₁ s) (γ₂ s)` and `ℓ(r) = r (1 - log r)` whenever `r ≤ 1` and `s ∈ (a, b)`. If the
curves agree at `a`, they agree on `[a, b]`. -/
theorem IsIntegralCurveOn.eqOn_Icc_of_logLipschitz_of_left {γ₁ γ₂ : ℝ → E}
    {v : ℝ → E → E} {a b : ℝ} {C : ℝ≥0}
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a b)) (h₂ : IsIntegralCurveOn γ₂ v (Icc a b))
    (hv : ∀ s ∈ Ioo a b, dist (γ₁ s) (γ₂ s) ≤ 1 →
      dist (v s (γ₁ s)) (v s (γ₂ s)) ≤ C * (dist (γ₁ s) (γ₂ s) * (1 - log (dist (γ₁ s) (γ₂ s)))))
    (hγ : γ₁ a = γ₂ a) : EqOn γ₁ γ₂ (Icc a b) := fun t ht ↦ by
  -- The Hölder estimate on `[a, t]` with initial distance `0`.
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := dist_le_exp_mul_dist_rpow ht.1 (h₁.mono hsub) (h₂.mono hsub)
    (fun s hs ↦ hv s ⟨hs.1, hs.2.trans_le ht.2⟩) (by rw [hγ, dist_self]; exact exp_pos _)
  rw [hγ, dist_self, zero_rpow (exp_pos _).ne', mul_zero] at h
  exact dist_le_zero.1 h

/-- **Uniqueness of integral curves of a log-Lipschitz field** (Osgood). Let `γ₁` and `γ₂` be
integral curves of `v` on `[a, b]` such that `dist (v s (γ₁ s)) (v s (γ₂ s)) ≤ C ℓ(r)` with
`r = dist (γ₁ s) (γ₂ s)` and `ℓ(r) = r (1 - log r)` whenever `r ≤ 1` and `s ∈ (a, b)`. If the
curves agree at one time `c ∈ [a, b]`, they agree on all of `[a, b]`. -/
theorem IsIntegralCurveOn.eqOn_Icc_of_logLipschitz {γ₁ γ₂ : ℝ → E} {v : ℝ → E → E}
    {a b c : ℝ} {C : ℝ≥0}
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a b)) (h₂ : IsIntegralCurveOn γ₂ v (Icc a b))
    (hv : ∀ s ∈ Ioo a b, dist (γ₁ s) (γ₂ s) ≤ 1 →
      dist (v s (γ₁ s)) (v s (γ₂ s)) ≤ C * (dist (γ₁ s) (γ₂ s) * (1 - log (dist (γ₁ s) (γ₂ s)))))
    (hc : c ∈ Icc a b) (hγ : γ₁ c = γ₂ c) : EqOn γ₁ γ₂ (Icc a b) := by
  intro t ht
  rcases le_total c t with hct | htc
  · -- Forward in time, on `[c, b]`.
    have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
    exact IsIntegralCurveOn.eqOn_Icc_of_logLipschitz_of_left (h₁.mono hsub) (h₂.mono hsub)
      (fun s hs ↦ hv s ⟨hc.1.trans_lt hs.1, hs.2⟩) hγ ⟨hct, ht.2⟩
  · -- Backward in time: reverse time and apply the forward statement on `[-c, -a]`.
    have hsub : Icc (-c) (-a) ⊆ (· * -1) ⁻¹' Icc a b := by
      rw [preimage_mul_const_Icc_of_neg a b neg_one_lt_zero]
      simp only [div_neg, div_one]
      exact Icc_subset_Icc_left (neg_le_neg hc.2)
    have ht' : -t ∈ Icc (-c) (-a) := ⟨neg_le_neg htc, neg_le_neg ht.1⟩
    have h := IsIntegralCurveOn.eqOn_Icc_of_logLipschitz_of_left ((h₁.comp_mul (-1)).mono hsub)
      ((h₂.comp_mul (-1)).mono hsub) (fun s hs hd ↦ by
        simpa only [Function.comp_apply, Pi.smul_apply, neg_one_smul, dist_neg_neg] using
          hv (s * -1) ⟨by linarith [hs.2], by linarith [hs.1, hc.2]⟩ hd)
      (by simpa using hγ) ht'
    simpa using h

namespace TauCeti

/-- **Osgood's lemma in integral form.** Let `D` be continuous and nonnegative on `[a, b]`, and
let `D t ≤ ∫ s in a..t, C ℓ(D s)` for every `t ∈ [a, b]`, with `ℓ(r) = r (1 + log⁺ r⁻¹)`, which
is `r (1 - log r)` for `r ≤ 1` and `r` for `r ≥ 1`. Then `D` vanishes on `[a, b]`.

This is the scalar form of the uniqueness of integral curves of a log-Lipschitz field. It applies
to averaged distances, such as the mean distance of two flows with respect to a density. -/
theorem eqOn_zero_of_le_integral_mul_one_add_posLog_inv {D : ℝ → ℝ} {a b : ℝ} {C : ℝ≥0}
    (hD : ContinuousOn D (Icc a b)) (hD₀ : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hle : ∀ t ∈ Icc a b, D t ≤ ∫ s in a..t, C * (D s * (1 + log⁺ (D s)⁻¹))) :
    EqOn D 0 (Icc a b) := by
  intro t ht
  set g : ℝ → ℝ := fun s ↦ C * (D s * (1 + log⁺ (D s)⁻¹))
  have hg : ContinuousOn g (Icc a b) :=
    continuousOn_const.mul (continuousOn_mul_one_add_posLog_inv.comp hD fun s hs ↦ hD₀ s hs)
  have hg₀ (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ g s :=
    mul_nonneg C.coe_nonneg (mul_one_add_posLog_inv_nonneg (hD₀ s hs))
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  set F : ℝ → ℝ := fun s ↦ ∫ r in a..s, g r
  have hF₀ (s : ℝ) (hs : s ∈ Icc a t) : 0 ≤ F s :=
    intervalIntegral.integral_nonneg hs.1 fun r hr ↦ hg₀ r ⟨hr.1, hr.2.trans (hsub hs).2⟩
  -- `F` is an integral curve of the field `g`, which does not depend on the position.
  have hFc : IsIntegralCurveOn F (fun s _ ↦ g s) (Icc a t) := fun s hs ↦ by
    have := Fact.mk hs
    have hgt := hg.mono hsub
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (Icc_subset_Icc_right (hsub hs).2)).intervalIntegrable_of_Icc hs.1)
      (hgt.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hgt s hs)
  have h0 : IsIntegralCurveOn (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) (Icc a t) := fun s _ ↦
    hasDerivWithinAt_const _ _ _
  -- Compare `F` with the zero curve: their distance is `F`, and `D ≤ F`.
  have h := hFc.dist_add_le_exp_mul_rpow (δ := 0) (C := C) ht.1 h0 (fun s hs hs1 ↦ by
      have hs' : s ∈ Icc a t := Ioo_subset_Icc_self hs
      simp only [NNReal.coe_zero, add_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (hF₀ s hs'), abs_of_nonneg (hg₀ s (hsub hs'))] at hs1 ⊢
      have hDs : D s ≤ F s := hle s (hsub hs')
      have hD1 : D s ≤ 1 := hDs.trans hs1
      have hlog := mul_one_add_posLog_inv_of_le_one (hD₀ s (hsub hs')) hD1
      simp only [g, hlog]
      exact mul_le_mul_of_nonneg_left
        (monotoneOn_mul_one_sub_log ⟨hD₀ s (hsub hs'), hD1⟩ ⟨hF₀ s hs', hs1⟩ hDs) C.coe_nonneg)
    (by simpa [F] using exp_pos _)
  simp only [NNReal.coe_zero, add_zero, dist_self, F, intervalIntegral.integral_same, Real.dist_eq,
    sub_zero, zero_rpow (exp_pos _).ne', mul_zero] at h
  exact le_antisymm ((hle t ht).trans ((le_abs_self _).trans h)) (hD₀ t ht)

/-- **Osgood's lemma for a decreasing sequence.** Let `D n` be nonnegative on `[a, b]`, Lipschitz
there with a common constant, and nonincreasing in `n`, and let each term be controlled by the
previous one: `D (n + 1) t ≤ ∫ s in a..t, C ℓ(D n s)` for every `t ∈ [a, b]`, with
`ℓ(r) = r (1 + log⁺ r⁻¹)`. Then `D n → 0` uniformly on `[a, b]`.

The limit `L = ⨅ n, D n` is Lipschitz and satisfies `L t ≤ ∫ s in a..t, C ℓ(L s)` by dominated
convergence, so it vanishes by `TauCeti.eqOn_zero_of_le_integral_mul_one_add_posLog_inv`, and the
convergence is uniform by Dini's theorem. This is the convergence argument for Picard iterations
of an equation with a log-Lipschitz nonlinearity, where `D n t` is the supremum over `m, m' ≥ n`
of the distance between the `m`-th and `m'`-th iterates at time `t`. -/
theorem tendstoUniformlyOn_zero_of_le_integral_mul_one_add_posLog_inv {D : ℕ → ℝ → ℝ}
    {a b : ℝ} {C K : ℝ≥0} (hD : ∀ n, LipschitzOnWith K (D n) (Icc a b))
    (hD₀ : ∀ n, ∀ t ∈ Icc a b, 0 ≤ D n t) (hanti : ∀ t ∈ Icc a b, Antitone (D · t))
    (hle : ∀ n, ∀ t ∈ Icc a b,
      D (n + 1) t ≤ ∫ s in a..t, C * (D n s * (1 + log⁺ (D n s)⁻¹))) :
    TendstoUniformlyOn D 0 atTop (Icc a b) := by
  set ℓ : ℝ → ℝ := fun r ↦ r * (1 + log⁺ r⁻¹)
  -- The pointwise limit `L` of the decreasing sequence.
  set L : ℝ → ℝ := fun t ↦ ⨅ n, D n t
  have hL (t : ℝ) (ht : t ∈ Icc a b) : Tendsto (D · t) atTop (𝓝 (L t)) :=
    tendsto_atTop_ciInf (hanti t ht) ⟨0, forall_mem_range.2 fun n ↦ hD₀ n t ht⟩
  have hL₀ (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ L t :=
    ge_of_tendsto' (hL t ht) fun n ↦ hD₀ n t ht
  -- `L` is Lipschitz as a limit of uniformly Lipschitz functions.
  have hLc : ContinuousOn L (Icc a b) := by
    refine (LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_ : LipschitzOnWith K L _).continuousOn
    exact le_of_tendsto' ((hL t ht).dist (hL s hs)) fun n ↦ (hD n).dist_le_mul t ht s hs
  -- `L` satisfies the integral inequality, by dominated convergence.
  have hLle (t : ℝ) (ht : t ∈ Icc a b) : L t ≤ ∫ s in a..t, C * ℓ (L s) := by
    have hsub : uIoc a t ⊆ Icc a b := by
      rw [uIoc_of_le ht.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hℓc (n : ℕ) : ContinuousOn (fun s ↦ C * ℓ (D n s)) (Icc a b) :=
      continuousOn_const.mul (continuousOn_mul_one_add_posLog_inv.comp (hD n).continuousOn
        fun s hs ↦ hD₀ n s hs)
    have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := a) (b := t) (f := fun s ↦ C * ℓ (L s))
      (F := fun n s ↦ C * ℓ (D n s)) (fun s ↦ C * ℓ (D 0 s))
      (.of_forall fun n ↦ ((hℓc n).mono hsub).aestronglyMeasurable measurableSet_uIoc)
      (.of_forall fun n ↦ .of_forall fun s hs ↦ by
        have hs' := hsub hs
        rw [Real.norm_of_nonneg (mul_nonneg C.coe_nonneg
          (mul_one_add_posLog_inv_nonneg (hD₀ n s hs')))]
        exact mul_le_mul_of_nonneg_left (monotoneOn_mul_one_add_posLog_inv (hD₀ n s hs')
          (hD₀ 0 s hs') (hanti s hs' (Nat.zero_le n))) C.coe_nonneg)
      (((hℓc 0).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (.of_forall fun s hs ↦ by
        have hs' := hsub hs
        exact ((continuousOn_mul_one_add_posLog_inv.continuousWithinAt (hL₀ s hs')).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hL s hs', .of_forall fun n ↦ hD₀ n s hs'⟩)).const_mul _)
    refine ge_of_tendsto hlim (.of_forall fun n ↦ ?_)
    exact (ciInf_le ⟨0, forall_mem_range.2 fun m ↦ hD₀ m t ht⟩ (n + 1)).trans (hle n t ht)
  -- Osgood's lemma gives `L = 0`, and Dini's theorem makes the convergence uniform.
  have hL0 := eqOn_zero_of_le_integral_mul_one_add_posLog_inv hLc hL₀ hLle
  refine Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
    (fun n ↦ (hD n).continuousOn) hanti continuousOn_const fun t ht ↦ ?_
  simpa [hL0 ht] using hL t ht

end TauCeti
