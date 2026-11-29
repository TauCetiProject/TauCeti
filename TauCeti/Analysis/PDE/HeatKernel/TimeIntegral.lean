/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Time integrals of the heat kernel

On a finite-dimensional real inner product space `E` of dimension `d`, this file studies the
time integrals `∫_t^∞ K_s(x)/s^n ds` of the heat kernel `K_s` for `n ≥ 2`. They appear when a
kernel built from the heat kernel is integrated in time, for instance the matrix kernel
`K_t 1 + ∫_t^∞ ∇²K_s ds` of `e^{tΔ}` composed with the Leray projection, whose derivative is the
Oseen kernel.

## Main declarations

* `TauCeti.integrableOn_heatKernel_div_pow`, `TauCeti.continuous_integral_heatKernel_div_pow`,
  `TauCeti.integral_heatKernel_div_pow_nonneg`: the time integrals exist, are continuous in `x`
  and are nonnegative.
* `TauCeti.integral_heatKernel_div_pow_eq_mul_integral_Ioi_one`: parabolic scaling,
  `∫_t^∞ K_s(x)/s^n ds = t^(1 - n) (√t)^(-d) ∫_1^∞ K_s(x/√t)/s^n ds`.
* `TauCeti.integral_heatKernel_div_sq_sub`: the heat equation relates the integrals for `n = 2`
  and `n = 3`, `(d + 2)/4 ∫_t^∞ K_s(x)/s² ds - ‖x‖²/8 ∫_t^∞ K_s(x)/s³ ds = K_t(x)/(2t)`.
* `TauCeti.exists_norm_pow_mul_integral_heatKernel_div_pow_le`: the decay
  `‖x‖^(2n - 3) ∫_1^∞ K_s(x)/s^n ds ≤ C (1 + ‖x‖)^(-(d + 1))`.

## Implementation notes

Writing `K_s(x)/s^n = (4π)^(-d/2) s^(-α-1) exp(-‖x‖²/(4s))` with `α = n + d/2 - 1`, the time
integrals are bounded both by `∫_t^∞ s^(-n) ds` and, after the substitution `s = 1/σ`, by
`Γ(α) (‖x‖²/4)^(-α)`; together these give the decay.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gaussian domination of the integrand: for `0 < t ≤ s`,
`|K_s(x) / s ^ n| ≤ (4πt)^(-d/2) s^(-n)`. -/
private theorem norm_heatKernel_div_pow_le {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (n : ℕ)
    (x : E) :
    ‖heatKernel s x / s ^ n‖ ≤ (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * s ^ (-(n : ℝ)) := by
  have hs : 0 < s := ht.trans_le hts
  rw [Real.norm_of_nonneg (div_nonneg (heatKernel_pos hs x).le (pow_nonneg hs.le _)),
    rpow_neg hs.le, rpow_natCast, ← div_eq_mul_inv]
  gcongr
  refine (heatKernel_le hs x).trans ?_
  exact rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) zero_le_two)

/-- The time integrals `∫_t^∞ K_s(x)/s^n ds` are nonnegative. -/
theorem integral_heatKernel_div_pow_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : E) :
    0 ≤ ∫ s in Ioi t, heatKernel s x / s ^ n :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs =>
    div_nonneg (heatKernel_pos (ht.trans_lt hs) x).le (pow_nonneg (ht.trans_lt hs).le _)

/-- The dominating function `(4πt)^(-d/2) s^(-n)` is integrable on `(t, ∞)` for `n ≥ 2`. -/
private theorem integrableOn_heatKernel_bound {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun s : ℝ =>
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * s ^ (-(n : ℝ))) (Ioi t) :=
  (integrableOn_Ioi_rpow_of_lt (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith) ht).const_mul _

private theorem ae_norm_heatKernel_div_pow_le {t : ℝ} (ht : 0 < t) (n : ℕ) (x : E) :
    ∀ᵐ s ∂volume.restrict (Ioi t),
      ‖heatKernel s x / s ^ n‖ ≤ (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * s ^ (-(n : ℝ)) :=
  (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ hs =>
    norm_heatKernel_div_pow_le ht (le_of_lt hs) n x)

variable [FiniteDimensional ℝ E]

/-- For `t > 0` and `n ≥ 2`, `s ↦ K_s(x)/s^n` is integrable on `(t, ∞)`. -/
theorem integrableOn_heatKernel_div_pow {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 2 ≤ n)
    (x : E) : IntegrableOn (fun s : ℝ => heatKernel s x / s ^ n) (Ioi t) := by
  refine (integrableOn_heatKernel_bound (E := E) ht hn).mono' ?_
    (ae_norm_heatKernel_div_pow_le ht n x)
  refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
  have hs : 0 < s := ht.trans hs
  exact ((hasDerivAt_heatKernel hs x).continuousAt.div (continuousAt_id.pow n)
    (pow_ne_zero _ hs.ne')).continuousWithinAt

/-- For `t > 0` and `n ≥ 2`, the time integral `∫_t^∞ K_s(x)/s^n ds` is continuous in `x`. -/
theorem continuous_integral_heatKernel_div_pow {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : 2 ≤ n) : Continuous fun x : E => ∫ s in Ioi t, heatKernel s x / s ^ n :=
  continuous_of_dominated (fun x => (integrableOn_heatKernel_div_pow ht hn x).aestronglyMeasurable)
    (ae_norm_heatKernel_div_pow_le ht n) (integrableOn_heatKernel_bound ht hn)
    (Eventually.of_forall fun s => (contDiff_heatKernel (k := 0) s).continuous.div_const _)

omit [FiniteDimensional ℝ E] in
/-- **Parabolic scaling of the time integrals.** For `t > 0`, substituting `s = tσ` gives
`∫_t^∞ K_s(x)/s^n ds = t^(1 - n) (√t)^(-d) ∫_1^∞ K_s(x/√t)/s^n ds`. -/
theorem integral_heatKernel_div_pow_eq_mul_integral_Ioi_one {t : ℝ} (ht : 0 < t) (n : ℕ) (x : E) :
    ∫ s in Ioi t, heatKernel s x / s ^ n =
      t / t ^ n * (√t)⁻¹ ^ Module.finrank ℝ E *
        ∫ s in Ioi 1, heatKernel s ((√t)⁻¹ • x) / s ^ n := by
  have h := integral_comp_mul_left_Ioi (fun s => heatKernel s x / s ^ n) 1 ht
  rw [mul_one, smul_eq_mul] at h
  have h2 : ∫ σ in Ioi (1 : ℝ), heatKernel (t * σ) x / (t * σ) ^ n =
      (√t)⁻¹ ^ Module.finrank ℝ E / t ^ n *
        ∫ σ in Ioi (1 : ℝ), heatKernel σ ((√t)⁻¹ • x) / σ ^ n := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [heatKernel_mul_eq_mul_heatKernel_smul ht.le, mul_pow]
    ring
  rw [h2] at h
  have ht' : t ≠ 0 := ht.ne'
  field_simp at h ⊢
  linarith

omit [FiniteDimensional ℝ E] in
/-- The Gamma-function bound on the time integrals: for `x ≠ 0`, extending the integral to
`(0, ∞)` and substituting `s = 1/σ` gives `Γ(α) (‖x‖²/4)^(-α)` with `α = n + d/2 - 1`. -/
private theorem integral_heatKernel_div_pow_le_of_ne_zero {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : 2 ≤ n) {x : E} (hx : x ≠ 0) :
    ∫ s in Ioi t, heatKernel s x / s ^ n ≤
      (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Gamma (n + Module.finrank ℝ E / 2 - 1) *
          (‖x‖ ^ 2 / 4) ^ (-(n + Module.finrank ℝ E / 2 - 1 : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := n + d / 2 - 1 with hα_def
  set b : ℝ := ‖x‖ ^ 2 / 4 with hb_def
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ d := Nat.cast_nonneg _
  have hα : 0 < α := by linarith
  have hb : 0 < b := by have := norm_pos_iff.2 hx; positivity
  set g : ℝ → ℝ := fun s => s ^ (-(α + 1)) * exp (-(b / s)) with hg_def
  have hαexp : -(α + 1) = -d / 2 - n := by rw [hα_def]; ring
  have heq : ∀ s, 0 < s → heatKernel s x / s ^ n = (4 * π) ^ (-d / 2) * g s := by
    intro s hs
    have hgauss : -‖x‖ ^ 2 / (4 * s) = -(b / s) := by rw [hb_def]; ring
    rw [heatKernel_apply, mul_rpow (by positivity) hs.le, hg_def]
    dsimp only
    rw [hαexp, rpow_sub hs, rpow_natCast, hgauss]
    ring
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_rpow_mul_exp_neg_div_Ioi hα hb
  have hg_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ g s := fun s hs => by
    have hs : 0 < s := hs
    rw [hg_def]
    positivity
  calc ∫ s in Ioi t, heatKernel s x / s ^ n = ∫ s in Ioi t, (4 * π) ^ (-d / 2) * g s :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs => heq s (ht.trans hs)
    _ = (4 * π) ^ (-d / 2) * ∫ s in Ioi t, g s := integral_const_mul _ _
    _ ≤ (4 * π) ^ (-d / 2) * ∫ s in Ioi 0, g s := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hg_int
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hg_nonneg))
          (Eventually.of_forall fun y hy => Ioi_subset_Ioi ht.le hy)) (by positivity)
    _ = (4 * π) ^ (-d / 2) * Gamma α * b ^ (-α) := by
        rw [integral_rpow_mul_exp_neg_div_Ioi hα hb, one_div, inv_rpow hb.le, ← rpow_neg hb.le]
        ring

/-- The time integrals of the heat kernel are related by the heat equation:
`(d + 2)/4 ∫_t^∞ K_s(x)/s² ds - ‖x‖²/8 ∫_t^∞ K_s(x)/s³ ds = K_t(x)/(2t)`, since the integrand is
the time derivative of `-K_s(x)/(2s)`. -/
theorem integral_heatKernel_div_sq_sub {t : ℝ} (ht : 0 < t) (x : E) :
    (Module.finrank ℝ E + 2) / 4 * (∫ s in Ioi t, heatKernel s x / s ^ 2) -
      ‖x‖ ^ 2 / 8 * (∫ s in Ioi t, heatKernel s x / s ^ 3) = heatKernel t x / (2 * t) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd_def
  have hderiv : ∀ s ∈ Ioi t, HasDerivAt (fun s => -(heatKernel s x / (2 * s)))
      ((d + 2) / 4 * (heatKernel s x / s ^ 2) - ‖x‖ ^ 2 / 8 * (heatKernel s x / s ^ 3)) s := by
    intro s hs
    have hs0 : 0 < s := ht.trans hs
    have h := ((hasDerivAt_heatKernel hs0 x).div ((hasDerivAt_id' s).const_mul 2)
      (mul_ne_zero two_ne_zero hs0.ne')).neg
    convert h using 1
    rw [laplacian_heatKernel, hd_def]
    field_simp
    ring
  have hlim : Tendsto (fun s => -(heatKernel s x / (2 * s))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => heatKernel s x / (2 * s)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun s : ℝ => (2 * s)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop two_pos)
      refine squeeze_zero' ?_ ?_ hinv
      · filter_upwards [eventually_gt_atTop 0] with s hs
        exact div_nonneg (heatKernel_pos hs x).le (by positivity)
      · filter_upwards [eventually_ge_atTop (1 / (4 * π))] with s hs
        have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
        rw [div_eq_mul_inv]
        refine mul_le_of_le_one_left (by positivity) ((heatKernel_le hs0 x).trans ?_)
        refine rpow_le_one_of_one_le_of_nonpos ?_ (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 (Nat.cast_nonneg _)) zero_le_two)
        rw [div_le_iff₀ (by positivity)] at hs
        linarith
    simpa using h0.neg
  have hcont : ContinuousWithinAt (fun s => -(heatKernel s x / (2 * s))) (Ici t) t :=
    (((hasDerivAt_heatKernel ht x).continuousAt.div (continuousAt_id.const_mul 2)
      (mul_ne_zero two_ne_zero ht.ne')).neg).continuousWithinAt
  have hint2 := integrableOn_heatKernel_div_pow ht le_rfl x
  have hint3 := integrableOn_heatKernel_div_pow ht (by norm_num : 2 ≤ 3) x
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((hint2.const_mul _).sub (hint3.const_mul _)) hlim
  rw [integral_sub (hint2.const_mul _) (hint3.const_mul _), integral_const_mul,
    integral_const_mul] at h
  rw [h]
  ring

/-- Near field: `∫_1^∞ K_s(x)/s^n ds ≤ (4π)^(-d/2)/(n - 1)`. -/
private theorem integral_Ioi_one_heatKernel_div_pow_le {n : ℕ} (hn : 2 ≤ n) (x : E) :
    ∫ s in Ioi 1, heatKernel s x / s ^ n ≤
      (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) / (n - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc ∫ s in Ioi 1, heatKernel s x / s ^ n
      ≤ ∫ s in Ioi 1, (4 * π * 1) ^ (-(Module.finrank ℝ E : ℝ) / 2) * s ^ (-(n : ℝ)) :=
        setIntegral_mono_on (integrableOn_heatKernel_div_pow one_pos hn x)
          (integrableOn_heatKernel_bound one_pos hn) measurableSet_Ioi
          fun s hs => (le_abs_self _).trans (norm_heatKernel_div_pow_le one_pos (le_of_lt hs) n x)
    _ = _ := by
        have hn1 : -(n : ℝ) + 1 ≠ 0 := by linarith
        have hn1' : (n : ℝ) - 1 ≠ 0 := by linarith
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, one_rpow, mul_one]
        field_simp
        ring

omit [FiniteDimensional ℝ E] in
/-- Far field: for `x ≠ 0`,
`‖x‖^(2n - 3) ∫_1^∞ K_s(x)/s^n ds ≤ (4π)^(-d/2) Γ(α) 4^α ‖x‖^(-(d + 1))`, `α = n + d/2 - 1`. -/
private theorem norm_pow_mul_integral_heatKernel_div_pow_le {n : ℕ} (hn : 2 ≤ n) {x : E}
    (hx : x ≠ 0) :
    ‖x‖ ^ (2 * n - 3) * (∫ s in Ioi 1, heatKernel s x / s ^ n) ≤
      (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Gamma (n + Module.finrank ℝ E / 2 - 1) *
        4 ^ (n + Module.finrank ℝ E / 2 - 1 : ℝ) * ‖x‖ ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd_def
  set α : ℝ := n + d / 2 - 1 with hα_def
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hpow : (‖x‖ ^ 2 / 4) ^ (-α) = 4 ^ α * ‖x‖ ^ (-(2 * α)) := by
    rw [div_rpow (by positivity) (by norm_num), ← rpow_natCast, ← rpow_mul hx0.le,
      rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    push_cast
    field_simp
  have hexp : ‖x‖ ^ (2 * n - 3) * ‖x‖ ^ (-(2 * α)) = ‖x‖ ^ (-(d + 1)) := by
    rw [← rpow_natCast, ← rpow_add hx0]
    congr 1
    rw [Nat.cast_sub (by omega), hα_def]
    push_cast
    ring
  have hI := integral_heatKernel_div_pow_le_of_ne_zero one_pos hn hx
  rw [← hd_def, ← hα_def, hpow] at hI
  calc ‖x‖ ^ (2 * n - 3) * (∫ s in Ioi 1, heatKernel s x / s ^ n)
      ≤ ‖x‖ ^ (2 * n - 3) * ((4 * π) ^ (-d / 2) * Gamma α * (4 ^ α * ‖x‖ ^ (-(2 * α)))) := by
        gcongr
    _ = _ := by rw [← hexp]; ring

/-- **Decay of the time integrals.** The time integrals decay at the rate fixed by parabolic
scaling: for `n ≥ 2` and `d = dim E`, `‖x‖^(2n - 3) ∫_1^∞ K_s(x)/s^n ds ≤ C (1 + ‖x‖)^(-(d + 1))`
for a constant `C`. -/
theorem exists_norm_pow_mul_integral_heatKernel_div_pow_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C, ∀ x : E, ‖x‖ ^ (2 * n - 3) * (∫ s in Ioi 1, heatKernel s x / s ^ n) ≤
      C * (1 + ‖x‖) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := n + d / 2 - 1 with hα_def
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hα : 0 < α := by linarith [hd]
  set c₁ : ℝ := (4 * π) ^ (-d / 2) / (n - 1)
  set c₂ : ℝ := (4 * π) ^ (-d / 2) * Gamma α * 4 ^ α
  have hc₁ : 0 ≤ c₁ := div_nonneg (by positivity) (by linarith)
  have hc₂ : 0 ≤ c₂ := by have := Gamma_pos_of_pos hα; positivity
  have h2 : (2 : ℝ) ^ (d + 1) * 2 ^ (-(d + 1)) = 1 := by simp [← rpow_add two_pos]
  refine ⟨2 ^ (d + 1) * (c₁ + c₂), fun x => ?_⟩
  have hI0 := integral_heatKernel_div_pow_nonneg zero_le_one n x
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · -- Near the origin both factors are bounded and `(1 + ‖x‖)^(-(d + 1)) ≥ 2^(-(d + 1))`.
    have hlow : (2 : ℝ) ^ (-(d + 1)) ≤ (1 + ‖x‖) ^ (-(d + 1)) :=
      rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [hd])
    calc ‖x‖ ^ (2 * n - 3) * (∫ s in Ioi 1, heatKernel s x / s ^ n) ≤ 1 * c₁ :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) hx)
            (integral_Ioi_one_heatKernel_div_pow_le hn x) hI0 zero_le_one
      _ ≤ 2 ^ (d + 1) * (c₁ + c₂) * 2 ^ (-(d + 1)) := by
          rw [mul_right_comm, h2]; linarith
      _ ≤ 2 ^ (d + 1) * (c₁ + c₂) * (1 + ‖x‖) ^ (-(d + 1)) := by gcongr
  · -- Far away, `1 + ‖x‖ ≤ 2‖x‖` turns the Gamma-function bound into the claim.
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx
    have hfar : (2 * ‖x‖) ^ (-(d + 1)) ≤ (1 + ‖x‖) ^ (-(d + 1)) :=
      rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [hd])
    rw [mul_rpow (by norm_num) hx0.le] at hfar
    calc ‖x‖ ^ (2 * n - 3) * (∫ s in Ioi 1, heatKernel s x / s ^ n)
        ≤ c₂ * ‖x‖ ^ (-(d + 1)) :=
          norm_pow_mul_integral_heatKernel_div_pow_le hn (norm_pos_iff.1 hx0)
      _ = 2 ^ (d + 1) * c₂ * (2 ^ (-(d + 1)) * ‖x‖ ^ (-(d + 1))) := by
          simp only [c₂]
          linear_combination (-((4 * π) ^ (-d / 2) * Gamma α * 4 ^ α * ‖x‖ ^ (-(d + 1)))) * h2
      _ ≤ 2 ^ (d + 1) * (c₁ + c₂) * (1 + ‖x‖) ^ (-(d + 1)) := by
          gcongr
          linarith

end TauCeti
