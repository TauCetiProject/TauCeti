/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Integral.RieszPotential.Composition

/-!
# Time integrals of the heat kernel

On a finite-dimensional real inner product space `E` of dimension `d`, this file studies the
time integrals `∫_t^∞ K_s(x)/s^n ds` of the heat kernel `K_s` for `t > 0` and `n ≥ 2`. They appear
when a kernel built from the heat kernel is integrated in time, for instance the matrix kernel
`K_t 1 + ∫_t^∞ ∇²K_s ds` of `e^{tΔ}` composed with the Leray projection, whose derivative is the
Oseen kernel.

In dimension `d ≥ 3` the case `n = 0` is included as well. For `x ≠ 0` the integral may then start
at `t = 0`, and it is a multiple of `‖x‖^(2 - d)`. This is the Newtonian kernel, see
`TauCeti.integral_heatKernel_Ioi_zero_eq_newtonianKernel`.

## Main declarations

* `TauCeti.integrableOn_heatKernel_div_pow`, `TauCeti.integral_heatKernel_div_pow_nonneg`: the
  time integrals exist and are nonnegative.
* `TauCeti.hasGradientAt_integral_heatKernel_div_pow`: the gradient of the time integral of
  exponent `n` is `-x/2` times the one of exponent `n + 1`. So the time integrals are smooth in `x`
  (`TauCeti.contDiff_integral_heatKernel_div_pow`).
* `TauCeti.integral_heatKernel_div_pow_eq_mul_integral_Ioi_one`: parabolic scaling,
  `∫_t^∞ K_s(x)/s^n ds = t^(1 - n) (√t)^(-d) ∫_1^∞ K_s(x/√t)/s^n ds`.
* `TauCeti.integral_heatKernel_div_pow_succ_sub`: the heat equation relates the integrals for
  `n + 1` and `n + 2`,
  `(n + d/2) ∫_t^∞ K_s(x)/s^(n+1) ds - ‖x‖²/4 ∫_t^∞ K_s(x)/s^(n+2) ds = K_t(x)/t^n`.
* `TauCeti.isSymbolAtInfinity_integral_heatKernel_div_pow`: the time integral is a symbol of order
  `-(d + 2n - 2)` at infinity, so it decays like `‖x‖^(-(d + 2n - 2))` and each derivative gains a
  further factor `‖x‖⁻¹`.
* `TauCeti.integrableOn_heatKernel_Ioi_zero`, `TauCeti.integral_heatKernel_Ioi_zero`: for `d ≥ 3`
  and `x ≠ 0` the integral `∫_0^∞ K_s(x) ds` exists and equals
  `Γ(d/2 - 1) / (4 π^(d/2)) ‖x‖^(2 - d)`.
* `TauCeti.integrableOn_heatKernel_Ioi`, `TauCeti.continuous_integral_heatKernel_Ioi`: for `d ≥ 3`
  and `t > 0` the integral `∫_t^∞ K_s(x) ds` exists for every `x` and is continuous in `x`.

## Implementation notes

Writing `K_s(x)/s^n = (4π)^(-d/2) s^(-α-1) exp(-‖x‖²/(4s))` with `α = n + d/2 - 1`, the
substitution `s = 1/σ` bounds the time integrals by `Γ(α) (‖x‖²/4)^(-α)`, which is the decay of
order zero. The gradient formula then gives the decay of every derivative, by induction on its
order for all exponents `n` at once.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set Filter Topology Asymptotics Bornology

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

variable [FiniteDimensional ℝ E]

/-- For `t > 0` and `n ≥ 2`, `s ↦ K_s(x)/s^n` is integrable on `(t, ∞)`. -/
theorem integrableOn_heatKernel_div_pow {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 2 ≤ n)
    (x : E) : IntegrableOn (fun s : ℝ => heatKernel s x / s ^ n) (Ioi t) := by
  refine (integrableOn_heatKernel_bound (E := E) ht hn).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun _ hs =>
      norm_heatKernel_div_pow_le ht (le_of_lt hs) n x))
  refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
  have hs : 0 < s := ht.trans hs
  exact ((hasDerivAt_heatKernel hs x).continuousAt.div (continuousAt_id.pow n)
    (pow_ne_zero _ hs.ne')).continuousWithinAt

/-- **The gradient of the time integrals.** For `t > 0` and `n ≥ 2`, the gradient of
`x ↦ ∫_t^∞ K_s(x)/s^n ds` is `-(∫_t^∞ K_s(x)/s^(n+1) ds / 2) x`. -/
theorem hasGradientAt_integral_heatKernel_div_pow {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 2 ≤ n)
    (x : E) : HasGradientAt (fun y : E => ∫ s in Ioi t, heatKernel s y / s ^ n)
      (-((∫ s in Ioi t, heatKernel s x / s ^ (n + 1)) / 2) • x) x := by
  have hderiv : ∀ s ∈ Ioi t, ∀ y : E, HasFDerivAt (fun z : E => heatKernel s z / s ^ n)
      ((heatKernel s y / s ^ (n + 1)) • innerSL ℝ (-(1 / 2 : ℝ) • y)) y := by
    intro s hs y
    have hs0 : s ≠ 0 := (ht.trans hs).ne'
    simp only [div_eq_mul_inv _ (s ^ n)]
    refine ((hasGradientAt_heatKernel s y).hasFDerivAt.mul_const (s ^ n)⁻¹).congr_fderiv ?_
    ext z
    simp
    field_simp
    ring
  have hint := integrableOn_heatKernel_div_pow ht (hn.trans n.le_succ) x
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioi t))
    (F := fun (y : E) s => heatKernel s y / s ^ n)
    (F' := fun y s => (heatKernel s y / s ^ (n + 1)) • innerSL ℝ (-(1 / 2 : ℝ) • y))
    (bound := fun s => (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * s ^ (-(n + 1 : ℕ) : ℝ) *
      (‖x‖ + 1))
    (Metric.ball_mem_nhds x one_pos)
    (.of_forall fun y => (integrableOn_heatKernel_div_pow ht hn y).aestronglyMeasurable)
    (integrableOn_heatKernel_div_pow ht hn x) (hint.smul_const _).aestronglyMeasurable ?_
    ((integrableOn_heatKernel_bound (E := E) ht (hn.trans n.le_succ)).mul_const _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs y _ => hderiv s hs y))
  · rw [hasGradientAt_iff_hasFDerivAt]
    convert h using 1
    rw [integral_smul_const]
    ext z
    simp
    ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs y hy => ?_)
    have hy : ‖y‖ ≤ ‖x‖ + 1 := by
      linarith [norm_le_norm_add_norm_sub' y x, mem_ball_iff_norm.1 hy]
    have hs' := norm_heatKernel_div_pow_le ht (le_of_lt hs) (n + 1) y
    rw [norm_smul, innerSL_apply_norm, norm_smul]
    refine mul_le_mul hs' ?_ (by positivity) ((norm_nonneg _).trans hs')
    norm_num
    linarith [norm_nonneg x]

/-- For `t > 0` and `n ≥ 2`, the time integral `∫_t^∞ K_s(x)/s^n ds` is smooth in `x`. -/
theorem contDiff_integral_heatKernel_div_pow {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 2 ≤ n)
    {k : ℕ∞} : ContDiff ℝ k fun x : E => ∫ s in Ioi t, heatKernel s x / s ^ n := by
  refine contDiff_all_iff_nat.2 (fun m => ?_) k
  induction m generalizing n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (hasGradientAt_integral_heatKernel_div_pow ht hn x).hasFDerivAt.continuousAt)
  | succ m ih =>
    refine (contDiff_succ_iff_hasFDerivAt (n := m)).2 ⟨_, ?_, fun x =>
      (hasGradientAt_integral_heatKernel_div_pow ht hn x).hasFDerivAt⟩
    exact (InnerProductSpace.toDual ℝ E).contDiff.comp
      (((ih (hn.trans n.le_succ)).div_const 2).neg.smul contDiff_id)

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

/-- **The time integrals are related by the heat equation.** For `t > 0` and `n ≥ 1`,
`(n + d/2) ∫_t^∞ K_s(x)/s^(n+1) ds - ‖x‖²/4 ∫_t^∞ K_s(x)/s^(n+2) ds = K_t(x)/t^n`, since the
integrand is the time derivative of `-K_s(x)/s^n`. -/
theorem integral_heatKernel_div_pow_succ_sub {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (x : E) :
    (n + Module.finrank ℝ E / 2) * (∫ s in Ioi t, heatKernel s x / s ^ (n + 1)) -
      ‖x‖ ^ 2 / 4 * (∫ s in Ioi t, heatKernel s x / s ^ (n + 2)) = heatKernel t x / t ^ n := by
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd_def
  have hderiv : ∀ s ∈ Ioi t, HasDerivAt (fun s => -(heatKernel s x / s ^ n))
      ((n + d / 2) * (heatKernel s x / s ^ (n + 1)) -
        ‖x‖ ^ 2 / 4 * (heatKernel s x / s ^ (n + 2))) s := by
    intro s hs
    have hs0 : 0 < s := ht.trans hs
    have h := ((hasDerivAt_heatKernel hs0 x).div (hasDerivAt_pow n s)
      (pow_ne_zero _ hs0.ne')).neg
    convert h using 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [laplacian_heatKernel, hd_def, Nat.add_sub_cancel]
    field_simp
    ring
  have hlim : Tendsto (fun s => -(heatKernel s x / s ^ n)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun s : ℝ => (4 * π * t) ^ (-d / 2) * s ^ (-(n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by exact_mod_cast hn : (0 : ℝ) < n)).const_mul
        ((4 * π * t) ^ (-d / 2))
    simpa using (squeeze_zero_norm' ((eventually_ge_atTop t).mono fun s hs =>
      norm_heatKernel_div_pow_le ht hs n x) hbound).neg
  have hcont : ContinuousWithinAt (fun s => -(heatKernel s x / s ^ n)) (Ici t) t :=
    (((hasDerivAt_heatKernel ht x).continuousAt.div (continuousAt_id.pow n)
      (pow_ne_zero _ ht.ne')).neg).continuousWithinAt
  have hint1 := integrableOn_heatKernel_div_pow ht (Nat.succ_le_succ hn) x
  have hint2 := integrableOn_heatKernel_div_pow ht (by omega : 2 ≤ n + 2) x
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((hint1.const_mul _).sub (hint2.const_mul _)) hlim
  rw [integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul] at h
  rw [h]
  ring

omit [FiniteDimensional ℝ E] in
/-- The time integral of exponent `n` is `O(‖x‖^(-(d + 2n - 2)))` at infinity. -/
private theorem isBigO_integral_heatKernel_div_pow {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 2 ≤ n) :
    (fun x : E => ∫ s in Ioi t, heatKernel s x / s ^ n) =O[cobounded E]
      fun x => ‖x‖ ^ (-(Module.finrank ℝ E + 2 * n - 2 : ℝ)) := by
  set α : ℝ := n + Module.finrank ℝ E / 2 - 1 with hα_def
  refine IsBigO.of_bound ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Gamma α * 4 ^ α) ?_
  filter_upwards [eventually_ne_cobounded 0] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hpow : (‖x‖ ^ 2 / 4) ^ (-α) = 4 ^ α * ‖x‖ ^ (-(Module.finrank ℝ E + 2 * n - 2 : ℝ)) := by
    rw [div_rpow (by positivity) (by norm_num), ← rpow_natCast, ← rpow_mul hx0.le,
      rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm, hα_def]
    congr 2
    push_cast
    ring
  rw [norm_of_nonneg (integral_heatKernel_div_pow_nonneg ht.le n x),
    norm_of_nonneg (by positivity), mul_assoc, ← hpow]
  exact integral_heatKernel_div_pow_le_of_ne_zero ht hn hx

/-- **Decay of the time integrals.** For `t > 0` and `n ≥ 2`, the time integral
`x ↦ ∫_t^∞ K_s(x)/s^n ds` is a symbol of order `-(d + 2n - 2)` at infinity, where `d = dim E`: its
`j`-th derivative is `O(‖x‖^(-(d + 2n - 2) - j))` for every `j`. -/
theorem isSymbolAtInfinity_integral_heatKernel_div_pow {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 2 ≤ n)
    (k : ℕ) : IsSymbolAtInfinity k (-(Module.finrank ℝ E + 2 * n - 2 : ℝ))
      fun x : E => ∫ s in Ioi t, heatKernel s x / s ^ n := by
  induction k generalizing n with
  | zero =>
    have hc := contDiff_integral_heatKernel_div_pow (E := E) ht hn (k := 0)
    refine isSymbolAtInfinity_iff.2 ⟨.of_forall fun x => hc.contDiffAt, fun j hj => ?_⟩
    obtain rfl := Nat.le_zero.1 hj
    simpa only [Nat.cast_zero, sub_zero] using
      isBigO_iteratedFDeriv_zero_iff.2 (isBigO_integral_heatKernel_div_pow (E := E) ht hn)
  | succ k ih =>
    have hc := contDiff_integral_heatKernel_div_pow (E := E) ht hn (k := (k + 1 : ℕ))
    refine isSymbolAlong_add_one_iff (n := k).2 ⟨.of_forall fun x => hc.contDiffAt,
      isBigO_integral_heatKernel_div_pow ht hn, ?_⟩
    -- The derivative is `-1/2` times the next time integral times the linear map `x ↦ ⟪x, ·⟫`.
    have h := ((ih (hn.trans n.le_succ)).smul
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).isSymbolAlong).const_smul (-(1 / 2 : ℝ))
    have hfd : fderiv ℝ (fun x : E => ∫ s in Ioi t, heatKernel s x / s ^ n) = fun x =>
        (-(1 / 2 : ℝ)) • (∫ s in Ioi t, heatKernel s x / s ^ (n + 1)) • innerSL ℝ x := by
      ext x y
      rw [(hasGradientAt_integral_heatKernel_div_pow ht hn x).hasFDerivAt.fderiv]
      simp
      ring
    rw [hfd]
    convert h using 1
    push_cast
    ring

omit [FiniteDimensional ℝ E] in
/-- In dimension at least three and away from the origin, the heat kernel is integrable over all
positive times. -/
theorem integrableOn_heatKernel_Ioi_zero (hE : 2 < Module.finrank ℝ E) {x : E} (hx : x ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ heatKernel s x) (Ioi 0) := by
  refine ⟨by simp only [heatKernel_apply]; fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ (heatKernel_pos hs x).le)]
  -- the exponent `α = 2` of the Riesz potential
  have h := lintegral_rpow_mul_heatKernel two_pos (by exact_mod_cast hE) x
  simp only [div_self (two_ne_zero' ℝ), sub_self, rpow_zero, one_mul] at h
  rw [h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_ne_top_of_ne_zero (by simpa using hx) (by simp)).lt_top

omit [FiniteDimensional ℝ E] in
/-- **The time integral of the heat kernel** in dimension `d ≥ 3`:
`∫_0^∞ K_s(x) ds = Γ(d/2 - 1) / (4 π^(d/2)) ‖x‖^(2 - d)`. For `x = 0` the heat kernel is not
integrable, and both sides are zero by convention. -/
theorem integral_heatKernel_Ioi_zero (hE : 2 < Module.finrank ℝ E) (x : E) :
    ∫ s in Ioi 0, heatKernel s x =
      Gamma ((Module.finrank ℝ E : ℝ) / 2 - 1) / (4 * π ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ‖x‖ ^ (2 - Module.finrank ℝ E : ℝ) := by
  have hd : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hE
  have hG := Gamma_pos_of_pos (by linarith : 0 < (Module.finrank ℝ E : ℝ) / 2 - 1)
  -- the exponent `α = 2` of the Riesz potential
  have h := lintegral_rpow_mul_heatKernel two_pos hd x
  simp only [div_self (two_ne_zero' ℝ), sub_self, rpow_zero, one_mul, Gamma_one,
    rieszPotentialConst_def, div_one] at h
  have hc : π ^ (2 - (Module.finrank ℝ E : ℝ) / 2) =
      π ^ 2 / π ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [rpow_sub pi_pos, rpow_two]
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ (heatKernel_pos hs x).le)
    (by simp only [heatKernel_apply]; fun_prop), h, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    toReal_eNorm, ENNReal.toReal_ofReal (by
      rw [sub_div, div_self (two_ne_zero' ℝ)]; positivity)]
  congr 1
  rw [hc, rpow_two, sub_div, div_self (two_ne_zero' ℝ)]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- In dimension at least three, the heat kernel is integrable over all times after `t > 0`, also
at the origin. -/
theorem integrableOn_heatKernel_Ioi (hE : 2 < Module.finrank ℝ E) {t : ℝ} (ht : 0 < t) (x : E) :
    IntegrableOn (fun s : ℝ ↦ heatKernel s x) (Ioi t) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (two_pos.trans hE)
  have hd : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hE
  -- the value at the origin is a power of `s` with exponent `-d / 2 < -1`, and it is the largest
  have h0 : IntegrableOn (fun s : ℝ ↦ (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      s ^ (-(Module.finrank ℝ E : ℝ) / 2)) (Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ht).const_mul _
  refine h0.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
    exact (hasDerivAt_heatKernel (ht.trans hs) x).continuousAt.continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := ht.trans hs
    rw [Real.norm_of_nonneg (heatKernel_pos hs0 x).le, ← mul_rpow (by positivity) hs0.le]
    exact heatKernel_le hs0 x

omit [FiniteDimensional ℝ E] in
/-- In dimension at least three, the time integral `∫_t^∞ K_s(x) ds` of the heat kernel is
continuous in `x` for `t > 0`. -/
theorem continuous_integral_heatKernel_Ioi (hE : 2 < Module.finrank ℝ E) {t : ℝ} (ht : 0 < t) :
    Continuous fun x : E ↦ ∫ s in Ioi t, heatKernel s x := by
  have hb := integrableOn_heatKernel_Ioi hE ht (0 : E)
  refine continuous_of_dominated
    (fun x ↦ (integrableOn_heatKernel_Ioi hE ht x).aestronglyMeasurable) (fun x ↦ ?_) hb
    (.of_forall fun s ↦ (contDiff_heatKernel s (k := 0)).continuous)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (heatKernel_pos (ht.trans hs) x).le]
  exact heatKernel_le_heatKernel_of_norm_le (ht.trans hs) (by simp)

end TauCeti
