/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.EReal.Inv
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Data.ENNReal.Inv

/-!
# Scaled logarithms of extended nonnegative reals

At a nonnegative multiplier `e`, the scaled logarithm `x ↦ e * log x` from `ℝ≥0∞` to `EReal` is
monotone. Exponential rates `e * log (μ A)`, as in large deviations, are therefore monotone in the
set `A`. Along a filter, with multipliers `ε i`, the upper and lower limits of the scaled
logarithms `ε i * log (u i)` are the logarithms of the upper and lower limits of the powers
`u i ^ ε i`; this turns estimates of exponential rates into estimates in `ℝ≥0∞`. Since
`0 * log x = 0`, a negative limsup of `ε i * log (u i)` forces the multipliers `ε i` to be
eventually positive; if moreover `ε i → 0`, it forces `u i → 0` at an exponential rate.

The file starts with the extended logarithm of an extended norm `‖x‖ₑ`: off zero it is the real
logarithm `Real.log ‖x‖`, which turns logarithms of distances in `EReal` into real ones.

For finite samples, bounds on the prefactor in a type class probability give two-sided
bounds on its extended logarithm.

## Main results

* `TauCeti.ENNReal.log_enorm_of_ne_zero`: off zero, the extended logarithm of the extended norm
  is the real logarithm of the norm.
* `ENNReal.toReal_log`: the real part of the extended logarithm is the real logarithm of
  the real part.
* `ENNReal.log_div_le_iff`: for real `t > 0`, `log d / t ≤ a` exactly when `d ≤ exp (a * t)`.
* `TauCeti.ENNReal.coe_mul_log_monotone`: the scaled logarithm is monotone.
* `TauCeti.ENNReal.coe_mul_log_ofReal_exp_div_mul`: the scaled logarithm turns a factor
  `exp (r / e)` into the summand `r`.
* `TauCeti.ENNReal.limsup_coe_mul_log`, `TauCeti.ENNReal.liminf_coe_mul_log`: the upper and lower
  limits of scaled logarithms as logarithms of upper and lower limits of powers.
* `TauCeti.ENNReal.limsup_coe_mul_log_mono`, `TauCeti.ENNReal.liminf_coe_mul_log_mono`: the upper
  and lower limits of scaled logarithms are monotone in the sequence.
* `TauCeti.ENNReal.le_liminf_coe_mul_log_of_ofReal_exp_div_le`: eventual exponential lower
  bounds `exp (r i / ε i) ≤ u i` with `r i → t` give the lower rate at least `t`.
* `TauCeti.ENNReal.limsup_coe_mul_log_le_of_le_ofReal_exp_div`: eventual exponential upper
  bounds `u i ≤ exp (r i / ε i)` with `r i → t` give the upper rate at most `t`.
* `TauCeti.ENNReal.eventually_pos_of_limsup_coe_mul_log_lt_zero`: a negative limsup of scaled
  logarithms forces eventually positive multipliers.
* `TauCeti.ENNReal.eventually_pos_of_bot_lt_liminf_coe_mul_log`: at eventually positive
  multipliers, a liminf of scaled logarithms above `⊥` forces the sequence to be eventually
  positive.
* `TauCeti.ENNReal.eventually_le_ofReal_exp_div_of_limsup_lt`: a limsup of scaled logarithms
  below `c` gives the eventual bounds `u i ≤ exp (c / ε i)`.
* `TauCeti.ENNReal.tendsto_zero_of_limsup_coe_mul_log_lt_zero`: at multipliers tending to `0`, a
  negative limsup of scaled logarithms forces the sequence to tend to `0`.
* `TauCeti.ENNReal.log_bounds_of_eq_mul_exp`: if `p = F * exp (-(N * D)) ≤ 1`, `N ≥ 0` and
  `exp (-L) ≤ F ≤ 1`, then `log p` lies between `-N * max D 0 - L` and `-N * max D 0`.
* `ENNReal.le_inv_rpow_iff_toENNReal_log_div_le`: for `ε ∈ (0, 1)`, `N ≤ ε⁻¹ ^ d` holds exactly
  when `(log N / log ε⁻¹).toENNReal ≤ d`.
* `ENNReal.toENNReal_log_div_log_inv_eq_ofReal`: for finite `n : ℕ∞` and `ε ≤ 1`, the extended
  logarithm ratio agrees with `ENNReal.ofReal (Real.log n.toNat / Real.log ε⁻¹)`.
* `ENNReal.iInf_eventually_le_eq_limsup` and `ENNReal.iInf_frequently_le_eq_liminf`: the infimum
  of `d : ℝ≥0` eventually (respectively frequently) bounding `f : α → ℝ≥0∞` is `limsup f`
  (respectively `liminf f`).
* `ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_toENNReal_log_div`,
  `ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_toENNReal_log_div`,
  `ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_ofReal_log_div`, and
  `ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_ofReal_log_div`: power-growth exponents expressed
  as `limsup` and `liminf` of log ratios.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.ENNReal

/-- Off zero, the extended logarithm of the extended norm is the real logarithm of the norm. -/
theorem log_enorm_of_ne_zero {E : Type*} [NormedAddGroup E] {x : E} (hx : x ≠ 0) :
    ENNReal.log ‖x‖ₑ = (Real.log ‖x‖ : EReal) := by
  rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hx)]

/-- The real part of the extended logarithm is the real logarithm of the real part. At `0` and `∞`
both sides vanish: the logarithms `⊥` and `⊤` have real part `0`, and so does `Real.log 0`. -/
@[simp]
theorem _root_.ENNReal.toReal_log (x : ℝ≥0∞) : (ENNReal.log x).toReal = Real.log x.toReal := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rcases eq_or_ne x ⊤ with rfl | htop
  · simp
  rw [ENNReal.log_pos_real h0 htop, EReal.toReal_coe]

/-- At a real `t > 0`, the bound `log d / t ≤ a` on the extended logarithm says
`d ≤ exp (a * t)`. This includes `d = 0`, where `log d = ⊥`, and `d = ∞`, where `log d = ⊤`. -/
theorem _root_.ENNReal.log_div_le_iff {d : ℝ≥0∞} {a t : ℝ} (ht : 0 < t) :
    ENNReal.log d / (t : EReal) ≤ a ↔ d ≤ ENNReal.ofReal (Real.exp (a * t)) := by
  rw [EReal.div_le_iff_le_mul (EReal.coe_pos.2 ht) (EReal.coe_ne_top t), ← EReal.coe_mul,
    ← EReal.exp_le_exp_iff, ENNReal.exp_log, EReal.exp_coe, mul_comm t a]

/-- At a nonnegative multiplier `e`, the scaled logarithm `x ↦ e * log x` is monotone. -/
theorem coe_mul_log_monotone (e : ℝ≥0) :
    Monotone fun x : ℝ≥0∞ => ((e : ℝ) : EReal) * ENNReal.log x :=
  fun _ _ h => mul_le_mul_of_nonneg_left (ENNReal.log_monotone h) (by exact_mod_cast e.coe_nonneg)

/-- At a positive multiplier `e`, the scaled logarithm turns a factor `exp (r / e)` into the
summand `r`: `e * log (exp (r / e) * x) = r + e * log x`. -/
theorem coe_mul_log_ofReal_exp_div_mul {e : ℝ≥0} (he : 0 < e) (r : ℝ) (x : ℝ≥0∞) :
    ((e : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (r / e)) * x) =
      (r : EReal) + ((e : ℝ) : EReal) * ENNReal.log x := by
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast e.coe_nonneg) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_div_cancel₀ r (NNReal.coe_ne_zero.2 he.ne')]

variable {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}

/-- The upper limit of `ε i * log (u i)` is the logarithm of the upper limit of `u i ^ ε i`. -/
theorem limsup_coe_mul_log (u : ι → ℝ≥0∞) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l =
      ENNReal.log (limsup (fun i => u i ^ (ε i : ℝ)) l) := by
  simp_rw [← ENNReal.log_rpow]
  exact ENNReal.logOrderIso.limsup_apply.symm

/-- The lower limit of `ε i * log (u i)` is the logarithm of the lower limit of `u i ^ ε i`. -/
theorem liminf_coe_mul_log (u : ι → ℝ≥0∞) :
    liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l =
      ENNReal.log (liminf (fun i => u i ^ (ε i : ℝ)) l) := by
  simp_rw [← ENNReal.log_rpow]
  exact ENNReal.logOrderIso.liminf_apply.symm

/-- The upper limit of `ε i * log (u i)` is monotone in `u`: an eventual inequality `u ≤ v`
along `l` suffices. -/
theorem limsup_coe_mul_log_mono {u v : ι → ℝ≥0∞} (h : ∀ᶠ i in l, u i ≤ v i) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤
      limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l :=
  limsup_le_limsup (h.mono fun i hi => coe_mul_log_monotone (ε i) hi)

/-- The lower limit of `ε i * log (u i)` is monotone in `u`: an eventual inequality `u ≤ v`
along `l` suffices. -/
theorem liminf_coe_mul_log_mono {u v : ι → ℝ≥0∞} (h : ∀ᶠ i in l, u i ≤ v i) :
    liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l :=
  liminf_le_liminf (h.mono fun i hi => coe_mul_log_monotone (ε i) hi)

/-- **Exponential lower bounds give lower rates.** If eventually `ε i > 0` and
`exp (r i / ε i) ≤ u i` along `l`, with `r i → t`, then the lower limit of the scaled logarithms
`ε i * log (u i)` is at least `t`. -/
theorem le_liminf_coe_mul_log_of_ofReal_exp_div_le {u : ι → ℝ≥0∞} {r : ι → ℝ} {t : ℝ}
    (hε : ∀ᶠ i in l, 0 < ε i) (hu : ∀ᶠ i in l, ENNReal.ofReal (Real.exp (r i / ε i)) ≤ u i)
    (hr : Tendsto r l (𝓝 t)) :
    (t : EReal) ≤ liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  calc (t : EReal) = liminf (fun i => (r i : EReal)) l :=
        ((continuous_coe_real_ereal.tendsto _).comp hr).liminf_eq.symm
    _ = liminf (fun i => ((ε i : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (r i / ε i)))) l :=
        liminf_congr (hε.mono fun i hi => by
          simpa using (coe_mul_log_ofReal_exp_div_mul hi (r i) 1).symm)
    _ ≤ _ := liminf_coe_mul_log_mono hu

/-- **Exponential upper bounds give upper rates.** If eventually `ε i > 0` and
`u i ≤ exp (r i / ε i)` along `l`, with `r i → t`, then the upper limit of the scaled logarithms
`ε i * log (u i)` is at most `t`. -/
theorem limsup_coe_mul_log_le_of_le_ofReal_exp_div {u : ι → ℝ≥0∞} {r : ι → ℝ} {t : ℝ}
    (hε : ∀ᶠ i in l, 0 < ε i) (hu : ∀ᶠ i in l, u i ≤ ENNReal.ofReal (Real.exp (r i / ε i)))
    (hr : Tendsto r l (𝓝 t)) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤ t := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  calc limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l
      ≤ limsup (fun i => ((ε i : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (r i / ε i)))) l :=
        limsup_coe_mul_log_mono hu
    _ = limsup (fun i => (r i : EReal)) l :=
        limsup_congr (hε.mono fun i hi => by
          simpa using coe_mul_log_ofReal_exp_div_mul hi (r i) 1)
    _ = t := ((continuous_coe_real_ereal.tendsto _).comp hr).limsup_eq

/-- If the scaled logarithms `ε i * log (u i)` have negative limsup, the multipliers `ε i` are
eventually positive: at `ε i = 0` the scaled logarithm is `0 * log (u i) = 0`. -/
theorem eventually_pos_of_limsup_coe_mul_log_lt_zero {u : ι → ℝ≥0∞}
    (h : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l < 0) :
    ∀ᶠ i in l, 0 < ε i := by
  filter_upwards [eventually_lt_of_limsup_lt h] with i hi
  refine pos_iff_ne_zero.2 fun h0 => ?_
  simp [h0] at hi

/-- If the scaled logarithms `ε i * log (u i)` have liminf above `⊥` and the multipliers are
eventually positive, then `u i` is eventually positive: at a positive multiplier the scaled
logarithm of `0` is `ε i * ⊥ = ⊥`. -/
theorem eventually_pos_of_bot_lt_liminf_coe_mul_log {u : ι → ℝ≥0∞}
    (h : ⊥ < liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l)
    (hε : ∀ᶠ i in l, 0 < ε i) :
    ∀ᶠ i in l, 0 < u i := by
  filter_upwards [eventually_lt_of_lt_liminf h, hε] with i hi hεi
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast hεi)] at hi
  exact lt_irrefl _ hi

/-- If the scaled logarithms `ε i * log (u i)` have limsup below a real number `c` and the
multipliers are eventually positive, then eventually `u i ≤ exp (c / ε i)`. -/
theorem eventually_le_ofReal_exp_div_of_limsup_lt {u : ι → ℝ≥0∞} {c : ℝ}
    (h : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l < c)
    (hε : ∀ᶠ i in l, 0 < ε i) :
    ∀ᶠ i in l, u i ≤ ENNReal.ofReal (Real.exp (c / ε i)) := by
  filter_upwards [eventually_lt_of_limsup_lt h, hε] with i hi hεi
  have hεi' : (0 : EReal) < ((ε i : ℝ) : EReal) := by exact_mod_cast hεi
  -- Divide the exponent by the multiplier.
  have hlog : ENNReal.log (u i) ≤ ENNReal.log (ENNReal.ofReal (Real.exp (c / ε i))) := by
    rw [← EReal.exp_coe, EReal.log_exp, EReal.coe_div,
      EReal.le_div_iff_mul_le hεi' (EReal.coe_ne_top _), mul_comm]
    exact hi.le
  exact ENNReal.log_le_log_iff.1 hlog

/-- At multipliers `ε i` tending to `0`, a negative limsup of the scaled logarithms
`ε i * log (u i)` forces `u i → 0`: below a negative rate `c`, eventually
`u i ≤ exp (c / ε i)`, and these bounds tend to `0`. -/
theorem tendsto_zero_of_limsup_coe_mul_log_lt_zero (hε : Tendsto ε l (𝓝 0)) {u : ι → ℝ≥0∞}
    (h : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l < 0) :
    Tendsto u l (𝓝 0) := by
  obtain ⟨c, hc, hc0⟩ := EReal.exists_between_coe_real h
  have hpos := eventually_pos_of_limsup_coe_mul_log_lt_zero h
  have hε' : Tendsto (fun i => (ε i : ℝ)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 hε,
      hpos.mono fun i hi => Set.mem_Ioi.2 (NNReal.coe_pos.2 hi)⟩
  -- The bounds `exp (c / ε i)` tend to `0`.
  have hexp : Tendsto (fun i => ENNReal.ofReal (Real.exp (c / ε i))) l (𝓝 0) := by
    have hdiv : Tendsto (fun i => c / (ε i : ℝ)) l atBot := by
      simpa only [div_eq_mul_inv, Function.comp_def] using
        (tendsto_inv_nhdsGT_zero.comp hε').const_mul_atTop_of_neg (EReal.coe_neg'.1 hc0)
    simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hdiv)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (.of_forall fun _ => bot_le) (eventually_le_ofReal_exp_div_of_limsup_lt hc hpos)

/-- If `p = F * exp (-(N * D)) ≤ 1` with `N ≥ 0` and `exp (-L) ≤ F ≤ 1`, then the
extended logarithm of `p` lies between `-N * max D 0 - L` and `-N * max D 0`. -/
theorem log_bounds_of_eq_mul_exp {p F D L N : ℝ} (hN : 0 ≤ N) (hF0 : 0 < F)
    (hF1 : F ≤ 1) (hFL : -L ≤ Real.log F) (hp1 : p ≤ 1) (hp : p = F * Real.exp (-(N * D))) :
    ENNReal.log (ENNReal.ofReal p) ≤ -(N : EReal) * (ENNReal.ofReal D : EReal) ∧
      -(N : EReal) * (ENNReal.ofReal D : EReal) - (L : EReal) ≤
        ENNReal.log (ENNReal.ofReal p) := by
  have hp0 : 0 < p := hp ▸ mul_pos hF0 (Real.exp_pos _)
  have hlog : Real.log p = Real.log F - N * D := by
    rw [hp, Real.log_mul hF0.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlp : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1
  have hlF : Real.log F ≤ 0 := Real.log_nonpos hF0.le hF1
  rw [ENNReal.log_ofReal_of_pos hp0, EReal.coe_ennreal_ofReal]
  norm_cast
  rcases le_total D 0 with h | h
  · rw [max_eq_right h]
    constructor <;> nlinarith [mul_nonneg hN (neg_nonneg.2 h)]
  · rw [max_eq_left h]
    constructor <;> linarith

/-- For `ε ∈ (0, 1)` in `ℝ≥0`, `N ≤ ε⁻¹ ^ d` holds if and only if
`(ENNReal.log N / ENNReal.log ε⁻¹).toENNReal ≤ d`. -/
theorem _root_.ENNReal.le_inv_rpow_iff_toENNReal_log_div_le {N : ℝ≥0∞} {ε d : ℝ≥0}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    N ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) ↔
      (ENNReal.log N / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal ≤ d := by
  have hlog_eq : ENNReal.log (ε : ℝ≥0∞)⁻¹ = (Real.log (ε : ℝ)⁻¹ : EReal) := by
    rw [ENNReal.log_inv, ENNReal.log_of_nnreal hε₀.ne', Real.log_inv, EReal.coe_neg]
  have hlog_pos : 0 < Real.log (ε : ℝ)⁻¹ :=
    Real.log_pos ((one_lt_inv₀ (NNReal.coe_pos.2 hε₀)).2 (NNReal.coe_lt_coe.2 hε₁))
  rw [← ENNReal.log_le_log_iff, ENNReal.log_rpow,
    ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal_eq_max, max_le_iff,
    and_iff_right (EReal.coe_ennreal_nonneg _), hlog_eq,
    EReal.div_le_iff_le_mul (EReal.coe_pos.2 hlog_pos) (EReal.coe_ne_top _), mul_comm]
  rfl

/-- For a finite `n : ℕ∞` and `ε ≤ 1` in `ℝ≥0`, the `ℝ≥0∞`-valued ratio of extended logarithms
agrees with `ENNReal.ofReal (Real.log n.toNat / Real.log ε⁻¹)`. At `ε = 0` and `ε = 1` both sides
are `0`. -/
theorem _root_.ENNReal.toENNReal_log_div_log_inv_eq_ofReal {n : ℕ∞} (hn : n ≠ ⊤) {ε : ℝ≥0}
    (hε : ε ≤ 1) :
    (ENNReal.log (n : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal =
      ENNReal.ofReal (Real.log n.toNat / Real.log (ε : ℝ)⁻¹) := by
  rcases eq_zero_or_pos ε with rfl | hε₀
  · simp [EReal.div_top]
  rcases eq_or_lt_of_le hε with rfl | hε₁
  · simp [EReal.div_zero]
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hn
  rw [ENat.toENNReal_coe, ENat.toNat_natCast]
  have hlog_eq : ENNReal.log (ε : ℝ≥0∞)⁻¹ = (Real.log (ε : ℝ)⁻¹ : EReal) := by
    rw [ENNReal.log_inv, ENNReal.log_of_nnreal hε₀.ne', Real.log_inv, EReal.coe_neg]
  have hlog_pos : 0 < Real.log (ε : ℝ)⁻¹ :=
    Real.log_pos ((one_lt_inv₀ (NNReal.coe_pos.2 hε₀)).2 (NNReal.coe_lt_coe.2 hε₁))
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Nat.cast_zero, ENNReal.log_zero, hlog_eq,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.2 hlog_pos) (EReal.coe_ne_top _)]
    simp
  · rw [hlog_eq, ← ENNReal.ofReal_natCast k, ENNReal.log_ofReal_of_pos (Nat.cast_pos.2
      (Nat.pos_of_ne_zero hk)), ← EReal.coe_div, EReal.real_coe_toENNReal]

/-- The infimum of exponents `d : ℝ≥0` that eventually bound `f : α → ℝ≥0∞` along `l` equals
`limsup f l`. -/
theorem _root_.ENNReal.iInf_eventually_le_eq_limsup {α : Type*} (f : α → ℝ≥0∞) (l : Filter α) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, f a ≤ d), (d : ℝ≥0∞)) = limsup f l := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd => ?_
    exact iInf₂_le d ((Filter.eventually_lt_of_limsup_lt hd).mono fun _ h => h.le)
  · exact le_iInf₂ fun _ hd => Filter.limsup_le_of_le (by isBoundedDefault) hd

/-- The infimum of exponents `d : ℝ≥0` that frequently bound `f : α → ℝ≥0∞` along `l` equals
`liminf f l`. -/
theorem _root_.ENNReal.iInf_frequently_le_eq_liminf {α : Type*} (f : α → ℝ≥0∞) (l : Filter α) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, f a ≤ d), (d : ℝ≥0∞)) = liminf f l := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd => ?_
    exact iInf₂_le d ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hd).mono
      fun _ h => h.le)
  · exact le_iInf₂ fun _ hd => Filter.liminf_le_of_frequently_le' hd

/-- Along scales eventually in `(0, 1)`, the infimum of exponents `d : ℝ≥0` with
`N a ≤ (r a)⁻¹ ^ d` eventually is the `limsup` of `(log (N a) / log (r a)⁻¹).toENNReal`. -/
theorem _root_.ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_toENNReal_log_div {α : Type*}
    {l : Filter α} (N : α → ℝ≥0∞) {r : α → ℝ≥0} (hr : ∀ᶠ a in l, r a ∈ Set.Ioo 0 1) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      limsup (fun a => (ENNReal.log (N a) / ENNReal.log (r a : ℝ≥0∞)⁻¹).toENNReal) l := by
  have heq (d : ℝ≥0) : (∀ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)) ↔
      ∀ᶠ a in l, (ENNReal.log (N a) / ENNReal.log (r a : ℝ≥0∞)⁻¹).toENNReal ≤ d :=
    eventually_congr (hr.mono fun _ h => ENNReal.le_inv_rpow_iff_toENNReal_log_div_le h.1 h.2)
  simp_rw [heq]
  exact ENNReal.iInf_eventually_le_eq_limsup _ l

/-- Along scales eventually in `(0, 1)`, the infimum of exponents `d : ℝ≥0` with
`N a ≤ (r a)⁻¹ ^ d` frequently is the `liminf` of `(log (N a) / log (r a)⁻¹).toENNReal`. -/
theorem _root_.ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_toENNReal_log_div {α : Type*}
    {l : Filter α} (N : α → ℝ≥0∞) {r : α → ℝ≥0} (hr : ∀ᶠ a in l, r a ∈ Set.Ioo 0 1) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      liminf (fun a => (ENNReal.log (N a) / ENNReal.log (r a : ℝ≥0∞)⁻¹).toENNReal) l := by
  have heq (d : ℝ≥0) : (∃ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)) ↔
      ∃ᶠ a in l, (ENNReal.log (N a) / ENNReal.log (r a : ℝ≥0∞)⁻¹).toENNReal ≤ d :=
    frequently_congr (hr.mono fun _ h => ENNReal.le_inv_rpow_iff_toENNReal_log_div_le h.1 h.2)
  simp_rw [heq]
  exact ENNReal.iInf_frequently_le_eq_liminf _ l

/-- Along scales eventually in `(0, 1)` and eventually finite counts `N : α → ℕ∞`, the upper
power-growth exponent is the `limsup` of `ENNReal.ofReal (Real.log (N a).toNat / Real.log (r a)⁻¹)`.
-/
theorem _root_.ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_ofReal_log_div {α : Type*}
    {l : Filter α} (N : α → ℕ∞) {r : α → ℝ≥0} (hr : ∀ᶠ a in l, r a ∈ Set.Ioo 0 1)
    (hN : ∀ᶠ a in l, N a ≠ ⊤) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, (N a : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      limsup (fun a => ENNReal.ofReal (Real.log (N a).toNat / Real.log (r a : ℝ)⁻¹)) l := by
  rw [ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_toENNReal_log_div _ hr]
  exact limsup_congr ((hr.and hN).mono fun _ ⟨h, hn⟩ =>
    ENNReal.toENNReal_log_div_log_inv_eq_ofReal hn h.2.le)

/-- Along scales eventually in `(0, 1)` and eventually finite counts `N : α → ℕ∞`, the lower
power-growth exponent is the `liminf` of `ENNReal.ofReal (Real.log (N a).toNat / Real.log (r a)⁻¹)`.
-/
theorem _root_.ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_ofReal_log_div {α : Type*}
    {l : Filter α} (N : α → ℕ∞) {r : α → ℝ≥0} (hr : ∀ᶠ a in l, r a ∈ Set.Ioo 0 1)
    (hN : ∀ᶠ a in l, N a ≠ ⊤) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, (N a : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      liminf (fun a => ENNReal.ofReal (Real.log (N a).toNat / Real.log (r a : ℝ)⁻¹)) l := by
  rw [ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_toENNReal_log_div _ hr]
  exact liminf_congr ((hr.and hN).mono fun _ ⟨h, hn⟩ =>
    ENNReal.toENNReal_log_div_log_inv_eq_ofReal hn h.2.le)

end TauCeti.ENNReal
