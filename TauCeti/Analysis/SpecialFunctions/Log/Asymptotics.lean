/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic asymptotics at zero and infinity

The Chebyshev scale `x / log x` (and more generally `x / log x ^ n`) diverges, and it can be
inverted asymptotically: if `u → ∞` and `u / log u ∼ v`, then taking logarithms gives
`log u - log log u ∼ log v`, and `log log u = o(log u)`, so `log u ∼ log v`; multiplying,
`u = (u / log u) · log u ∼ v log v`.

The file also records that the logarithm `log f` and the iterated logarithm `log (log f)` do not
see a constant factor in `f`, and how a scale separation `log Y * (log m + log Y) ≤ log U`
controls `log m` and `log Y` by `log U` once `Y` is large. For the scale `√(x log x)`, which also
tends to infinity, `log √(x log x) ∼ log x / 2`.

As `t → 0⁺`, we compare `log t` with constants and with affine functions of `log t`.

## Main declarations

* `Real.isLittleO_const_log_nhdsGT_zero` — every constant is `o(log t)` as `t → 0⁺`.
* `Real.isBigO_log_const_mul_log_add_const_nhdsGT_zero` — for `r ≠ 0`,
  `log t = O(r * log t + c)` as `t → 0⁺`.

* `TauCeti.Real.isLittleO_rpow_mul_log_pow_rpow_atTop` — for `a < b` and `k : ℕ`,
  `x ^ a * log x ^ k = o(x ^ b)` as `x → +∞`.
* `TauCeti.Real.isLittleO_sqrt_mul_log_sq` — `√x * log x ^ 2 = o(x)` as `x → +∞`.
* `TauCeti.Real.isLittleO_log_div_log_sq_div` — `log x / x = o(log x ^ 2 / x)` as `x → +∞`.
* `TauCeti.Real.tendsto_const_mul_abs_rpow_div_log_abs_atTop` — a positive multiple of a
  positive power of `|x|` dominates `log |x|` as `|x| → ∞`.
* `TauCeti.Real.eventually_const_mul_log_pow_le` — a fixed multiple of a power of a scaled
  logarithm is eventually at most `x`.
* `Real.eventually_mul_log_add_one_pow_lt` — every power of `a * log x + 1` is
  eventually less than `x` as the real variable `x` tends to infinity.
* `TauCeti.Real.tendsto_div_log_pow_atTop` — `x / log x ^ n → +∞` as `x → +∞` for every `n : ℕ`.
* `TauCeti.Real.isLittleO_const_div_log_pow`, `TauCeti.Real.isLittleO_const_div_log` — a constant
  is `o(x / log x ^ n)` and `o(x / log x)` as `x → ∞`.
* `TauCeti.Real.tendsto_div_log_atTop` — `x / log x → ∞` as `x → ∞`.
* `TauCeti.Real.tendsto_sqrt_mul_log_atTop`, `TauCeti.Real.tendsto_log_sqrt_mul_log_div_log` — as
  `x → ∞`, `√(x * log x) → ∞` and `log √(x * log x) / log x → 1 / 2`.
* `TauCeti.Real.tendsto_sub_mul_log_mul` — if `f → ∞` and `f * g → c`, then
  `(f - a * log f) * g → c` for every real `a`.
* `TauCeti.Real.eventually_log_bounds_of_log_mul_log_add_log_le_log` — the scale separation
  `log Y * (log m + log Y) ≤ log U` eventually bounds `log m` by `δ * log U` and
  `max 1 D * log Y` by `log U`.
* `Real.isEquivalent_log_add_mul_log_log_add` — for real `a` and `b`,
  `log x + a * log (log x) + b ∼ log x` as `x → +∞`.
* `TauCeti.Real.isEquivalent_log_of_tendsto_div`,
  `TauCeti.Real.isEquivalent_log_log_of_tendsto_div`,
  `TauCeti.Real.tendsto_log_log_div_log_log_of_tendsto_div` — if `f / g` tends to a positive
  constant `c` and `g → ∞`, then `log f ∼ log g` and `log (log f) ∼ log (log g)`; consequently
  `TauCeti.Real.tendsto_mul_log_log_div_mul_log_log_of_tendsto_div` and
  `TauCeti.Real.tendsto_div_log_log_div_div_log_log_of_tendsto_div` show that the ratios of
  `f log (log f)` to `g log (log g)` and of `f / log (log f)` to `g / log (log g)` tend to `c`.
  For a variance `B n ∼ σ² n` these compare the scales of the law of the iterated logarithm
  at `B n` and at `n`.
* `Asymptotics.IsEquivalent.log_of_div_log`, `Asymptotics.IsEquivalent.of_div_log` — inversion of
  the scale `x / log x`: if `u → ∞` and `u / log u ∼ v`, then `log u ∼ log v` and
  `u ∼ v log v`.
-/

public section

open Asymptotics Filter Topology

namespace Real

/-- Every constant is negligible compared with the logarithm as the argument tends to
zero from the right. -/
theorem isLittleO_const_log_nhdsGT_zero {c : ℝ} :
    (fun _ : ℝ ↦ c) =o[𝓝[>] 0] Real.log :=
  isLittleO_const_left.2 (.inr (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))

/-- Near zero on the right, any nonzero multiple of the logarithm plus a constant
dominates the logarithm. -/
theorem isBigO_log_const_mul_log_add_const_nhdsGT_zero {r : ℝ} (hr : r ≠ 0) (c : ℝ) :
    Real.log =O[𝓝[>] 0] fun t ↦ r * Real.log t + c :=
  ((isBigO_refl _ _).const_mul_right hr).trans
    (isLittleO_const_log_nhdsGT_zero.const_mul_right hr).right_isBigO_add'

end Real

namespace TauCeti.Real

/-- Every positive real power dominates the logarithm at infinity. -/
theorem tendsto_rpow_div_log_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ x ^ r / Real.log x) atTop atTop := by
  have hsmall : Tendsto (fun x : ℝ ↦ Real.log x / x ^ r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hpos : Tendsto (fun x : ℝ ↦ Real.log x / x ^ r) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsmall <| by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) r)
  exact hpos.inv_tendsto_nhdsGT_zero.congr fun x ↦ inv_div _ _

/-- For `a < b` and every natural `k`, `x ^ a * log x ^ k = o(x ^ b)` as `x → +∞`. -/
theorem isLittleO_rpow_mul_log_pow_rpow_atTop {a b : ℝ} (hab : a < b) (k : ℕ) :
    (fun x : ℝ ↦ x ^ a * Real.log x ^ k) =o[atTop] fun x ↦ x ^ b := by
  have hlog : (fun x : ℝ ↦ Real.log x ^ k) =o[atTop] fun x ↦ x ^ (b - a) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.2 hab)
  refine ((isBigO_refl (fun x : ℝ ↦ x ^ a) atTop).mul_isLittleO hlog).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← Real.rpow_add hx, add_sub_cancel]

/-- `√x * log x ^ 2` is `o(x)` as `x → +∞`. -/
theorem isLittleO_sqrt_mul_log_sq :
    (fun x : ℝ ↦ Real.sqrt x * Real.log x ^ 2) =o[atTop] fun x : ℝ ↦ x := by
  simpa [Real.sqrt_eq_rpow] using
    isLittleO_rpow_mul_log_pow_rpow_atTop (show (1 / 2 : ℝ) < 1 by norm_num) 2

/-- As `x → ∞`, `log x / x` is of lower order than `log x ^ 2 / x`. -/
theorem isLittleO_log_div_log_sq_div :
    (fun x : ℝ ↦ Real.log x / x) =o[atTop] fun x ↦ Real.log x ^ 2 / x := by
  refine ((Real.isLittleO_const_log_atTop (c := 1)).mul_isBigO
    (isBigO_refl (fun x : ℝ ↦ Real.log x / x) atTop)).congr (fun x ↦ one_mul _) fun x ↦ ?_
  ring

/-- Every positive multiple of a positive power of `|x|` dominates `log |x|` at infinity. -/
theorem tendsto_const_mul_abs_rpow_div_log_abs_atTop {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ (c * |x| ^ r) / Real.log |x|)
      (Filter.comap (fun x : ℝ ↦ |x|) atTop) atTop := by
  have h := (tendsto_rpow_div_log_atTop hr).comp
    (Filter.tendsto_comap (f := fun x : ℝ ↦ |x|))
  have h' := h.const_mul_atTop hc
  convert h' using 1
  funext x
  simp only [Function.comp_apply]
  ring

/-- For any real constants `C` and `c` and any natural exponent `n`,
`C * (c * log x) ^ n` is eventually at most `x` as `x → +∞`. -/
theorem eventually_const_mul_log_pow_le (C c : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, C * (c * Real.log x) ^ n ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := n)).const_mul_left (C * c ^ n)
  filter_upwards [h.eventuallyLE, eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  calc
    C * (c * Real.log x) ^ n = (C * c ^ n) * Real.log x ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ ‖(C * c ^ n) * Real.log x ^ n‖ := le_abs_self _
    _ ≤ x := hx.trans_eq (Real.norm_of_nonneg hx₀)

/-- For every `n : ℕ`, `x / log x ^ n → +∞` as `x → +∞`. -/
theorem tendsto_div_log_pow_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x / Real.log x ^ n) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x ^ n / x) atTop (𝓝 0) :=
    Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
  have hpos : Tendsto (fun x : ℝ ↦ Real.log x ^ n / x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog <| by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (pow_pos (Real.log_pos hx) n) (zero_lt_one.trans hx)
  exact hpos.inv_tendsto_nhdsGT_zero.congr fun x ↦ inv_div _ _

/-- **The Chebyshev scale `x / log x` diverges.**  Equivalently, a constant is `o (x / log x)`. -/
theorem tendsto_div_log_atTop : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  simpa only [pow_one] using tendsto_div_log_pow_atTop 1

/-- The scale `√(x log x)` tends to infinity. -/
theorem tendsto_sqrt_mul_log_atTop : Tendsto (fun x : ℝ ↦ √(x * Real.log x)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)

/-- The logarithm of the scale `√(x log x)` is asymptotic to `log x / 2`. -/
theorem tendsto_log_sqrt_mul_log_div_log :
    Tendsto (fun x : ℝ ↦ Real.log √(x * Real.log x) / Real.log x) atTop (𝓝 (1 / 2)) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop).const_add 1 |>.div_const 2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hlog := Real.log_pos hx
  simp only [Function.comp_apply, id_eq]
  rw [Real.log_sqrt (by positivity), Real.log_mul (one_pos.trans hx).ne' hlog.ne']
  field_simp

/-- A constant is `o(x / log x ^ n)` as `x → ∞` for every `n : ℕ`. -/
theorem isLittleO_const_div_log_pow (c : ℝ) (n : ℕ) :
    (fun _ : ℝ ↦ c) =o[atTop] fun x : ℝ ↦ x / Real.log x ^ n :=
  isLittleO_const_left.mpr <| Or.inr <|
    (tendsto_abs_atTop_atTop.comp (tendsto_div_log_pow_atTop n)).congr fun _ ↦
      (Real.norm_eq_abs _).symm

/-- A constant is `o(x / log x)` as `x → ∞`, because that scale diverges. -/
theorem isLittleO_const_div_log (c : ℝ) :
    (fun _ : ℝ ↦ c) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
  simpa only [pow_one] using isLittleO_const_div_log_pow c 1

/-- Under the scale separation `log Y * (log m + log Y) ≤ log U`, eventually in `Y` and uniformly
in `m` and `U`, the base `m` is at most any fixed positive power `U ^ δ` on the logarithmic scale,
and `U` is at least any fixed power `Y ^ D` with `1 ≤ D` on the logarithmic scale. -/
theorem eventually_log_bounds_of_log_mul_log_add_log_le_log {δ : ℝ} (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (U : ℝ),
      Real.log Y * (Real.log m + Real.log Y) ≤ Real.log U →
      Real.log m ≤ δ * Real.log U ∧ max 1 D * Real.log Y ≤ Real.log U := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max δ⁻¹ (max 1 D))] with Y hY m U hU
  have hm₀ : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg _
  have hDY : max 1 D ≤ Real.log Y := (le_max_right ..).trans hY
  have hY₀ : 0 ≤ Real.log Y := zero_le_one.trans ((le_max_left ..).trans hDY)
  have hδY : δ⁻¹ ≤ Real.log Y := (le_max_left ..).trans hY
  constructor
  · have hsmall : δ⁻¹ * Real.log m ≤ Real.log U := calc
      _ ≤ Real.log Y * Real.log m := by gcongr
      _ ≤ Real.log Y * (Real.log m + Real.log Y) := by gcongr; linarith
      _ ≤ Real.log U := hU
    exact (inv_mul_le_iff₀ hδ).mp hsmall
  · calc
      _ ≤ Real.log Y * Real.log Y := by gcongr
      _ ≤ Real.log Y * (Real.log m + Real.log Y) := by gcongr; linarith
      _ ≤ Real.log U := hU

/-- If `f / g → c` with `c > 0` and `g → ∞`, then `log f` is asymptotically equivalent to
`log g`: the logarithm does not see a constant factor. -/
theorem isEquivalent_log_of_tendsto_div {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hfg : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) (hg : Tendsto g l atTop) :
    (fun x ↦ Real.log (f x)) ~[l] fun x ↦ Real.log (g x) := by
  have hcg : Tendsto (fun x ↦ c * g x) l atTop := hg.const_mul_atTop hc
  have hf : f ~[l] fun x ↦ c * g x := by
    rw [isEquivalent_iff_tendsto_one (hcg.eventually_ne_atTop 0)]
    have h := hfg.div_const c
    rw [div_self hc.ne'] at h
    refine h.congr fun x ↦ ?_
    simp only [Pi.div_apply, div_div, mul_comm (g x) c]
  refine (hf.log hcg).trans ?_
  have hc' : (fun _ ↦ Real.log c) =o[l] fun x ↦ Real.log (g x) :=
    Real.isLittleO_const_log_atTop.comp_tendsto hg
  refine (IsEquivalent.refl.add_isLittleO hc').congr_left ?_
  filter_upwards [hg.eventually_gt_atTop 0] with x hx
  simp only [Pi.add_apply, Real.log_mul hc.ne' hx.ne', add_comm]

/-- If `f / g → c` with `c > 0` and `g → ∞`, then `log (log f)` is asymptotically equivalent to
`log (log g)`: the iterated logarithm does not see a constant factor. -/
theorem isEquivalent_log_log_of_tendsto_div {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hfg : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) (hg : Tendsto g l atTop) :
    (fun x ↦ Real.log (Real.log (f x))) ~[l] fun x ↦ Real.log (Real.log (g x)) :=
  (isEquivalent_log_of_tendsto_div hc hfg hg).log (Real.tendsto_log_atTop.comp hg)

/-- If `f / g → c` with `c > 0` and `g → ∞`, then `log (log f) / log (log g) → 1`. -/
theorem tendsto_log_log_div_log_log_of_tendsto_div {α : Type*} {l : Filter α} {f g : α → ℝ}
    {c : ℝ} (hc : 0 < c) (hfg : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ Real.log (Real.log (f x)) / Real.log (Real.log (g x))) l (𝓝 1) :=
  (isEquivalent_iff_tendsto_one ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    hg)).eventually_ne_atTop 0)).1 (isEquivalent_log_log_of_tendsto_div hc hfg hg)

/-- If `f / g → c` with `c > 0` and `g → ∞`, then `f log (log f) / (g log (log g)) → c`. -/
theorem tendsto_mul_log_log_div_mul_log_log_of_tendsto_div {α : Type*} {l : Filter α}
    {f g : α → ℝ} {c : ℝ} (hc : 0 < c) (hfg : Tendsto (fun x ↦ f x / g x) l (𝓝 c))
    (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ f x * Real.log (Real.log (f x)) / (g x * Real.log (Real.log (g x)))) l
      (𝓝 c) := by
  simpa only [mul_one, mul_div_mul_comm] using
    hfg.mul (tendsto_log_log_div_log_log_of_tendsto_div hc hfg hg)

/-- If `f / g → c` with `c > 0` and `g → ∞`, then
`(f / log (log f)) / (g / log (log g)) → c`. -/
theorem tendsto_div_log_log_div_div_log_log_of_tendsto_div {α : Type*} {l : Filter α}
    {f g : α → ℝ} {c : ℝ} (hc : 0 < c) (hfg : Tendsto (fun x ↦ f x / g x) l (𝓝 c))
    (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ f x / Real.log (Real.log (f x)) / (g x / Real.log (Real.log (g x)))) l
      (𝓝 c) := by
  have h := hfg.div (tendsto_log_log_div_log_log_of_tendsto_div hc hfg hg) one_ne_zero
  rw [div_one] at h
  exact h.congr fun x ↦ div_div_div_comm ..

/-- A logarithmic shift of a factor that tends to infinity does not change the limit of a product:
if `f → ∞` and `f * g → c`, then `(f - a * log f) * g → c` for every real `a`. -/
theorem tendsto_sub_mul_log_mul {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hf : Tendsto f l atTop) (hfg : Tendsto (fun x ↦ f x * g x) l (𝓝 c)) (a : ℝ) :
    Tendsto (fun x ↦ (f x - a * Real.log (f x)) * g x) l (𝓝 c) := by
  have hlog : Tendsto (fun x ↦ Real.log (f x) / f x) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf
  have h := hfg.sub ((hlog.mul hfg).const_mul a)
  rw [zero_mul, mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually_ne_atTop 0] with x hx
  field_simp

end TauCeti.Real

namespace Real

/-- Eventually `(a log x + 1) ^ m < x`: powers of the logarithm grow more slowly than the
identity. -/
theorem eventually_mul_log_add_one_pow_lt (a : ℝ) (m : ℕ) :
    ∀ᶠ x : ℝ in atTop, (a * Real.log x + 1) ^ m < x := by
  filter_upwards [TauCeti.Real.eventually_const_mul_log_pow_le 2 (|a| + 1) m,
    eventually_ge_atTop (Real.exp 1), eventually_gt_atTop 0] with n h1 h2 h3
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le h3).2 h2
  have habs : |a * Real.log n + 1| ≤ (|a| + 1) * Real.log n := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_one, abs_of_nonneg (zero_le_one.trans hlog)]
    linarith
  calc (a * Real.log n + 1) ^ m ≤ |a * Real.log n + 1| ^ m := by
        rw [← abs_pow]
        exact le_abs_self _
    _ ≤ ((|a| + 1) * Real.log n) ^ m := pow_le_pow_left₀ (abs_nonneg _) habs m
    _ < 2 * ((|a| + 1) * Real.log n) ^ m := by
      linarith [pow_pos (by positivity : 0 < (|a| + 1) * Real.log n) m]
    _ ≤ n := h1

/-- For all real `a` and `b`, `log x + a * log (log x) + b` is asymptotically equivalent to `log x`
as `x → +∞`. -/
theorem isEquivalent_log_add_mul_log_log_add (a b : ℝ) :
    (fun x : ℝ ↦ Real.log x + a * Real.log (Real.log x) + b) ~[atTop] Real.log :=
  (IsEquivalent.refl.add_isLittleO ((Real.isLittleO_log_id_atTop.comp_tendsto
    Real.tendsto_log_atTop).const_mul_left a)).add_isLittleO Real.isLittleO_const_log_atTop

end Real

namespace Asymptotics.IsEquivalent

variable {α : Type*} {l : Filter α} {u v : α → ℝ}

/-- If `u → ∞` and `u / log u ∼ v`, then `log u ∼ log v`. -/
theorem log_of_div_log (hu : Tendsto u l atTop)
    (h : (fun x ↦ u x / Real.log (u x)) ~[l] v) :
    (fun x ↦ Real.log (u x)) ~[l] fun x ↦ Real.log (v x) := by
  have hlogu := Real.tendsto_log_atTop.comp hu
  have hv := h.tendsto_atTop (TauCeti.Real.tendsto_div_log_atTop.comp hu)
  refine IsEquivalent.trans ?_ (h.log hv)
  have hsub : (fun x ↦ Real.log (u x) - Real.log (Real.log (u x))) ~[l]
      fun x ↦ Real.log (u x) :=
    IsEquivalent.refl.sub_isLittleO (Real.isLittleO_log_id_atTop.comp_tendsto hlogu)
  refine (hsub.congr_left ?_).symm
  filter_upwards [hu.eventually_gt_atTop 1] with x hx
  rw [Real.log_div (by linarith) (Real.log_pos hx).ne']

/-- **Asymptotic inversion of `x / log x`.** If `u → ∞` and `u / log u ∼ v`, then
`u ∼ v log v`. -/
theorem of_div_log (hu : Tendsto u l atTop) (h : (fun x ↦ u x / Real.log (u x)) ~[l] v) :
    u ~[l] fun x ↦ v x * Real.log (v x) := by
  refine (h.mul (h.log_of_div_log hu)).congr_left ?_
  filter_upwards [hu.eventually_gt_atTop 1] with x hx
  exact div_mul_cancel₀ _ (Real.log_pos hx).ne'

end Asymptotics.IsEquivalent

open Real

namespace TauCeti

/-- If a long cutoff is at most `x * b`, a power lower bound for its
logarithm forces the upper exponent for `log b` to be positive. -/
theorem pos_of_log_mul_lower_and_log_upper {ε δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ x : ℕ in atTop, ∃ b : ℕ,
      (x : ℝ) ^ δ - 1 ≤ log ((x : ℝ) * b) ∧ log b ≤ (x : ℝ) ^ ε + 1) :
    0 < ε := by
  have hcast : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := hcast.eventually (eventually_mul_log_pow_le_rpow 2 1 hδ)
  obtain ⟨x, ⟨b, h₁, h₂⟩, hx, hp, hs⟩ := (h.and ((hcast.eventually (eventually_ge_atTop 1)).and
    (((tendsto_rpow_atTop hδ).comp hcast).eventually (eventually_gt_atTop 6) |>.and hsmall))).exists
  have hx₀ := zero_lt_one.trans_le hx
  simp only [Function.comp_apply] at hp
  rw [pow_one] at hs
  have hb : (b : ℝ) ≠ 0 := by
    intro he
    rw [he, mul_zero, log_zero] at h₁
    linarith
  rw [log_mul hx₀.ne' hb] at h₁
  by_contra! he
  linarith [rpow_le_one_of_one_le_of_nonpos hx he]

end TauCeti
