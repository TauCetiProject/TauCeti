/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Basic facts about the real logarithm

* `Real.log_div_pos`: for `0 < r < c` the logarithm `log (c / r)` is positive.
* `Real.coe_toNNReal_log_one_add`: for `0 ≤ r` the logarithm `log (1 + r)` is nonnegative, so
  `((log (1 + r)).toNNReal : ℝ) = log (1 + r)`.
* `Real.abs_log_sub_log_le_log`: two positive reals within a factor `c` of each other have
  logarithms within `log c`.
* `Real.abs_log_sub_log_le_log_of_mem_Icc` bounds the difference of logarithms on `[c, M]`
  by `log (M / c)` for positive `c`.
* `Real.log_natCast_floor_le_log`: `log ⌊x⌋₊ ≤ log x` for `x ≥ 1`.
* `Real.log_natCast_le_log_natCast`: `log` is monotone on the natural numbers, including at `0`.
* `Real.log_prod_natCast_le_card_mul_log`: `log (∏ i ∈ s, f i) ≤ #s * log N` for natural numbers
  `f i ≤ N`.
* `Real.log_one_add_mul_le` and `Real.log_one_add_mul_add_le`: `log (1 + a b)` and
  `log (1 + a b' + c)` are bounded above by `log (1 + a) + log b` and
  `log (1 + a) + log (b + c)`, for nonnegative `a`, `b'`, `c`, `b ≥ 1` and `b' + 1 ≤ b`.
* `Real.mul_log_div`: `x log (x / y) = x log x - x log y` for `y ≠ 0`, including `x = 0`.
* `NNReal.log_units_mul`: the logarithm of a product of units of `ℝ≥0` is the sum of the
  logarithms.
* `TauCeti.nnrealLogUnitsHom`: the logarithm as a continuous homomorphism from the units of `ℝ≥0`
  to the additive group of a topological `ℝ`-algebra, for example `ℝ` or `ℂ`, with trivial kernel
  (`TauCeti.nnrealLogUnitsHom_eq_one_iff`).
* `TauCeti.one_le_mul_abs_log_div_of_le_abs_sub`: a lower bound on `|log (x / y)|` when
  positive `x` and `y` are separated by at least `d > 0`.
* `Real.inv_natCast_add_one_le_abs_log_sub_log`: a lower bound on spacing between logarithms
  of distinct positive integers.
* `Real.log_sub_log_le_sub_div` and `Real.log_sub_log_lt_sub_div`: the tangent-line bound
  `log y - log x ≤ (y - x) / x` for positive `x`, `y`, strict for `y ≠ x`.
* `Real.mul_log_sub_log_nonneg`: if `0 < a`, `0 < b`, and `0 ≤ c * (b - a)`, then
  `0 ≤ c * (log b - log a)`.
* `Real.eq_of_sub_mul_log_sub_log_eq_zero`: for positive `a` and `b`, the product
  `(a - b) * (log a - log b)` vanishes only for `a = b`.
* `Real.exists_pos_forall_eq_zero_of_continuousOn_log`: a closed set of nonnegative reals on which
  `Real.log` is continuous has no points in some interval `(0, ε)`.

## Upper boundedness of `Real.log` on bounded and compact sets

Although `Real.log` is discontinuous at `0`, Lean's conventions `Real.log 0 = 0` and
`Real.log (-x) = Real.log x` (`Real.log_abs`), combined with `Real.log_le_self`, ensure
`Real.log y ≤ |y|` for every `y : ℝ`. Consequently, `Real.log '' s` is bounded above for every
bounded subset `s : Set ℝ`, and `(fun x ↦ Real.log (f x)) '' s` is bounded above whenever `f` is a
continuous real-valued function on a compact set `s` (even if `f` vanishes or changes sign on `s`).

Two positive reals within a factor `c` of each other have logarithms within `log c`
(`Real.abs_log_sub_log_le_log`).
-/

public section

namespace Real

/-- For `0 < r < c` the logarithm `log (c / r)` is positive. -/
theorem log_div_pos {c r : ℝ} (h0 : 0 < r) (hr : r < c) : 0 < log (c / r) :=
  log_pos ((one_lt_div h0).2 hr)

/-- `log ⌊x⌋₊ ≤ log x` for `x ≥ 1`. -/
theorem log_natCast_floor_le_log {x : ℝ} (hx : 1 ≤ x) : log ⌊x⌋₊ ≤ log x :=
  log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)) (Nat.floor_le (zero_le_one.trans hx))

/-- `log m ≤ log n` for natural numbers `m ≤ n`, including `m = 0`, where `log 0 = 0`. -/
theorem log_natCast_le_log_natCast {m n : ℕ} (h : m ≤ n) : log m ≤ log n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using log_natCast_nonneg n
  · exact log_le_log (Nat.cast_pos.2 hm) (Nat.cast_le.2 h)

/-- For natural numbers `f i ≤ N` indexed by a finset `s`, the logarithm of their product is at
most `#s * log N`, including when some factor is zero. -/
theorem log_prod_natCast_le_card_mul_log {ι : Type*} {s : Finset ι} {f : ι → ℕ} {N : ℕ}
    (h : ∀ i ∈ s, f i ≤ N) : log (∏ i ∈ s, (f i : ℝ)) ≤ s.card * log N := by
  have h' := log_natCast_le_log_natCast (Finset.prod_le_pow_card s f N h)
  rwa [Nat.cast_prod, Nat.cast_pow, log_pow] at h'

/-- `x log (x / y) = x log x - x log y` for `y ≠ 0`, including `x = 0` (where both sides vanish
by `Real.log_zero`). -/
theorem mul_log_div (x : ℝ) {y : ℝ} (hy : y ≠ 0) : x * log (x / y) = x * log x - x * log y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx hy, mul_sub]

/-- `log (1 + a b) ≤ log (1 + a) + log b` for `a ≥ 0` and `b ≥ 1`. -/
theorem log_one_add_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    log (1 + a * b) ≤ log (1 + a) + log b := by
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by nlinarith)

/-- `log (1 + a b' + c) ≤ log (1 + a) + log (b + c)` for `a, b', c ≥ 0` and `b' + 1 ≤ b`. -/
theorem log_one_add_mul_add_le {a b b' c : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b') (hc : 0 ≤ c)
    (hb : b' + 1 ≤ b) : log (1 + a * b' + c) ≤ log (1 + a) + log (b + c) := by
  rw [← log_mul (by positivity) (by linarith)]
  exact log_le_log (by positivity) (by nlinarith)

/-- The logarithmic time `log (1 + r)` of a nonnegative `r` is nonnegative, so it survives the
round trip through `ℝ≥0`. -/
theorem coe_toNNReal_log_one_add {r : ℝ} (hr : 0 ≤ r) :
    ((log (1 + r)).toNNReal : ℝ) = log (1 + r) :=
  coe_toNNReal _ (log_nonneg (by linarith))

/-- Sign transfer through `Real.log`: if `0 < a`, `0 < b`, and `0 ≤ c * (b - a)`, then
`0 ≤ c * (log b - log a)`. -/
theorem mul_log_sub_log_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c * (b - a)) :
    0 ≤ c * (log b - log a) := by
  rw [mul_nonneg_iff] at hc ⊢
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, sub_nonneg.mpr ((log_le_log_iff ha hb).mpr (sub_nonneg.mp h2))⟩
  · exact Or.inr ⟨h1, sub_nonpos.mpr ((log_le_log_iff hb ha).mpr (sub_nonpos.mp h2))⟩

/-- For positive `a` and `b`, the product `(a - b) * (log a - log b)` vanishes only for `a = b`. -/
theorem eq_of_sub_mul_log_sub_log_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a - b) * (log a - log b) = 0) : a = b := by
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exact log_injOn_pos ha hb (by linarith)

/-- The tangent-line bound for `log` at a positive `x`: `log y - log x ≤ (y - x) / x` for
positive `y`. -/
theorem log_sub_log_le_sub_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y - x) / x := by
  rw [← log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
  exact log_le_sub_one_of_pos (div_pos hy hx)

/-- The strict tangent-line bound for `log` at a positive `x`: `log y - log x < (y - x) / x` for
positive `y ≠ x`. -/
theorem log_sub_log_lt_sub_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y ≠ x) :
    log y - log x < (y - x) / x := by
  rw [← log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
  exact log_lt_sub_one_of_pos (div_pos hy hx) (by rwa [Ne, div_eq_one_iff_eq hx.ne'])

/-- A closed set of nonnegative reals on which `Real.log` is continuous has no points in some
interval `(0, ε)`: near `0` the logarithm tends to `-∞`, while `Real.log 0 = 0`. -/
theorem exists_pos_forall_eq_zero_of_continuousOn_log {U : Set ℝ} (hU : ∀ x ∈ U, 0 ≤ x)
    (hc : IsClosed U) (hlog : ContinuousOn log U) : ∃ ε > 0, ∀ x ∈ U, x < ε → x = 0 := by
  by_cases h0 : (0 : ℝ) ∈ U
  · have h := hlog 0 h0
    rw [ContinuousWithinAt, log_zero] at h
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1 (h (Ioo_mem_nhds neg_one_lt_zero one_pos))
    refine ⟨min δ (exp (-1)), lt_min hδ (exp_pos _), fun x hx hxε ↦ ?_⟩
    by_contra hx0
    have hxpos : 0 < x := (hU x hx).lt_of_ne' hx0
    have h1 := (hδU ⟨by simpa [abs_of_pos hxpos] using hxε.trans_le (min_le_left _ _), hx⟩).1
    have h2 := log_lt_log hxpos (hxε.trans_le (min_le_right _ _))
    rw [log_exp] at h2
    linarith
  · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hc.isOpen_compl 0 h0
    refine ⟨ε, hε, fun x hx hxε ↦ absurd hx (hεU ?_)⟩
    rwa [Metric.mem_ball, dist_eq, sub_zero, abs_of_nonneg (hU x hx)]

end Real

open scoped NNReal in
/-- The logarithm of a product of units of `ℝ≥0` is the sum of the logarithms. -/
theorem NNReal.log_units_mul (u v : ℝ≥0ˣ) :
    Real.log ((u * v : ℝ≥0ˣ) : ℝ≥0) = Real.log (u : ℝ≥0) + Real.log (v : ℝ≥0) := by
  rw [Units.val_mul, NNReal.coe_mul, Real.log_mul (by simp) (by simp)]

namespace TauCeti

open Real

open scoped NNReal in
/-- **The logarithm as a continuous homomorphism** `ℝ≥0ˣ → E`, from the multiplicative group of
positive real numbers to the additive group of a topological `ℝ`-algebra `E`, for example `ℝ` or
`ℂ`. -/
noncomputable def nnrealLogUnitsHom (E : Type*) [Semiring E] [Algebra ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] : ℝ≥0ˣ →ₜ* Multiplicative E where
  toFun u := .ofAdd (algebraMap ℝ E (Real.log (u : ℝ≥0)))
  map_one' := by simp
  map_mul' u v := by rw [NNReal.log_units_mul, map_add, ofAdd_add]
  continuous_toFun := continuous_ofAdd.comp <| (continuous_algebraMap ℝ E).comp <|
    (NNReal.continuous_coe.comp Units.continuous_val).log fun u ↦ by simp

open scoped NNReal in
@[simp]
theorem nnrealLogUnitsHom_apply {E : Type*} [Semiring E] [Algebra ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] (u : ℝ≥0ˣ) :
    nnrealLogUnitsHom E u = .ofAdd (algebraMap ℝ E (Real.log (u : ℝ≥0))) :=
  (rfl)

open scoped NNReal in
/-- The logarithm of a unit of `ℝ≥0` vanishes only at `1`. -/
theorem nnrealLogUnitsHom_eq_one_iff {E : Type*} [Semiring E] [Nontrivial E] [Algebra ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {u : ℝ≥0ˣ} :
    nnrealLogUnitsHom E u = 1 ↔ u = 1 := by
  rw [nnrealLogUnitsHom_apply, ofAdd_eq_one, map_eq_zero, Real.log_eq_zero,
    or_iff_right (by simp),
    or_iff_left (by linarith [NNReal.coe_nonneg (u : ℝ≥0)]), NNReal.coe_eq_one, Units.val_eq_one]

/-- If positive `x` and `y` differ by at least `d > 0`, then `|log (x / y)|` is at least
`1 / (1 + y / d)`. -/
theorem one_le_mul_abs_log_div_of_le_abs_sub {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (hxy : d ≤ |x - y|) : 1 ≤ (1 + y / d) * |log (x / y)| := by
  have hratio := div_pos hx hy
  have hcoeff : 0 ≤ 1 + y / d := by positivity
  have hmul : (1 + y / d) * (d / (y + d)) = 1 := by
    field_simp
    ring
  refine hmul.ge.trans (mul_le_mul_of_nonneg_left ?_ hcoeff)
  rcases le_or_gt x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hxy
    rw [abs_of_nonpos (log_nonpos hratio.le ((div_le_one hy).2 h))]
    calc
      d / (y + d) ≤ d / y := div_le_div_of_nonneg_left hd.le hy (by linarith)
      _ ≤ -log (x / y) := by
        have hlog := log_le_sub_one_of_pos hratio
        rw [div_le_iff₀ hy]
        nlinarith [mul_le_mul_of_nonneg_right hlog hy.le, div_mul_cancel₀ x hy.ne']
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at hxy
    rw [abs_of_nonneg (log_nonneg ((one_le_div hy).2 h.le))]
    have hlog := one_sub_inv_le_log_of_pos hratio
    rw [inv_div] at hlog
    refine le_trans ?_ hlog
    rw [le_sub_comm, sub_div' (by positivity : (y + d) ≠ 0), one_mul, add_sub_cancel_right]
    exact div_le_div_of_nonneg_left hy.le (by positivity) (by linarith)

end TauCeti

namespace Real

/-- The distance from `log n` to the logarithm of any other positive integer is at least
`1 / (n + 1)`, independent of the other index. -/
theorem inv_natCast_add_one_le_abs_log_sub_log {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hne : m ≠ n) : ((n : ℝ) + 1)⁻¹ ≤ |log m - log n| := by
  have hm₀ := Nat.cast_pos (α := ℝ).2 hm
  have hn₀ := Nat.cast_pos (α := ℝ).2 hn
  have hdist : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      exact (by linarith : 1 ≤ -((m : ℝ) - n)).trans (neg_le_abs _)
    · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      exact (by linarith : 1 ≤ (m : ℝ) - n).trans (le_abs_self _)
  have h := TauCeti.one_le_mul_abs_log_div_of_le_abs_sub hm₀ hn₀ one_pos hdist
  rw [log_div hm₀.ne' hn₀.ne', div_one, add_comm 1] at h
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using h

end Real

/-- For any bounded subset `s : Set ℝ`, the image `Real.log '' s` is bounded above (using
`Real.log y = Real.log |y| ≤ |y|` across nonpositive values). -/
theorem Bornology.IsBounded.bddAbove_image_log {s : Set ℝ} (hs : Bornology.IsBounded s) :
    BddAbove (Real.log '' s) := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  refine ⟨C, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← Real.log_abs]
  exact (Real.log_le_self (abs_nonneg y)).trans (Real.norm_eq_abs y ▸ hC y hy)

/-- If `f : X → ℝ` is continuous on a compact set `s`, the image `(fun x ↦ Real.log (f x)) '' s` is
bounded above, including across zeros and negative values of `f` on `s`. -/
theorem IsCompact.bddAbove_image_log {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    (hs : IsCompact s) (hf : ContinuousOn f s) :
    BddAbove ((fun x ↦ Real.log (f x)) '' s) :=
  Set.image_image Real.log f s ▸ (hs.image_of_continuousOn hf).isBounded.bddAbove_image_log

example : BddAbove ((fun x : ℝ ↦ Real.log x) '' Set.Icc (-1) 1) :=
  isCompact_Icc.bddAbove_image_log continuousOn_id

/-- Two positive reals within a factor `c` of each other, `x ≤ c y` and `y ≤ c x`, have
logarithms within `log c`: `|log x - log y| ≤ log c`. -/
theorem Real.abs_log_sub_log_le_log {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ c * y)
    (hyx : y ≤ c * x) : |Real.log x - Real.log y| ≤ Real.log c := by
  have hc : 0 < c := pos_of_mul_pos_left (hx.trans_le hxy) hy.le
  have hup : Real.log x ≤ Real.log c + Real.log y := by
    rw [← Real.log_mul hc.ne' hy.ne']
    exact Real.log_le_log hx hxy
  have hlo : Real.log y ≤ Real.log c + Real.log x := by
    rw [← Real.log_mul hc.ne' hx.ne']
    exact Real.log_le_log hy hyx
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Two numbers in a positive interval have logarithms at most the log of the endpoint
ratio apart. -/
theorem Real.abs_log_sub_log_le_log_of_mem_Icc {p q c M : ℝ} (hc : 0 < c)
    (hp : p ∈ Set.Icc c M) (hq : q ∈ Set.Icc c M) :
    |Real.log p - Real.log q| ≤ Real.log (M / c) := by
  have h {x y : ℝ} (hx : x ∈ Set.Icc c M) (hy : y ∈ Set.Icc c M) : x ≤ M / c * y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul hx.2 hy.1 hc.le (hc.le.trans (hx.1.trans hx.2))
  exact Real.abs_log_sub_log_le_log (hc.trans_le hp.1) (hc.trans_le hq.1) (h hp hq) (h hq hp)
