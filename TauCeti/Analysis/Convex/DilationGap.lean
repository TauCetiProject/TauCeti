/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Convex.Monotone

/-!
# Dilation gaps of functions on `(0, ∞)`

For `ψ : ℝ → ℝ` and a dilation factor `s > 1`, the ratio `ψ (s * t) / ψ t` measures how much `ψ`
grows when its argument is multiplied by `s`. If `ψ` is positive and concave on `(0, ∞)`, as the
gauges defining Marcinkiewicz spaces are, this ratio lies in `[1, s]`. The function `ψ` has a
*lower dilation gap* along a filter `l` (`TauCeti.HasLowerDilationGap ψ l`) when some dilation
`s > 1` raises `ψ` by a fixed factor `c > 1` at `l`-eventually all arguments:
`c * ψ t ≤ ψ (s * t)`. The three filters of interest are

* `𝓟 (Ioi 0)`: a *uniform lower gap*, `c * ψ t ≤ ψ (s * t)` for every `t > 0`;
* `𝓝[>] 0`: a *gap at zero*;
* `atTop`: a *gap at infinity*.

For `ψ` positive and concave on `(0, ∞)` and a nontrivial filter `l` of positive arguments, a lower
dilation gap along `l` is the condition
`1 < liminf_{t → l} ψ (s * t) / ψ t` for some `s > 1`
(`TauCeti.hasLowerDilationGap_iff_exists_one_lt_liminf`); along `𝓟 (Ioi 0)` the lower limit is
the infimum over `t > 0`.

For `ψ` concave and nonnegative on `(0, ∞)`, a gap for one dilation factor gives a gap for every
dilation factor `s' > 1`: for `s' < s`, concavity between `t` and `s * t` gives
`ψ (s' * t) - ψ t ≥ (s' - 1) / (s - 1) * (ψ (s * t) - ψ t)`, and for `s' ≥ s` monotonicity
suffices. A uniform lower gap holds exactly when both endpoint gaps hold: on a compact range of
arguments, concavity compares the increment `ψ (2 * t) - ψ t` with the increment at the far end of
the range, where the gap at infinity applies.

For `ψ` nondecreasing and nonnegative on `(0, ∞)`, a uniform lower gap is equivalent to a
power-type bound `ψ (r * t) ≤ C * r ^ α * ψ t` for `0 < r ≤ 1` and `t > 0`, with some `C > 0`
and `0 < α < 1`, and to a bound of the integral `∫_{(0, t]} ψ u / u du` by a multiple of `ψ t`.
Explicitly, if `c * ψ t ≤ ψ (s * t)` for all `t > 0` then
`∫_{(0, t]} ψ u / u du ≤ (s - 1) * c / (c - 1) * ψ t`, by comparing the integral with a geometric
series over the intervals `(t / s ^ (k + 1), t / s ^ k]`. The integral is the lower Lebesgue
integral of `ENNReal.ofReal (ψ u / u)`. Iterating the gap gives
`ψ (t / s ^ k) ≤ c⁻¹ ^ k * ψ t` (`TauCeti.apply_div_pow_le_inv_pow_mul`), which bounds
the integrand on each of these intervals.

## Main results

* `TauCeti.HasLowerDilationGap`: a lower dilation gap along a filter, unfolded by
  `TauCeti.hasLowerDilationGap_iff`.
* `TauCeti.hasLowerDilationGap_iff_forall`: a gap for one dilation factor gives a gap for every
  dilation factor.
* `TauCeti.hasLowerDilationGap_iff_exists_one_lt_liminf`: the gap as a lower limit.
* `TauCeti.hasLowerDilationGap_principal_Ioi_iff`: a uniform lower gap is a gap at zero together
  with a gap at infinity.
* `TauCeti.HasLowerDilationGap.exists_hasLowerDilationGap_principal_Ioi_le_one_add_mul`:
  a nonnegative concave gauge with a lower gap at zero admits a majorant with a uniform
  lower gap and relative error at most `ε` on `(0, b]`.
* `TauCeti.hasLowerDilationGap_principal_Ioi_iff_exists_rpow`: the power-type bound, with its two
  directions `TauCeti.HasLowerDilationGap.exists_apply_mul_le_mul_rpow` and
  `TauCeti.hasLowerDilationGap_of_apply_mul_le_mul_rpow`.
* `TauCeti.setLIntegral_Ioc_ofReal_div_le`: the integral bound under a uniform lower gap, and
  `TauCeti.hasLowerDilationGap_principal_Ioi_iff_exists_setLIntegral_le`, its converse.
* `TauCeti.hasLowerDilationGap_rpow`, `TauCeti.not_hasLowerDilationGap_const`: power functions
  have a uniform lower gap and positive constants have no gap.
* `TauCeti.apply_pos_of_not_hasLowerDilationGap`: a nonnegative concave function without a
  uniform lower gap is positive on `(0, ∞)`.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Lemmas 3.29, 3.30, 3.32 and 5.4.
* B. de Pagter and F. A. Sukochev, *The Grothendieck property in Marcinkiewicz spaces*,
  arXiv:1912.01162, §5.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ψ : ℝ → ℝ} {l l' : Filter ℝ}

/-- `ψ` has a *lower dilation gap* along the filter `l` when some dilation factor `s > 1` raises
`ψ` by a factor `c > 1`: `c * ψ t ≤ ψ (s * t)` for `l`-eventually all `t`. Along `𝓟 (Ioi 0)` this
is a uniform lower gap, along `𝓝[>] 0` a gap at zero and along `atTop` a gap at infinity. -/
def HasLowerDilationGap (ψ : ℝ → ℝ) (l : Filter ℝ) : Prop :=
  ∃ s > 1, ∃ c > 1, ∀ᶠ t in l, c * ψ t ≤ ψ (s * t)

/-- Unfolding a lower dilation gap along any filter `l`. -/
theorem hasLowerDilationGap_iff :
    HasLowerDilationGap ψ l ↔ ∃ s > 1, ∃ c > 1, ∀ᶠ t in l, c * ψ t ≤ ψ (s * t) :=
  Iff.rfl

/-- Along a principal filter `𝓟 S`, a lower dilation gap is a single inequality
`c * ψ t ≤ ψ (s * t)` holding at every `t ∈ S`. -/
theorem hasLowerDilationGap_principal_iff {S : Set ℝ} :
    HasLowerDilationGap ψ (𝓟 S) ↔ ∃ s > 1, ∃ c > 1, ∀ t ∈ S, c * ψ t ≤ ψ (s * t) := by
  simp only [hasLowerDilationGap_iff, eventually_principal]

/-- Along a principal filter `𝓟 S`, `ψ` has no lower dilation gap exactly when for all `s > 1` and
`c > 1` some `t ∈ S` has `ψ (s * t) < c * ψ t`. -/
theorem not_hasLowerDilationGap_principal_iff {S : Set ℝ} :
    ¬HasLowerDilationGap ψ (𝓟 S) ↔ ∀ s > 1, ∀ c > 1, ∃ t ∈ S, ψ (s * t) < c * ψ t := by
  simp only [hasLowerDilationGap_principal_iff, not_exists, not_and, not_forall, not_le,
    exists_prop]

/-- A lower dilation gap along `l` is also one along every finer filter `l' ≤ l`. -/
theorem HasLowerDilationGap.mono (h : HasLowerDilationGap ψ l) (hl : l' ≤ l) :
    HasLowerDilationGap ψ l' := by
  obtain ⟨s, hs, c, hc, h⟩ := hasLowerDilationGap_iff.1 h
  exact hasLowerDilationGap_iff.2 ⟨s, hs, c, hc, h.filter_mono hl⟩

/-- For `ψ` concave and nonnegative on `(0, ∞)`, a lower dilation gap along a filter of positive
arguments holds for every dilation factor `s' > 1`, with a constant depending on `s'`. -/
theorem HasLowerDilationGap.exists_mul_le (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) (h : HasLowerDilationGap ψ l) (hl : ∀ᶠ t in l, 0 < t)
    {s' : ℝ} (hs' : 1 < s') : ∃ c > 1, ∀ᶠ t in l, c * ψ t ≤ ψ (s' * t) := by
  obtain ⟨s, hs, c, hc, h⟩ := hasLowerDilationGap_iff.1 h
  rcases le_or_gt s s' with hss' | hs's
  · refine ⟨c, hc, (h.and hl).mono fun t ⟨ht, ht₀⟩ ↦ ht.trans ?_⟩
    exact hψ.monotoneOn_Ioi_of_nonneg hψ₀ (mem_Ioi.2 (mul_pos (by linarith) ht₀))
      (mem_Ioi.2 (mul_pos (by linarith) ht₀)) (mul_le_mul_of_nonneg_right hss' ht₀.le)
  · have ha : 0 < (s' - 1) / (s - 1) := div_pos (by linarith) (by linarith)
    refine ⟨1 + (s' - 1) / (s - 1) * (c - 1), by nlinarith, (h.and hl).mono fun t ⟨ht, ht₀⟩ ↦ ?_⟩
    -- The secant slope of `ψ` from `t` decreases from `s' * t` to `s * t`.
    have hs't : t < s' * t := lt_mul_of_one_lt_left ht₀ hs'
    have hst : s' * t < s * t := mul_lt_mul_of_pos_right hs's ht₀
    have hslope := hψ.slope_anti (mem_Ioi.2 ht₀) ⟨mem_Ioi.2 (ht₀.trans hs't), hs't.ne'⟩
      ⟨mem_Ioi.2 (ht₀.trans (hs't.trans hst)), (hs't.trans hst).ne'⟩ hst.le
    rw [slope_def_field, slope_def_field, div_le_div_iff₀ (sub_pos.2 (hs't.trans hst))
      (sub_pos.2 hs't)] at hslope
    -- `hslope` is `(s' - 1) * (ψ (s * t) - ψ t) ≤ (s - 1) * (ψ (s' * t) - ψ t)`, times `t`.
    have hconc : (s' - 1) / (s - 1) * (ψ (s * t) - ψ t) ≤ ψ (s' * t) - ψ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have : (s' - 1) / (s - 1) * ((c - 1) * ψ t) ≤ (s' - 1) / (s - 1) * (ψ (s * t) - ψ t) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht]) ha.le
    linarith

/-- For `ψ` concave and nonnegative on `(0, ∞)`, a lower dilation gap along a filter of positive
arguments for one dilation factor is the same as a gap for every dilation factor `s > 1`. -/
theorem hasLowerDilationGap_iff_forall (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) (hl : ∀ᶠ t in l, 0 < t) :
    HasLowerDilationGap ψ l ↔ ∀ s > 1, ∃ c > 1, ∀ᶠ t in l, c * ψ t ≤ ψ (s * t) :=
  ⟨fun h _ hs ↦ h.exists_mul_le hψ hψ₀ hl hs,
    fun h ↦ hasLowerDilationGap_iff.2 ⟨2, one_lt_two, h 2 one_lt_two⟩⟩

/-- For `ψ` positive and concave on `(0, ∞)` and a nontrivial filter `l` of positive arguments,
`ψ` has a lower dilation gap along `l` exactly when `liminf_{t → l} ψ (s * t) / ψ t > 1` for some
`s > 1`. -/
theorem hasLowerDilationGap_iff_exists_one_lt_liminf (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 < ψ t) (hl : ∀ᶠ t in l, 0 < t) [l.NeBot] :
    HasLowerDilationGap ψ l ↔ ∃ s > 1, 1 < liminf (fun t ↦ ψ (s * t) / ψ t) l := by
  constructor
  · intro h
    obtain ⟨s, hs, c, hc, h⟩ := hasLowerDilationGap_iff.1 h
    refine ⟨s, hs, hc.trans_le (le_liminf_of_le ?_ ((h.and hl).mono fun t ⟨ht, ht₀⟩ ↦ ?_))⟩
    · refine isCoboundedUnder_ge_of_eventually_le l (x := s) (hl.mono fun t ht₀ ↦ ?_)
      rw [div_le_iff₀ (hψ₀ t ht₀)]
      exact hψ.apply_mul_le_mul_apply (fun t ht ↦ (hψ₀ t ht).le) hs.le ht₀
    · exact (le_div_iff₀ (hψ₀ t ht₀)).2 ht
  · rintro ⟨s, hs, hlim⟩
    obtain ⟨c, hc, hcl⟩ := exists_between hlim
    have hbdd : IsBoundedUnder (· ≥ ·) l (fun t ↦ ψ (s * t) / ψ t) :=
      isBoundedUnder_of_eventually_ge (a := 0) (hl.mono fun t ht₀ ↦
        div_nonneg (hψ₀ _ (mul_pos (by linarith) ht₀)).le (hψ₀ t ht₀).le)
    refine hasLowerDilationGap_iff.2
      ⟨s, hs, c, hc, ((eventually_lt_of_lt_liminf hcl hbdd).and hl).mono fun t ⟨ht, ht₀⟩ ↦ ?_⟩
    exact ((lt_div_iff₀ (hψ₀ t ht₀)).1 ht).le

/-- For `ψ` concave and nonnegative on `(0, ∞)`, a uniform lower gap is a gap at zero together
with a gap at infinity. -/
theorem hasLowerDilationGap_principal_Ioi_iff (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) :
    HasLowerDilationGap ψ (𝓟 (Ioi 0)) ↔
      HasLowerDilationGap ψ (𝓝[>] 0) ∧ HasLowerDilationGap ψ atTop := by
  refine ⟨fun h ↦ ⟨h.mono inf_le_right, h.mono (le_principal_iff.2 (Ioi_mem_atTop 0))⟩, ?_⟩
  rintro ⟨h₀, h₁⟩
  obtain ⟨c₀, hc₀, h₀⟩ := h₀.exists_mul_le hψ hψ₀ self_mem_nhdsWithin one_lt_two
  obtain ⟨c₁, hc₁, h₁⟩ := h₁.exists_mul_le hψ hψ₀ (eventually_gt_atTop 0) one_lt_two
  obtain ⟨ε, hε, hε₀⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h₀
  obtain ⟨B, hB⟩ := eventually_atTop.1 h₁
  rw [mem_Ioi] at hε
  set T := max B ε
  have hT : 0 < T := hε.trans_le (le_max_right _ _)
  -- Below `ε` the gap at zero applies, above `T` the gap at infinity, and on `[ε, T]` the
  -- increment of `ψ` over `[t, 2 * t]` is compared with its increment over `[T, 2 * T]`.
  refine ⟨2, one_lt_two, min (min c₀ c₁) (1 + ε / T * (c₁ - 1)),
    lt_min (lt_min hc₀ hc₁) (by have := div_pos hε hT; nlinarith), ?_⟩
  rw [eventually_principal]
  intro t ht
  rw [mem_Ioi] at ht
  have hψt := hψ₀ t ht
  rcases lt_or_ge t ε with htε | hεt
  · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hψt).trans
      (hε₀ ⟨ht, htε⟩)
  rcases lt_or_ge T t with hTt | htT
  · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hψt).trans
      (hB t ((le_max_left _ _).trans hTt.le))
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hψt).trans ?_
  have hincr := hψ.mul_sub_le_mul_sub one_le_two ht htT
  have hgapT : (c₁ - 1) * ψ T ≤ ψ (2 * T) - ψ T := by
    have := hB T (le_max_left _ _); linarith
  have hψtT : ψ t ≤ ψ T := hψ.monotoneOn_Ioi_of_nonneg hψ₀ (mem_Ioi.2 ht) (mem_Ioi.2 hT) htT
  have h₁ : ε * ((c₁ - 1) * ψ t) ≤ T * (ψ (2 * t) - ψ t) := by
    calc ε * ((c₁ - 1) * ψ t) ≤ t * ((c₁ - 1) * ψ T) := by
          gcongr
      _ ≤ t * (ψ (2 * T) - ψ T) := by gcongr
      _ ≤ T * (ψ (2 * t) - ψ t) := hincr
  have h₂ : ε / T * (c₁ - 1) * ψ t ≤ ψ (2 * t) - ψ t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hT]
    linarith
  linarith

/-- Iterating a dilation gap: if `c * ψ u ≤ ψ (s * u)` for all `u > 0`, then
`ψ (t / s ^ k) ≤ c⁻¹ ^ k * ψ t`. -/
theorem apply_div_pow_le_inv_pow_mul {s c t : ℝ} (hs : 0 < s) (hc : 0 < c)
    (h : ∀ u, 0 < u → c * ψ u ≤ ψ (s * u)) (ht : 0 < t) (k : ℕ) :
    ψ (t / s ^ k) ≤ c⁻¹ ^ k * ψ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := h (t / s ^ (k + 1)) (by positivity)
    rw [show s * (t / s ^ (k + 1)) = t / s ^ k by field_simp; ring] at hk
    rw [pow_succ c⁻¹ k, mul_comm (c⁻¹ ^ k), mul_assoc, le_inv_mul_iff₀ hc]
    exact hk.trans ih

/-- **The gauge integral under a uniform lower gap.** If `ψ` is nondecreasing and nonnegative on
`(0, ∞)` and `c * ψ t ≤ ψ (s * t)` for all `t > 0`, with `s > 1` and `c > 1`, then
`∫_{(0, t]} ψ u / u du ≤ (s - 1) * c / (c - 1) * ψ t`. -/
theorem setLIntegral_Ioc_ofReal_div_le (hmono : MonotoneOn ψ (Ioi 0))
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {s c : ℝ} (hs : 1 < s) (hc : 1 < c)
    (h : ∀ t, 0 < t → c * ψ t ≤ ψ (s * t)) (t : ℝ) :
    ∫⁻ u in Ioc 0 t, ENNReal.ofReal (ψ u / u) ≤
      ENNReal.ofReal ((s - 1) * c / (c - 1) * ψ t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [Ioc_eq_empty (not_lt.2 ht)]
  have hs₀ : 0 < s := by linarith
  have hc₀ : 0 < c := by linarith
  -- On `(t / s ^ (k + 1), t / s ^ k]` the integrand is at most `ψ (t / s ^ k) / (t / s ^ (k + 1))`,
  -- so the integral over that interval is at most `(s - 1) * c⁻¹ ^ k * ψ t`.
  have hpiece : ∀ k : ℕ, ∫⁻ u in Ioc (t / s ^ (k + 1)) (t / s ^ k), ENNReal.ofReal (ψ u / u) ≤
      ENNReal.ofReal ((s - 1) * c⁻¹ ^ k * ψ t) := by
    intro k
    have ha : 0 < t / s ^ (k + 1) := by positivity
    have hψk := hψ₀ (t / s ^ k) (by positivity)
    calc ∫⁻ u in Ioc (t / s ^ (k + 1)) (t / s ^ k), ENNReal.ofReal (ψ u / u)
        ≤ ∫⁻ _ in Ioc (t / s ^ (k + 1)) (t / s ^ k),
            ENNReal.ofReal (ψ (t / s ^ k) / (t / s ^ (k + 1))) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u ⟨hu, hu'⟩ ↦ ?_
          have hu₀ : 0 < u := ha.trans hu
          gcongr ENNReal.ofReal ?_
          calc ψ u / u ≤ ψ (t / s ^ k) / u :=
                div_le_div_of_nonneg_right
                  (hmono (mem_Ioi.2 hu₀) (mem_Ioi.2 (div_pos ht (by positivity))) hu') hu₀.le
            _ ≤ ψ (t / s ^ k) / (t / s ^ (k + 1)) := div_le_div_of_nonneg_left hψk ha hu.le
      _ = ENNReal.ofReal ((s - 1) * ψ (t / s ^ k)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (div_nonneg hψk ha.le)]
          congr 1
          field_simp
          ring
      _ ≤ ENNReal.ofReal ((s - 1) * c⁻¹ ^ k * ψ t) := by
          rw [mul_assoc]
          gcongr
          exact apply_div_pow_le_inv_pow_mul hs₀ hc₀ h ht k
  have hr : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hsum : Summable fun k : ℕ ↦ (s - 1) * c⁻¹ ^ k * ψ t :=
    ((summable_geometric_of_lt_one (by positivity) hr).mul_left (s - 1)).mul_right (ψ t)
  calc ∫⁻ u in Ioc 0 t, ENNReal.ofReal (ψ u / u)
      ≤ ∫⁻ u in ⋃ k : ℕ, Ioc (t / s ^ (k + 1)) (t / s ^ k), ENNReal.ofReal (ψ u / u) :=
        lintegral_mono_set (iUnion_Ioc_div_pow_succ_div_pow hs t).superset
    _ ≤ ∑' k : ℕ, ∫⁻ u in Ioc (t / s ^ (k + 1)) (t / s ^ k), ENNReal.ofReal (ψ u / u) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((s - 1) * c⁻¹ ^ k * ψ t) := tsum_le_tsum hpiece
    _ = ENNReal.ofReal ((s - 1) * c / (c - 1) * ψ t) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (mul_nonneg (by linarith)
          (by positivity)) (hψ₀ t ht)) hsum, tsum_mul_right,
          tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
        congr 1
        have : c - 1 ≠ 0 := by linarith
        field_simp

/-- Lower bound for the gauge integral over `(t / 2 ^ n, t]`: it is at least `n / 2` times
`ψ (t / 2 ^ n)`. -/
private theorem ofReal_mul_apply_div_two_pow_le (hmono : MonotoneOn ψ (Ioi 0))
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ENNReal.ofReal (n / 2 * ψ (t / 2 ^ n)) ≤
      ∫⁻ u in Ioc (t / 2 ^ n) t, ENNReal.ofReal (ψ u / u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set a := t / 2 ^ (n + 1)
    have ha : 0 < a := by positivity
    have h2a : t / 2 ^ n = 2 * a := by simp only [a]; field_simp; ring
    have hψa := hψ₀ a ha
    rw [h2a] at ih
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith : a ≤ 2 * a)
      (by rw [← h2a]; exact div_le_self ht.le (one_le_pow₀ one_le_two)),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    -- On `(a, 2 * a]` the integrand is at least `ψ a / (2 * a)`, and the interval has length `a`.
    have hfirst : ENNReal.ofReal (ψ a / 2) ≤ ∫⁻ u in Ioc a (2 * a), ENNReal.ofReal (ψ u / u) := by
      calc ENNReal.ofReal (ψ a / 2) = ∫⁻ _ in Ioc a (2 * a), ENNReal.ofReal (ψ a / (2 * a)) := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
            ring
        _ ≤ ∫⁻ u in Ioc a (2 * a), ENNReal.ofReal (ψ u / u) := by
            refine setLIntegral_mono' measurableSet_Ioc fun u ⟨hu, hu'⟩ ↦ ?_
            have hu₀ : 0 < u := ha.trans hu
            gcongr ENNReal.ofReal ?_
            calc ψ a / (2 * a) ≤ ψ u / (2 * a) :=
                  div_le_div_of_nonneg_right (hmono (mem_Ioi.2 ha) (mem_Ioi.2 hu₀) hu.le)
                    (by positivity)
              _ ≤ ψ u / u := div_le_div_of_nonneg_left (hψ₀ u hu₀) hu₀ hu'
    have hsecond : ENNReal.ofReal (n / 2 * ψ a) ≤
        ∫⁻ u in Ioc (2 * a) t, ENNReal.ofReal (ψ u / u) :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hmono (mem_Ioi.2 ha) (mem_Ioi.2 (by linarith)) (by linarith)) (by positivity))).trans ih
    calc ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 2 * ψ a)
        = ENNReal.ofReal (ψ a / 2) + ENNReal.ofReal (n / 2 * ψ a) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          push_cast
          ring
      _ ≤ _ := add_le_add hfirst hsecond

/-- **Converse of the gauge-integral bound.** If `ψ` is nondecreasing and nonnegative on `(0, ∞)`
and `∫_{(0, t]} ψ u / u du ≤ C * ψ t` for all `t > 0`, then `ψ` has a uniform lower gap. -/
theorem hasLowerDilationGap_of_setLIntegral_le (hmono : MonotoneOn ψ (Ioi 0))
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {C : ℝ}
    (h : ∀ t, 0 < t → ∫⁻ u in Ioc 0 t, ENNReal.ofReal (ψ u / u) ≤ ENNReal.ofReal (C * ψ t)) :
    HasLowerDilationGap ψ (𝓟 (Ioi 0)) := by
  -- With `C' = max C 1` and `N = ⌈4 * C'⌉₊`, the lower bound over `(u, 2 ^ N * u]` gives
  -- `N / 2 * ψ u ≤ C' * ψ (2 ^ N * u)`, hence `2 * ψ u ≤ ψ (2 ^ N * u)`.
  set C' := max C 1
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
  set N := ⌈4 * C'⌉₊
  have hN : 4 * C' ≤ N := Nat.le_ceil _
  have hN₀ : N ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hN
    linarith
  refine hasLowerDilationGap_principal_iff.2
    ⟨2 ^ N, one_lt_pow₀ one_lt_two hN₀, 2, one_lt_two, fun u hu ↦ ?_⟩
  rw [mem_Ioi] at hu
  set t := 2 ^ N * u
  have ht : 0 < t := by positivity
  have htu : t / 2 ^ N = u := by simp only [t]; field_simp
  have hψt := hψ₀ t ht
  have hlow := ofReal_mul_apply_div_two_pow_le hmono hψ₀ ht N
  rw [htu] at hlow
  have hle : ENNReal.ofReal (N / 2 * ψ u) ≤ ENNReal.ofReal (C' * ψ t) :=
    hlow.trans ((lintegral_mono_set (Ioc_subset_Ioc_left hu.le)).trans
      ((h t ht).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hψt))))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hψu := hψ₀ u hu
  have : C' * (2 * ψ u) ≤ C' * ψ t := by nlinarith
  exact le_of_mul_le_mul_left this hC'

/-- For `ψ` nondecreasing and nonnegative on `(0, ∞)`, a uniform lower gap holds exactly when
`∫_{(0, t]} ψ u / u du` is bounded by a fixed multiple of `ψ t` for all `t > 0`. -/
theorem hasLowerDilationGap_principal_Ioi_iff_exists_setLIntegral_le
    (hmono : MonotoneOn ψ (Ioi 0)) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) :
    HasLowerDilationGap ψ (𝓟 (Ioi 0)) ↔ ∃ C : ℝ, ∀ t, 0 < t →
      ∫⁻ u in Ioc 0 t, ENNReal.ofReal (ψ u / u) ≤ ENNReal.ofReal (C * ψ t) := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦ hasLowerDilationGap_of_setLIntegral_le hmono hψ₀ hC⟩
  obtain ⟨s, hs, c, hc, h⟩ := hasLowerDilationGap_principal_iff.1 h
  exact ⟨(s - 1) * c / (c - 1), fun t _ ↦ setLIntegral_Ioc_ofReal_div_le hmono hψ₀ hs hc h t⟩

/-- Under a uniform lower gap, a nondecreasing nonnegative `ψ` satisfies the power-type bound
`ψ (r * t) ≤ C * r ^ α * ψ t` for all `0 < r ≤ 1` and `t > 0`, for some `C > 0` and
`0 < α < 1`. -/
theorem HasLowerDilationGap.exists_apply_mul_le_mul_rpow (h : HasLowerDilationGap ψ (𝓟 (Ioi 0)))
    (hmono : MonotoneOn ψ (Ioi 0)) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) :
    ∃ C > 0, ∃ α ∈ Ioo (0 : ℝ) 1,
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t, 0 < t → ψ (r * t) ≤ C * r ^ α * ψ t := by
  obtain ⟨s, hs, c₀, hc₀, h⟩ := hasLowerDilationGap_principal_iff.1 h
  -- Shrink the gap constant to `c < s`, so that `α = logb s c < 1`.
  set c := min c₀ ((1 + s) / 2)
  have hc : 1 < c := lt_min hc₀ (by linarith)
  have hcs : c < s := (min_le_right _ _).trans_lt (by linarith)
  have hgap : ∀ t, 0 < t → c * ψ t ≤ ψ (s * t) := fun t ht ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (hψ₀ t ht)).trans (h t ht)
  have hs₀ : 0 < s := by linarith
  have hc₀' : 0 < c := by linarith
  set α := Real.logb s c
  have hα : 0 < α := Real.logb_pos hs hc
  have hα₁ : α < 1 := by rwa [Real.logb_lt_iff_lt_rpow hs hc₀', Real.rpow_one]
  have hsα : s ^ α = c := Real.rpow_logb hs₀ hs.ne' hc₀'
  refine ⟨c, hc₀', α, ⟨hα, hα₁⟩, fun r ⟨hr, hr₁⟩ t ht ↦ ?_⟩
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_inv₀ hr).2 hr₁) hs
  have hsk : 0 < s ^ k := by positivity
  -- `r * t ≤ t / s ^ k`, so `ψ (r * t) ≤ c⁻¹ ^ k * ψ t`, and `c⁻¹ ^ (k + 1) ≤ r ^ α`.
  have hrt : r * t ≤ t / s ^ k := by
    rw [le_div_iff₀ hsk, mul_comm r, mul_assoc]
    exact mul_le_of_le_one_right ht.le ((le_inv_mul_iff₀ hr).1 (by simpa using hk))
  have h₁ : ψ (r * t) ≤ c⁻¹ ^ k * ψ t :=
    (hmono (mem_Ioi.2 (mul_pos hr ht)) (mem_Ioi.2 (div_pos ht hsk)) hrt).trans
      (apply_div_pow_le_inv_pow_mul hs₀ hc₀' hgap ht k)
  have h₂ : c⁻¹ ^ (k + 1) ≤ r ^ α := by
    have hlt : (s ^ (k + 1))⁻¹ ≤ r := by
      rw [inv_le_comm₀ (by positivity) hr]
      exact hk'.le
    have hpow : (s ^ (k + 1)) ^ α = c ^ (k + 1) := by
      rw [← Real.rpow_natCast s, ← Real.rpow_mul hs₀.le, mul_comm, Real.rpow_mul hs₀.le, hsα,
        Real.rpow_natCast]
    calc c⁻¹ ^ (k + 1) = ((s ^ (k + 1))⁻¹) ^ α := by
          rw [Real.inv_rpow (by positivity), hpow, inv_pow]
      _ ≤ r ^ α := Real.rpow_le_rpow (by positivity) hlt hα.le
  calc ψ (r * t) ≤ c⁻¹ ^ k * ψ t := h₁
    _ = c * c⁻¹ ^ (k + 1) * ψ t := by
        rw [pow_succ]
        field_simp
    _ ≤ c * r ^ α * ψ t := by
        gcongr
        exact hψ₀ t ht

/-- A nonnegative `ψ` with a power-type bound `ψ (r * t) ≤ C * r ^ α * ψ t` for all `0 < r ≤ 1`
and `t > 0`, with `α > 0`, has a uniform lower gap. -/
theorem hasLowerDilationGap_of_apply_mul_le_mul_rpow (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {C α : ℝ}
    (hα : 0 < α) (h : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t, 0 < t → ψ (r * t) ≤ C * r ^ α * ψ t) :
    HasLowerDilationGap ψ (𝓟 (Ioi 0)) := by
  -- With `C' = max C 1`, choose `r ≤ 1 / 2` with `C' * r ^ α ≤ 1 / 2`; then dilation by `r⁻¹`
  -- doubles `ψ`.
  set C' := max C 1
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
  set r := min (1 / 2) (((2 * C')⁻¹) ^ α⁻¹)
  have hr : 0 < r := lt_min one_half_pos (by positivity)
  have hr₂ : r ≤ 1 / 2 := min_le_left _ _
  have hCr : C' * r ^ α ≤ 1 / 2 := by
    have : r ^ α ≤ (2 * C')⁻¹ := by
      calc r ^ α ≤ (((2 * C')⁻¹) ^ α⁻¹) ^ α :=
            Real.rpow_le_rpow hr.le (min_le_right _ _) hα.le
        _ = (2 * C')⁻¹ := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one]
    calc C' * r ^ α ≤ C' * (2 * C')⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp
  refine hasLowerDilationGap_principal_iff.2
    ⟨r⁻¹, (one_lt_inv₀ hr).2 (by linarith), 2, one_lt_two, fun t ht ↦ ?_⟩
  rw [mem_Ioi] at ht
  have hrt : 0 < r⁻¹ * t := by positivity
  have hψ := hψ₀ (r⁻¹ * t) hrt
  have hle : ψ (r * (r⁻¹ * t)) ≤ C' * r ^ α * ψ (r⁻¹ * t) :=
    (h r ⟨hr, by linarith⟩ (r⁻¹ * t) hrt).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) hψ)
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hle
  nlinarith

/-- For `ψ` nondecreasing and nonnegative on `(0, ∞)`, a uniform lower gap holds exactly when
`ψ (r * t) ≤ C * r ^ α * ψ t` for all `0 < r ≤ 1` and `t > 0`, for some `C > 0` and
`0 < α < 1`. -/
theorem hasLowerDilationGap_principal_Ioi_iff_exists_rpow (hmono : MonotoneOn ψ (Ioi 0))
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) :
    HasLowerDilationGap ψ (𝓟 (Ioi 0)) ↔ ∃ C > 0, ∃ α ∈ Ioo (0 : ℝ) 1,
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t, 0 < t → ψ (r * t) ≤ C * r ^ α * ψ t :=
  ⟨fun h ↦ h.exists_apply_mul_le_mul_rpow hmono hψ₀,
    fun ⟨_, _, _, ⟨hα, _⟩, h⟩ ↦ hasLowerDilationGap_of_apply_mul_le_mul_rpow hψ₀ hα h⟩

/-- A lower dilation gap at zero gives a concave gauge with a uniform lower gap, within
any prescribed relative error on a bounded positive interval. The new gauge dominates the
old one on the entire positive half-line. -/
theorem HasLowerDilationGap.exists_hasLowerDilationGap_principal_Ioi_le_one_add_mul
    (h : HasLowerDilationGap ψ (𝓝[>] 0))
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t)
    (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) φ ∧ HasLowerDilationGap φ (𝓟 (Ioi 0)) ∧
      (∀ t, 0 < t → ψ t ≤ φ t) ∧ ∀ t ∈ Ioc 0 b, φ t ≤ (1 + ε) * ψ t := by
  let γ := max b 1
  have hγ : 0 < γ := zero_lt_one.trans_le (le_max_right b 1)
  -- The line through the origin and (γ, ψ γ) lies below ψ before γ and above it after γ.
  let k := ψ γ / γ
  have hk : 0 ≤ k := div_nonneg (hψ₀ γ hγ) hγ.le
  let φ (t : ℝ) := ψ t + ε * k * t
  have hφ : ConcaveOn ℝ (Ioi 0) φ := by
    simpa only [φ, Pi.add_def, Pi.smul_def, smul_eq_mul, id_eq] using
      hψ.add ((concaveOn_id hψ.1).smul (mul_nonneg hε.le hk))
  have hle (t : ℝ) (ht : 0 < t) : ψ t ≤ φ t :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hε.le hk) ht.le)
  have hratio := hψ.antitoneOn_div_of_nonneg hψ₀
  refine ⟨φ, hφ, ?_, hle, ?_⟩
  · rw [hasLowerDilationGap_principal_Ioi_iff hφ (fun t ht ↦ (hψ₀ t ht).trans (hle t ht))]
    constructor
    · obtain ⟨s, hs, c, hc, hgap⟩ := hasLowerDilationGap_iff.1 h
      refine hasLowerDilationGap_iff.2 ⟨s, hs, min c s, lt_min hc hs, ?_⟩
      filter_upwards [hgap, self_mem_nhdsWithin] with t ht ht₀
      dsimp only [φ]
      rw [mul_add, mul_left_comm (ε * k) s t]
      exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (hψ₀ t ht₀)).trans ht)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg (mul_nonneg hε.le hk) ht₀.le))
    · let s := 2 + ε⁻¹
      have hs : 1 < s := by dsimp [s]; linarith [inv_pos.mpr hε]
      refine hasLowerDilationGap_iff.2 ⟨s, hs, 2, one_lt_two, ?_⟩
      filter_upwards [eventually_ge_atTop γ] with t ht
      have ht₀ := hγ.trans_le ht
      have hkt : ψ t ≤ k * t := (div_le_iff₀ ht₀).mp (hratio hγ ht₀ ht)
      have hm := hψ.monotoneOn_Ioi_of_nonneg hψ₀ (mem_Ioi.2 ht₀)
        (mem_Ioi.2 (mul_pos (zero_lt_one.trans hs) ht₀)) (le_mul_of_one_le_left ht₀.le hs.le)
      have he : ε * k * (s * t) = 2 * (ε * k * t) + k * t := by
        dsimp [s]
        field_simp
      dsimp only [φ]
      rw [he]
      linarith
  · intro t ht
    have hkt : k * t ≤ ψ t := (le_div_iff₀ ht.1).mp (hratio ht.1 hγ (ht.2.trans (le_max_left b 1)))
    dsimp only [φ]
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hkt hε.le)

/-- A power function `t ↦ t ^ α` with `α > 0` has a uniform lower gap. -/
theorem hasLowerDilationGap_rpow {α : ℝ} (hα : 0 < α) :
    HasLowerDilationGap (fun t ↦ t ^ α) (𝓟 (Ioi 0)) :=
  hasLowerDilationGap_principal_iff.2 ⟨2, one_lt_two, 2 ^ α, Real.one_lt_rpow one_lt_two hα,
    fun _ ht ↦ (Real.mul_rpow zero_le_two (mem_Ioi.1 ht).le).ge⟩

/-- A positive constant has no lower dilation gap along any nontrivial filter. -/
theorem not_hasLowerDilationGap_const [l.NeBot] {a : ℝ} (ha : 0 < a) :
    ¬HasLowerDilationGap (fun _ ↦ a) l := by
  intro h
  obtain ⟨s, -, c, hc, h⟩ := hasLowerDilationGap_iff.1 h
  obtain ⟨_, ht⟩ := h.exists
  nlinarith


/-- A function concave and nonnegative on `(0, ∞)` without a uniform lower dilation gap is positive
on `(0, ∞)`. Indeed, if it vanished at some `t₀ > 0`, it would vanish on all of `(0, ∞)`: below
`t₀` by monotonicity, and above `t₀` since `ψ (s * t₀) ≤ s * ψ t₀` for `s ≥ 1`. -/
theorem apply_pos_of_not_hasLowerDilationGap (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) (h : ¬HasLowerDilationGap ψ (𝓟 (Ioi 0))) {t : ℝ} (ht : 0 < t) :
    0 < ψ t := by
  refine (hψ₀ t ht).lt_of_ne fun ht₀ ↦ h ?_
  have hzero (r : ℝ) (hr : 0 < r) : ψ r = 0 := by
    refine le_antisymm ?_ (hψ₀ r hr)
    rcases le_total r t with hrt | htr
    · exact (hψ.monotoneOn_Ioi_of_nonneg hψ₀ hr ht hrt).trans ht₀.ge
    · have := hψ.apply_mul_le_mul_apply hψ₀ ((one_le_div ht).2 htr) ht
      rwa [div_mul_cancel₀ r ht.ne', ← ht₀, mul_zero] at this
  refine hasLowerDilationGap_principal_iff.2 ⟨2, one_lt_two, 2, one_lt_two, fun r hr ↦ ?_⟩
  rw [mem_Ioi] at hr
  rw [hzero r hr, hzero (2 * r) (by positivity), mul_zero]

end TauCeti
