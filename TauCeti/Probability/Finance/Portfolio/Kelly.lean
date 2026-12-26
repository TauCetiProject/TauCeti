/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kelly's criterion

Consider a binary bet that succeeds with probability `p` and pays net odds `o` to `1`: betting a
fraction `f ∈ [0, 1)` of wealth yields return `1 + o * f` on a win and `1 - f` on a loss. The
expected logarithmic growth rate is

`kellyGrowth p o f = p * Real.log (1 + o * f) + (1 - p) * Real.log (1 - f)`.

For `p < 1` and `o > 0`, the unique maximizer of `kellyGrowth p o` over `[0, 1)` is the Kelly
fraction `kellyFraction p o = max 0 (p - (1 - p) / o)`. The upper endpoint `f = 1` is excluded
because betting everything causes ruin with probability `1 - p > 0`; because `Real.log 0 = 0`,
evaluating `kellyGrowth` at `f = 1` produces the junk value `p * Real.log (1 + o)`, which can
exceed the true maximum on `[0, 1)`. The condition `p < 1` is also necessary: at `p = 1`, the
growth rate `Real.log (1 + o * f)` is strictly increasing on `[0, 1)` and has no maximum there.

## Main definitions

* `TauCeti.Finance.kellyGrowth p o f`: the expected logarithmic growth rate
  `p * Real.log (1 + o * f) + (1 - p) * Real.log (1 - f)`.
* `TauCeti.Finance.kellyFraction p o`: the optimal Kelly fraction `max 0 (p - (1 - p) / o)`.

## Main statements

* `TauCeti.Finance.hasDerivAt_kellyGrowth`: explicit derivative
  `p * o / (1 + o * f) - (1 - p) / (1 - f)` whenever `1 + o * f ≠ 0` and `1 - f ≠ 0`.
* `TauCeti.Finance.concaveOn_kellyGrowth`, `TauCeti.Finance.strictConcaveOn_kellyGrowth`:
  concavity and strict concavity of `kellyGrowth p o` on `[0, 1)`.
* `TauCeti.Finance.strictMonoOn_kellyGrowth`, `TauCeti.Finance.strictAntiOn_kellyGrowth`:
  `kellyGrowth p o` strictly increases on `[0, kellyFraction p o]` and strictly decreases on
  `[kellyFraction p o, 1)`.
* `TauCeti.Finance.kelly_isGreatest`: for `p < 1` and `0 < o`, `kellyFraction p o` lies in
  `[0, 1)`, maximizes `kellyGrowth p o` over `[0, 1)`, and is the unique maximizer there.
* `TauCeti.Finance.kellyGrowth_kellyFraction_eq_sub_binEntropy`,
  `TauCeti.Finance.kellyGrowth_kellyFraction_one`: on favorable bets (`1 ≤ p * (1 + o)`), the
  optimal growth rate equals `Real.log (1 + o) - (1 - p) * Real.log o - Real.binEntropy p`, which
  simplifies to `Real.log 2 - Real.binEntropy p` for even-money bets (`o = 1`, `1 / 2 ≤ p`).
* `TauCeti.Finance.kellyGrowth_kellyFraction_pos_iff`: for `p ≤ 1` and `0 < o`, the optimal growth
  rate is strictly positive if and only if the bet is favorable (`1 < p * (1 + o)`).
* `TauCeti.Finance.mul_kellyGrowth_lt_kellyGrowth_mul`,
  `TauCeti.Finance.kellyGrowth_mul_kellyFraction_pos`: fractional Kelly (`c * f*` for `0 < c < 1`)
  achieves strictly more than a `c`-fraction of the optimal growth rate and remains positive.
* `TauCeti.Finance.kellyGrowth_two_mul_kellyFraction_one_neg`,
  `TauCeti.Finance.tendsto_kellyGrowth_nhdsLT_one`,
  `TauCeti.Finance.exists_overbet_kellyGrowth_neg`: overbetting destroys growth; double-Kelly on an
  even-money bet (`1 / 2 < p < 3 / 4`) has strictly negative growth, and `kellyGrowth p o f → -∞`
  as `f → 1⁻` whenever `p < 1`.

## References

* J. L. Kelly Jr., *A new interpretation of information rate*, Bell System Technical Journal 35
  (1956), no. 4, 917-926.
* Leo Breiman, *Optimal gambling systems for favorable games*, Proceedings of the Fourth Berkeley
  Symposium on Mathematical Statistics and Probability, vol. 1 (1961), 65-78, p. 66.
* Paul H. Algoet and Thomas M. Cover, *Asymptotic optimality and asymptotic equipartition
  properties of log-optimum investment*, Annals of Probability 16 (1988), no. 2, 876-898.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace TauCeti.Finance

/-! ### Definitions and basic properties -/

/-- The expected logarithmic growth rate of betting a fraction `f` of wealth on an event of
probability `p` that pays net odds `o` to `1`. -/
def kellyGrowth (p o f : ℝ) : ℝ :=
  p * Real.log (1 + o * f) + (1 - p) * Real.log (1 - f)

/-- The Kelly fraction `max 0 (p - (1 - p) / o)` for an event of probability `p` paying net odds
`o` to `1`. -/
def kellyFraction (p o : ℝ) : ℝ :=
  max 0 (p - (1 - p) / o)

/-- Unfolding lemma for `kellyGrowth`. -/
theorem kellyGrowth_def (p o f : ℝ) :
    kellyGrowth p o f = p * Real.log (1 + o * f) + (1 - p) * Real.log (1 - f) :=
  (rfl)

/-- Unfolding lemma for `kellyFraction`. -/
theorem kellyFraction_def (p o : ℝ) :
    kellyFraction p o = max 0 (p - (1 - p) / o) :=
  (rfl)

/-- Betting nothing (`f = 0`) yields zero logarithmic growth. -/
@[simp]
theorem kellyGrowth_zero (p o : ℝ) : kellyGrowth p o 0 = 0 := by
  simp [kellyGrowth]

/-- At win probability `0`, the growth rate is `log (1 - f)`. -/
@[simp]
theorem kellyGrowth_zero_left (o f : ℝ) : kellyGrowth 0 o f = Real.log (1 - f) := by
  simp [kellyGrowth]

/-- At win probability `1`, the growth rate is `log (1 + o * f)`. -/
@[simp]
theorem kellyGrowth_one_left (o f : ℝ) : kellyGrowth 1 o f = Real.log (1 + o * f) := by
  simp [kellyGrowth]

/-- The Kelly fraction is always nonnegative. -/
theorem kellyFraction_nonneg (p o : ℝ) : 0 ≤ kellyFraction p o :=
  le_max_left _ _

/-- For nonzero odds, the Kelly fraction can be written in terms of the expected net edge
`p * (1 + o) - 1`. -/
theorem kellyFraction_eq_max_div {p o : ℝ} (ho : o ≠ 0) :
    kellyFraction p o = max 0 ((p * (1 + o) - 1) / o) := by
  rw [kellyFraction_def]
  congr 1
  field_simp [ho]
  ring

/-- For `p < 1` and nonnegative odds `o`, the Kelly fraction is strictly less than `1`. -/
theorem kellyFraction_lt_one {p o : ℝ} (hp : p < 1) (ho : 0 ≤ o) : kellyFraction p o < 1 := by
  rw [kellyFraction_def, max_lt_iff]
  refine ⟨zero_lt_one, ?_⟩
  have hnonneg : 0 ≤ (1 - p) / o := div_nonneg (sub_nonneg.2 hp.le) ho
  linarith

/-- For `p < 1` and nonnegative odds `o`, the Kelly fraction lies in `[0, 1)`. -/
theorem kellyFraction_mem_Ico {p o : ℝ} (hp : p < 1) (ho : 0 ≤ o) :
    kellyFraction p o ∈ Ico 0 1 :=
  ⟨kellyFraction_nonneg p o, kellyFraction_lt_one hp ho⟩

/-- For positive odds, the Kelly fraction vanishes if and only if the bet is not favorable
(`p * (1 + o) ≤ 1`). -/
theorem kellyFraction_eq_zero_iff {p o : ℝ} (ho : 0 < o) :
    kellyFraction p o = 0 ↔ p * (1 + o) ≤ 1 := by
  rw [kellyFraction_eq_max_div ho.ne', max_eq_left_iff, div_le_iff₀ ho, zero_mul, sub_nonpos]

/-- Equivalent edge-threshold characterization: for positive odds, the Kelly fraction vanishes
if and only if `p * o ≤ 1 - p`. -/
theorem kellyFraction_eq_zero_iff_mul_le {p o : ℝ} (ho : 0 < o) :
    kellyFraction p o = 0 ↔ p * o ≤ 1 - p := by
  rw [kellyFraction_eq_zero_iff ho]
  constructor <;> intro h <;> linarith

/-- For positive odds, the Kelly fraction is strictly positive if and only if the bet is strictly
favorable (`1 < p * (1 + o)`). -/
theorem kellyFraction_pos_iff {p o : ℝ} (ho : 0 < o) :
    0 < kellyFraction p o ↔ 1 < p * (1 + o) := by
  rw [kellyFraction_eq_max_div ho.ne', lt_max_iff]
  simp only [lt_self_iff_false, false_or, div_pos_iff_of_pos_right ho, sub_pos]

/-- On a fair or favorable bet with nonnegative odds, the Kelly fraction equals
`p - (1 - p) / o`. -/
theorem kellyFraction_eq_sub_div {p o : ℝ} (ho : 0 ≤ o) (hfav : 1 ≤ p * (1 + o)) :
    kellyFraction p o = p - (1 - p) / o := by
  rcases ho.eq_or_lt with rfl | hpos
  · simp only [add_zero, mul_one] at hfav
    rw [kellyFraction_def, div_zero, sub_zero, max_eq_right (by linarith)]
  · rw [kellyFraction_def, max_eq_right_iff]
    have h : 0 ≤ (p * (1 + o) - 1) / o := div_nonneg (sub_nonneg.2 hfav) hpos.le
    have heq : (p * (1 + o) - 1) / o = p - (1 - p) / o := by
      field_simp [hpos.ne']
      ring
    linarith

/-- For even-money odds (`o = 1`), the Kelly fraction is `max 0 (2 * p - 1)`. -/
theorem kellyFraction_one (p : ℝ) : kellyFraction p 1 = max 0 (2 * p - 1) := by
  rw [kellyFraction_def]
  congr 1
  ring

/-- Breiman's coin fraction: for even-money odds (`o = 1`) and `1 / 2 ≤ p`, the Kelly fraction is
`2 * p - 1 = p - (1 - p)`. -/
theorem kellyFraction_one_of_half_le {p : ℝ} (hp : 1 / 2 ≤ p) :
    kellyFraction p 1 = 2 * p - 1 := by
  rw [kellyFraction_one, max_eq_right (by linarith)]

/-- For fixed nonnegative odds, the Kelly fraction is monotone in the win probability `p`. -/
theorem kellyFraction_mono_left {o : ℝ} (ho : 0 ≤ o) : Monotone (fun p ↦ kellyFraction p o) := by
  intro p₁ p₂ hp
  rcases ho.eq_or_lt with rfl | hpos
  · simp only [kellyFraction_def, div_zero, sub_zero]
    exact max_le_max_left 0 hp
  · simp only [kellyFraction_eq_max_div hpos.ne']
    gcongr

/-- For fixed `p ≤ 1`, the Kelly fraction is monotone in positive odds `o`. -/
theorem kellyFraction_mono_right {p : ℝ} (hp : p ≤ 1) :
    MonotoneOn (kellyFraction p) (Ioi 0) := by
  intro o₁ ho₁ o₂ _ hle
  simp only [kellyFraction_def]
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp
  have hdiv : (1 - p) / o₂ ≤ (1 - p) / o₁ := div_le_div_of_nonneg_left h1p ho₁ hle
  exact max_le_max_left 0 (sub_le_sub_left hdiv p)

/-! ### Derivative, concavity, and monotonicity of `kellyGrowth` -/

/-- Explicit derivative of `kellyGrowth p o` with respect to the betting fraction `f`. -/
theorem hasDerivAt_kellyGrowth {p o f : ℝ} (h1 : 1 + o * f ≠ 0) (h2 : 1 - f ≠ 0) :
    HasDerivAt (kellyGrowth p o) (p * o / (1 + o * f) - (1 - p) / (1 - f)) f := by
  have hlin1 : HasDerivAt (fun x ↦ 1 + o * x) o f := by
    simpa using ((hasDerivAt_id f).const_mul o).const_add (1 : ℝ)
  have hlin2 : HasDerivAt (fun x ↦ 1 - x) (-1) f := by
    simpa using (hasDerivAt_id f).const_sub (1 : ℝ)
  have hlog1 : HasDerivAt (fun x ↦ p * Real.log (1 + o * x)) (p * (o / (1 + o * f))) f :=
    (hlin1.log h1).const_mul p
  have hlog2 : HasDerivAt (fun x ↦ (1 - p) * Real.log (1 - x))
      ((1 - p) * (-1 / (1 - f))) f :=
    (hlin2.log h2).const_mul (1 - p)
  have hfun : kellyGrowth p o =
      fun x ↦ p * Real.log (1 + o * x) + (1 - p) * Real.log (1 - x) :=
    funext (kellyGrowth_def p o)
  rw [hfun]
  convert hlog1.add hlog2 using 1
  ring

/-- For odds `o ≥ -1`, `kellyGrowth p o` is continuous on `[0, 1)`. -/
theorem continuousOn_kellyGrowth {p o : ℝ} (ho : -1 ≤ o) :
    ContinuousOn (kellyGrowth p o) (Ico 0 1) := by
  intro f hf
  have h1 : 1 + o * f ≠ 0 := by
    have : -f ≤ o * f := by nlinarith [hf.left]
    linarith [hf.right]
  have h2 : 1 - f ≠ 0 := sub_ne_zero.2 hf.right.ne'
  exact (hasDerivAt_kellyGrowth h1 h2).continuousAt.continuousWithinAt

/-- Algebraic factorization of the derivative of `kellyGrowth p o` isolating the critical point. -/
private lemma kellyGrowth_deriv_eq {p o f : ℝ} (h1 : 1 + o * f ≠ 0) (h2 : 1 - f ≠ 0) :
    p * o / (1 + o * f) - (1 - p) / (1 - f) =
      (p * (1 + o) - 1 - o * f) / ((1 + o * f) * (1 - f)) := by
  field_simp [h1, h2]
  ring

/-- On a fair or favorable bet with `p < 1` and `0 < o`, the derivative of `kellyGrowth p o`
vanishes at `kellyFraction p o`. -/
theorem hasDerivAt_kellyGrowth_kellyFraction {p o : ℝ} (hp : p < 1) (ho : 0 < o)
    (hfav : 1 ≤ p * (1 + o)) :
    HasDerivAt (kellyGrowth p o) 0 (kellyFraction p o) := by
  have hmem := kellyFraction_mem_Ico hp ho.le
  have h1 : 1 + o * kellyFraction p o ≠ 0 := by
    have : 0 ≤ o * kellyFraction p o := mul_nonneg ho.le hmem.left
    linarith
  have h2 : 1 - kellyFraction p o ≠ 0 := sub_ne_zero.2 hmem.right.ne'
  have hd := hasDerivAt_kellyGrowth (p := p) h1 h2
  have hval : p * o / (1 + o * kellyFraction p o) - (1 - p) / (1 - kellyFraction p o) = 0 := by
    rw [kellyGrowth_deriv_eq h1 h2, kellyFraction_eq_sub_div ho.le hfav]
    have hnum : p * (1 + o) - 1 - o * (p - (1 - p) / o) = 0 := by
      field_simp [ho.ne']
      ring
    rw [hnum, zero_div]
  rwa [hval] at hd

/-- Helper: `f ↦ log (1 + o * f)` is concave on `[0, 1)` for `-1 ≤ o`. -/
private lemma concaveOn_log_one_add_mul {o : ℝ} (ho : -1 ≤ o) :
    ConcaveOn ℝ (Ico 0 1) (fun f ↦ Real.log (1 + o * f)) := by
  refine ⟨convex_Ico 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : 0 < 1 + o * x := by nlinarith [hx.left, hx.right]
  have hy' : 0 < 1 + o * y := by nlinarith [hy.left, hy.right]
  have hcomb : 1 + o * (a * x + b * y) = a * (1 + o * x) + b * (1 + o * y) := by
    calc 1 + o * (a * x + b * y) = (a + b) + o * (a * x + b * y) := by rw [hab]
      _ = a * (1 + o * x) + b * (1 + o * y) := by ring
  simpa only [smul_eq_mul, hcomb] using
    strictConcaveOn_log_Ioi.concaveOn.right hx' hy' ha hb hab

/-- Helper: `f ↦ log (1 - f)` is strictly concave on `[0, 1)`. -/
private lemma strictConcaveOn_log_one_sub :
    StrictConcaveOn ℝ (Ico 0 1) (fun f ↦ Real.log (1 - f)) := by
  refine ⟨convex_Ico 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx' : 0 < 1 - x := sub_pos.2 hx.right
  have hy' : 0 < 1 - y := sub_pos.2 hy.right
  have hne : 1 - x ≠ 1 - y := fun h ↦ hxy (by linarith)
  have hcomb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
      _ = a * (1 - x) + b * (1 - y) := by ring
  simpa only [smul_eq_mul, hcomb] using
    strictConcaveOn_log_Ioi.right hx' hy' hne ha hb hab

/-- For `0 ≤ p ≤ 1` and `-1 ≤ o`, `kellyGrowth p o` is concave on `[0, 1)`. -/
theorem concaveOn_kellyGrowth {p o : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ho : -1 ≤ o) :
    ConcaveOn ℝ (Ico 0 1) (kellyGrowth p o) := by
  refine ⟨convex_Ico 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := (concaveOn_log_one_add_mul ho).right hx hy ha hb hab
  have h2 := strictConcaveOn_log_one_sub.concaveOn.right hx hy ha hb hab
  simp only [smul_eq_mul, kellyGrowth_def] at h1 h2 ⊢
  nlinarith

/-- For `0 ≤ p < 1` and `-1 ≤ o`, `kellyGrowth p o` is strictly concave on `[0, 1)`. -/
theorem strictConcaveOn_kellyGrowth {p o : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (ho : -1 ≤ o) :
    StrictConcaveOn ℝ (Ico 0 1) (kellyGrowth p o) := by
  refine ⟨convex_Ico 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h1 := (concaveOn_log_one_add_mul ho).right hx hy ha.le hb.le hab
  have h2 := strictConcaveOn_log_one_sub.right hx hy hxy ha hb hab
  simp only [smul_eq_mul, kellyGrowth_def] at h1 h2 ⊢
  nlinarith

/-- For `p ≤ 1` and positive odds `o`, `kellyGrowth p o` is strictly increasing on
`[0, kellyFraction p o]`. -/
theorem strictMonoOn_kellyGrowth {p o : ℝ} (hp : p ≤ 1) (ho : 0 < o) :
    StrictMonoOn (kellyGrowth p o) (Icc 0 (kellyFraction p o)) := by
  rcases hp.eq_or_lt with rfl | hlt
  · intro x hx y _ hxy
    simp only [kellyGrowth_one_left]
    exact Real.log_lt_log (by nlinarith [hx.left]) (by nlinarith)
  · have hsub : Icc 0 (kellyFraction p o) ⊆ Ico 0 1 := fun f hf ↦
      ⟨hf.left, hf.right.trans_lt (kellyFraction_lt_one hlt ho.le)⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_kellyGrowth (by linarith)).mono hsub) fun f hf ↦ ?_
    rw [interior_Icc] at hf
    have h1 : 0 < 1 + o * f := by nlinarith [hf.left]
    have h2 : 0 < 1 - f := sub_pos.2 (hf.right.trans (kellyFraction_lt_one hlt ho.le))
    rw [(hasDerivAt_kellyGrowth h1.ne' h2.ne').deriv, kellyGrowth_deriv_eq h1.ne' h2.ne']
    have hpos : 0 < kellyFraction p o := hf.left.trans hf.right
    have hfav : 1 < p * (1 + o) := (kellyFraction_pos_iff ho).1 hpos
    have hf_lt : f < (p * (1 + o) - 1) / o := by
      have heq := kellyFraction_eq_max_div (p := p) ho.ne'
      have hmax : max 0 ((p * (1 + o) - 1) / o) = (p * (1 + o) - 1) / o :=
        max_eq_right (div_nonneg (sub_nonneg.2 hfav.le) ho.le)
      linarith [hf.right, heq, hmax]
    have hnum : 0 < p * (1 + o) - 1 - o * f := by
      have := (lt_div_iff₀ ho).1 hf_lt
      linarith
    exact div_pos hnum (mul_pos h1 h2)

/-- For nonnegative odds `o`, `kellyGrowth p o` is strictly decreasing on
`[kellyFraction p o, 1)`. -/
theorem strictAntiOn_kellyGrowth {p o : ℝ} (ho : 0 ≤ o) :
    StrictAntiOn (kellyGrowth p o) (Ico (kellyFraction p o) 1) := by
  rcases ho.eq_or_lt with rfl | hpos
  · intro x hx y hy hxy
    have hp1 : p < 1 := by
      have : p ≤ kellyFraction p 0 := by
        rw [kellyFraction_def, div_zero, sub_zero]
        exact le_max_right 0 p
      linarith [hx.left, hx.right]
    simp only [kellyGrowth_def, zero_mul, add_zero, Real.log_one, mul_zero, zero_add]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (sub_pos.2 hy.right) (by linarith))
      (sub_pos.2 hp1)
  · have hsub : Ico (kellyFraction p o) 1 ⊆ Ico 0 1 := fun f hf ↦
      ⟨(kellyFraction_nonneg p o).trans hf.left, hf.right⟩
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
      ((continuousOn_kellyGrowth (by linarith)).mono hsub) fun f hf ↦ ?_
    rw [interior_Ico] at hf
    have hf0 : 0 < f := (kellyFraction_nonneg p o).trans_lt hf.left
    have h1 : 0 < 1 + o * f := by nlinarith
    have h2 : 0 < 1 - f := sub_pos.2 hf.right
    rw [(hasDerivAt_kellyGrowth h1.ne' h2.ne').deriv, kellyGrowth_deriv_eq h1.ne' h2.ne']
    have hle : (p * (1 + o) - 1) / o ≤ kellyFraction p o := by
      rw [kellyFraction_eq_max_div hpos.ne']
      exact le_max_right _ _
    have hgt : (p * (1 + o) - 1) / o < f := hle.trans_lt hf.left
    have hnum : p * (1 + o) - 1 - o * f < 0 := by
      have := (div_lt_iff₀ hpos).1 hgt
      linarith
    exact div_neg_of_neg_of_pos hnum (mul_pos h1 h2)

/-! ### Kelly's criterion -/

/-- For `p < 1` and positive odds `o`, every betting fraction `f ∈ [0, 1)` different from
`kellyFraction p o` achieves strictly lower logarithmic growth. -/
theorem kellyGrowth_lt_kellyFraction {p o f : ℝ} (hp : p < 1) (ho : 0 < o)
    (hf : f ∈ Ico 0 1) (hne : f ≠ kellyFraction p o) :
    kellyGrowth p o f < kellyGrowth p o (kellyFraction p o) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_kellyGrowth hp.le ho ⟨hf.left, hlt.le⟩
      ⟨kellyFraction_nonneg p o, le_rfl⟩ hlt
  · exact strictAntiOn_kellyGrowth ho.le ⟨le_rfl, kellyFraction_lt_one hp ho.le⟩
      ⟨hgt.le, hf.right⟩ hgt

/-- For `p < 1` and positive odds `o`, `kellyFraction p o` maximizes `kellyGrowth p o` over
`[0, 1)`. -/
theorem kellyGrowth_le_kellyFraction {p o f : ℝ} (hp : p < 1) (ho : 0 < o) (hf : f ∈ Ico 0 1) :
    kellyGrowth p o f ≤ kellyGrowth p o (kellyFraction p o) := by
  rcases eq_or_ne f (kellyFraction p o) with rfl | hne
  · exact le_rfl
  · exact (kellyGrowth_lt_kellyFraction hp ho hf hne).le

/-- For `p < 1` and positive odds `o`, a fraction `f ∈ [0, 1)` attains the optimal growth rate if
and only if it equals `kellyFraction p o`. -/
theorem kellyGrowth_eq_kellyFraction_iff {p o f : ℝ} (hp : p < 1) (ho : 0 < o)
    (hf : f ∈ Ico 0 1) :
    kellyGrowth p o f = kellyGrowth p o (kellyFraction p o) ↔ f = kellyFraction p o := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [h]⟩
  exact (kellyGrowth_lt_kellyFraction hp ho hf hne).ne h

/-- For `p < 1` and positive odds `o`, `kellyFraction p o` is a maximizer of `kellyGrowth p o`
on `[0, 1)`. -/
theorem isMaxOn_kellyGrowth {p o : ℝ} (hp : p < 1) (ho : 0 < o) :
    IsMaxOn (kellyGrowth p o) (Ico 0 1) (kellyFraction p o) :=
  fun _ hf ↦ kellyGrowth_le_kellyFraction hp ho hf

/-- For `p < 1` and positive odds `o`, `kellyGrowth p o (kellyFraction p o)` is the greatest value
attained by `kellyGrowth p o` on `[0, 1)`. -/
theorem isGreatest_kellyGrowth_image {p o : ℝ} (hp : p < 1) (ho : 0 < o) :
    IsGreatest (kellyGrowth p o '' Ico 0 1) (kellyGrowth p o (kellyFraction p o)) :=
  ⟨mem_image_of_mem _ (kellyFraction_mem_Ico hp ho.le), by
    rintro _ ⟨f, hf, rfl⟩
    exact kellyGrowth_le_kellyFraction hp ho hf⟩

/-- **Kelly's criterion.** For `p < 1` and positive odds `o`, the Kelly fraction
`kellyFraction p o = max 0 (p - (1 - p) / o)` lies in `[0, 1)`, maximizes `kellyGrowth p o` over
`[0, 1)`, and is the unique maximizer there. -/
theorem kelly_isGreatest {p o : ℝ} (hp : p < 1) (ho : 0 < o) :
    kellyFraction p o ∈ Ico 0 1 ∧
      IsMaxOn (kellyGrowth p o) (Ico 0 1) (kellyFraction p o) ∧
      ∀ f ∈ Ico 0 1, kellyGrowth p o f = kellyGrowth p o (kellyFraction p o) →
        f = kellyFraction p o :=
  ⟨kellyFraction_mem_Ico hp ho.le, isMaxOn_kellyGrowth hp ho,
    fun _ hf ↦ (kellyGrowth_eq_kellyFraction_iff hp ho hf).1⟩

/-! ### Optimal growth rate, binary entropy, and monotonicity -/

/-- On an unfavorable or fair bet with positive odds, the optimal growth rate is `0`. -/
theorem kellyGrowth_kellyFraction_of_le {p o : ℝ} (ho : 0 < o) (h : p * (1 + o) ≤ 1) :
    kellyGrowth p o (kellyFraction p o) = 0 := by
  rw [(kellyFraction_eq_zero_iff ho).2 h, kellyGrowth_zero]

/-- Closed-form optimal growth rate on a fair or favorable bet with positive odds. -/
theorem kellyGrowth_kellyFraction_of_le_mul {p o : ℝ} (ho : 0 < o) (hfav : 1 ≤ p * (1 + o)) :
    kellyGrowth p o (kellyFraction p o) =
      p * Real.log (p * (1 + o)) + (1 - p) * Real.log ((1 - p) * (1 + o) / o) := by
  rw [kellyFraction_eq_sub_div ho.le hfav, kellyGrowth_def]
  have h1 : 1 + o * (p - (1 - p) / o) = p * (1 + o) := by
    field_simp [ho.ne']
    ring
  have h2 : 1 - (p - (1 - p) / o) = (1 - p) * (1 + o) / o := by
    field_simp [ho.ne']
    ring
  rw [h1, h2]

/-- Binary-entropy identity for the optimal Kelly growth rate on a fair or favorable bet:
`kellyGrowth p o (kellyFraction p o) = Real.log (1 + o) - (1 - p) * Real.log o - Real.binEntropy p`
(equivalently, the Kullback-Leibler divergence between `Bern(p)` and `Bern(1 / (1 + o))`). -/
theorem kellyGrowth_kellyFraction_eq_sub_binEntropy {p o : ℝ} (ho : 0 < o)
    (hfav : 1 ≤ p * (1 + o)) :
    kellyGrowth p o (kellyFraction p o) =
      Real.log (1 + o) - (1 - p) * Real.log o - Real.binEntropy p := by
  rw [kellyGrowth_kellyFraction_of_le_mul ho hfav,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have h1o : 0 < 1 + o := by linarith
  have hp : 0 < p := by nlinarith
  rw [Real.log_mul hp.ne' h1o.ne']
  rcases eq_or_ne p 1 with rfl | hp1
  · simp
  · have h1p : 1 - p ≠ 0 := sub_ne_zero.2 hp1.symm
    rw [Real.log_div (mul_ne_zero h1p h1o.ne') ho.ne', Real.log_mul h1p h1o.ne']
    ring

/-- For an even-money favorable bet (`o = 1`, `1 / 2 ≤ p`), the optimal Kelly growth rate is
`Real.log 2 - Real.binEntropy p`. -/
theorem kellyGrowth_kellyFraction_one {p : ℝ} (hp : 1 / 2 ≤ p) :
    kellyGrowth p 1 (kellyFraction p 1) = Real.log 2 - Real.binEntropy p := by
  have h := kellyGrowth_kellyFraction_eq_sub_binEntropy zero_lt_one (p := p) (by linarith)
  simpa [one_add_one_eq_two] using h

/-- For `p ≤ 1` and positive odds `o`, the optimal Kelly growth rate is nonnegative. -/
theorem kellyGrowth_kellyFraction_nonneg {p o : ℝ} (hp : p ≤ 1) (ho : 0 < o) :
    0 ≤ kellyGrowth p o (kellyFraction p o) := by
  rcases hp.eq_or_lt with rfl | hlt
  · rw [kellyFraction_eq_sub_div ho.le (by linarith), sub_self, zero_div, sub_zero,
      kellyGrowth_one_left, mul_one]
    exact Real.log_nonneg (by linarith)
  · simpa only [kellyGrowth_zero] using
      kellyGrowth_le_kellyFraction hlt ho ⟨le_rfl, zero_lt_one⟩

/-- For `p ≤ 1` and positive odds `o`, the optimal Kelly growth rate is strictly positive if and
only if the bet is strictly favorable (`1 < p * (1 + o)`). -/
theorem kellyGrowth_kellyFraction_pos_iff {p o : ℝ} (hp : p ≤ 1) (ho : 0 < o) :
    0 < kellyGrowth p o (kellyFraction p o) ↔ 1 < p * (1 + o) := by
  refine ⟨fun hpos ↦ by_contra fun hle ↦ ?_, fun hfav ↦ ?_⟩
  · rw [kellyGrowth_kellyFraction_of_le ho (not_lt.1 hle)] at hpos
    exact lt_irrefl 0 hpos
  · rcases hp.eq_or_lt with rfl | hlt
    · rw [kellyFraction_eq_sub_div ho.le hfav.le, sub_self, zero_div, sub_zero,
        kellyGrowth_one_left, mul_one]
      exact Real.log_pos (by linarith)
    · have hne : (0 : ℝ) ≠ kellyFraction p o := ((kellyFraction_pos_iff ho).2 hfav).ne
      simpa only [kellyGrowth_zero] using
        kellyGrowth_lt_kellyFraction hlt ho ⟨le_rfl, zero_lt_one⟩ hne

/-- For fixed positive odds `o`, the optimal Kelly growth rate is monotone in `p` on `(-∞, 1]`. -/
theorem kellyGrowth_kellyFraction_mono_left {o : ℝ} (ho : 0 < o) :
    MonotoneOn (fun p ↦ kellyGrowth p o (kellyFraction p o)) (Iic 1) := by
  intro p₁ hp₁ p₂ hp₂ hle
  rw [mem_Iic] at hp₁ hp₂
  dsimp only
  by_cases hfav : p₁ * (1 + o) ≤ 1
  · rw [kellyGrowth_kellyFraction_of_le ho hfav]
    exact kellyGrowth_kellyFraction_nonneg hp₂ ho
  · push Not at hfav
    rcases hp₁.eq_or_lt with rfl | hp₁_lt
    · have : p₂ = 1 := le_antisymm hp₂ hle
      rw [this]
    · set f₁ := kellyFraction p₁ o
      have hf₁_pos : 0 < f₁ := (kellyFraction_pos_iff ho).2 hfav
      have hf₁_lt : f₁ < 1 := kellyFraction_lt_one hp₁_lt ho.le
      have hlog : Real.log (1 - f₁) ≤ Real.log (1 + o * f₁) :=
        Real.log_le_log (sub_pos.2 hf₁_lt) (by nlinarith)
      have hstep : kellyGrowth p₁ o f₁ ≤ kellyGrowth p₂ o f₁ := by
        simp only [kellyGrowth_def]
        nlinarith
      rcases hp₂.eq_or_lt with rfl | hp₂_lt
      · refine hstep.trans ?_
        rw [kellyGrowth_one_left,
          kellyFraction_eq_sub_div ho.le (by linarith : (1 : ℝ) ≤ 1 * (1 + o)),
          sub_self, zero_div, sub_zero, kellyGrowth_one_left, mul_one]
        exact Real.log_le_log (by nlinarith) (by nlinarith)
      · exact hstep.trans (kellyGrowth_le_kellyFraction hp₂_lt ho ⟨hf₁_pos.le, hf₁_lt⟩)

/-- For every win probability `p`, the optimal Kelly growth rate is monotone in positive odds
`o`. -/
theorem kellyGrowth_kellyFraction_mono_right (p : ℝ) :
    MonotoneOn (fun o ↦ kellyGrowth p o (kellyFraction p o)) (Ioi 0) := by
  intro o₁ ho₁ o₂ ho₂ hle
  rw [mem_Ioi] at ho₁ ho₂
  dsimp only
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [kellyGrowth_kellyFraction_of_le ho₁ (by nlinarith),
      kellyGrowth_kellyFraction_of_le ho₂ (by nlinarith)]
  · rcases lt_or_ge p 1 with hp1 | hp1
    · set f₁ := kellyFraction p o₁
      have hf₁ : f₁ ∈ Ico 0 1 := kellyFraction_mem_Ico hp1 ho₁.le
      have hstep : kellyGrowth p o₁ f₁ ≤ kellyGrowth p o₂ f₁ := by
        simp only [kellyGrowth_def]
        have hlog : Real.log (1 + o₁ * f₁) ≤ Real.log (1 + o₂ * f₁) :=
          Real.log_le_log (by nlinarith [hf₁.left]) (by nlinarith [hf₁.left])
        nlinarith
      exact hstep.trans (kellyGrowth_le_kellyFraction hp1 ho₂ hf₁)
    · rw [kellyGrowth_kellyFraction_eq_sub_binEntropy ho₁ (by nlinarith),
        kellyGrowth_kellyFraction_eq_sub_binEntropy ho₂ (by nlinarith)]
      have hlog1 : Real.log (1 + o₁) ≤ Real.log (1 + o₂) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog2 : Real.log o₁ ≤ Real.log o₂ := Real.log_le_log ho₁ hle
      nlinarith

/-! ### Fractional Kelly, overbetting, and the ruin limit -/

/-- **Fractional Kelly.** On a strictly favorable bet (`1 < p * (1 + o)`) with `p ≤ 1` and
`0 < o`, betting a fraction `c ∈ (0, 1)` of the Kelly fraction achieves strictly more than `c`
times the optimal growth rate. -/
theorem mul_kellyGrowth_lt_kellyGrowth_mul {p o c : ℝ} (hp : p ≤ 1) (ho : 0 < o)
    (hfav : 1 < p * (1 + o)) (hc₀ : 0 < c) (hc₁ : c < 1) :
    c * kellyGrowth p o (kellyFraction p o) < kellyGrowth p o (c * kellyFraction p o) := by
  have hp₀ : 0 ≤ p := by
    have : 0 < 1 + o := by linarith
    nlinarith
  rcases hp.eq_or_lt with rfl | hlt
  · have hf : kellyFraction 1 o = 1 := by
      rw [kellyFraction_eq_sub_div ho.le hfav.le]
      ring
    rw [hf, mul_one, kellyGrowth_one_left, kellyGrowth_one_left, mul_one]
    have hconc := strictConcaveOn_log_Ioi.right zero_lt_one (by linarith : (0 : ℝ) < 1 + o)
      (by linarith) (sub_pos.2 hc₁) hc₀ (sub_add_cancel 1 c)
    have hcomb : (1 - c) * 1 + c * (1 + o) = 1 + o * c := by ring
    simpa only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hcomb] using hconc
  · have hf_mem := kellyFraction_mem_Ico hlt ho.le
    have hf_ne : (0 : ℝ) ≠ kellyFraction p o := ((kellyFraction_pos_iff ho).2 hfav).ne
    have hconc := (strictConcaveOn_kellyGrowth hp₀ hlt (by linarith : (-1 : ℝ) ≤ o)).right
      ⟨le_rfl, zero_lt_one⟩ hf_mem hf_ne (sub_pos.2 hc₁) hc₀ (sub_add_cancel 1 c)
    simpa only [smul_eq_mul, mul_zero, zero_add, kellyGrowth_zero] using hconc

/-- On a strictly favorable bet (`1 < p * (1 + o)`) with `p ≤ 1` and `0 < o`, every positive
sub-Kelly fraction `c * kellyFraction p o` (`0 < c ≤ 1`) yields strictly positive growth. -/
theorem kellyGrowth_mul_kellyFraction_pos {p o c : ℝ} (hp : p ≤ 1) (ho : 0 < o)
    (hfav : 1 < p * (1 + o)) (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    0 < kellyGrowth p o (c * kellyFraction p o) := by
  rcases hc₁.eq_or_lt with rfl | hlt
  · rw [one_mul]
    exact (kellyGrowth_kellyFraction_pos_iff hp ho).2 hfav
  · have hpos : 0 < kellyGrowth p o (kellyFraction p o) :=
      (kellyGrowth_kellyFraction_pos_iff hp ho).2 hfav
    exact (mul_pos hc₀ hpos).trans (mul_kellyGrowth_lt_kellyGrowth_mul hp ho hfav hc₀ hlt)

/-- Derivative of the auxiliary double-Kelly growth function on `[0, 1 / 2)`. -/
private lemma hasDerivAt_doubleKellyAux {u : ℝ} (hu1 : 1 + 2 * u ≠ 0) (hu2 : 1 - 2 * u ≠ 0) :
    HasDerivAt
      (fun x ↦ (1 + x) / 2 * Real.log (1 + 2 * x) + (1 - x) / 2 * Real.log (1 - 2 * x))
      ((Real.log (1 + 2 * u) - Real.log (1 - 2 * u)) / 2 - 2 * u / (1 - 4 * u ^ 2)) u := by
  have ha : HasDerivAt (fun x ↦ (1 + x) / 2) (1 / 2) u := by
    simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).div_const 2
  have hb : HasDerivAt (fun x ↦ (1 - x) / 2) (-1 / 2) u := by
    simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).div_const 2
  have hc : HasDerivAt (fun x ↦ Real.log (1 + 2 * x)) (2 / (1 + 2 * u)) u := by
    simpa using (((hasDerivAt_id u).const_mul (2 : ℝ)).const_add (1 : ℝ)).log hu1
  have hd : HasDerivAt (fun x ↦ Real.log (1 - 2 * x)) (-2 / (1 - 2 * u)) u := by
    simpa using (((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub (1 : ℝ)).log hu2
  have hfac : 1 - 4 * u ^ 2 = (1 + 2 * u) * (1 - 2 * u) := by ring
  convert (ha.mul hc).add (hb.mul hd) using 1
  rw [hfac]
  field_simp [hu1, hu2]
  ring

/-- Second derivative of the auxiliary double-Kelly growth function on `[0, 1 / 2)`. -/
private lemma hasDerivAt_doubleKellyDeriv {u : ℝ} (hu1 : 1 + 2 * u ≠ 0) (hu2 : 1 - 2 * u ≠ 0) :
    HasDerivAt
      (fun x ↦ (Real.log (1 + 2 * x) - Real.log (1 - 2 * x)) / 2 - 2 * x / (1 - 4 * x ^ 2))
      (-16 * u ^ 2 / (1 - 4 * u ^ 2) ^ 2) u := by
  have hc : HasDerivAt (fun x ↦ Real.log (1 + 2 * x)) (2 / (1 + 2 * u)) u := by
    simpa using (((hasDerivAt_id u).const_mul (2 : ℝ)).const_add (1 : ℝ)).log hu1
  have hd : HasDerivAt (fun x ↦ Real.log (1 - 2 * x)) (-2 / (1 - 2 * u)) u := by
    simpa using (((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub (1 : ℝ)).log hu2
  have hfac : 1 - 4 * u ^ 2 = (1 + 2 * u) * (1 - 2 * u) := by ring
  have hsq : 1 - 4 * u ^ 2 ≠ 0 := hfac ▸ mul_ne_zero hu1 hu2
  have hden : HasDerivAt (fun x ↦ 1 - 4 * x ^ 2) (-8 * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul 4).const_sub (1 : ℝ) using 1
    ring
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  convert ((hc.sub hd).div_const 2).sub (hnum.div hden hsq) using 1
  have h1 : (2 / (1 + 2 * u) - -2 / (1 - 2 * u)) / 2 = 2 / (1 - 4 * u ^ 2) := by
    rw [hfac]; field_simp; ring
  rw [h1]; field_simp; ring

/-- **Double-Kelly destroys growth on even-money bets.** For `o = 1` and `1 / 2 < p < 3 / 4` (so
`2 * kellyFraction p 1 ∈ (0, 1)`), betting twice the Kelly fraction yields strictly negative
expected logarithmic growth. -/
theorem kellyGrowth_two_mul_kellyFraction_one_neg {p : ℝ} (hp₁ : 1 / 2 < p) (hp₂ : p < 3 / 4) :
    kellyGrowth p 1 (2 * kellyFraction p 1) < 0 := by
  let g : ℝ → ℝ := fun x ↦
    (1 + x) / 2 * Real.log (1 + 2 * x) + (1 - x) / 2 * Real.log (1 - 2 * x)
  let g' : ℝ → ℝ := fun x ↦
    (Real.log (1 + 2 * x) - Real.log (1 - 2 * x)) / 2 - 2 * x / (1 - 4 * x ^ 2)
  have hcont_g' : ContinuousOn g' (Ico 0 (1 / 2)) := fun x hx ↦
    (hasDerivAt_doubleKellyDeriv (by linarith [hx.left])
      (by linarith [hx.right])).continuousAt.continuousWithinAt
  have hanti_g' : StrictAntiOn g' (Ico 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _) hcont_g' fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have h1 : 1 + 2 * x ≠ 0 := by linarith [hx.left]
    have h2 : 1 - 2 * x ≠ 0 := by linarith [hx.right]
    rw [(hasDerivAt_doubleKellyDeriv h1 h2).deriv]
    have hsq : 0 < (1 - 4 * x ^ 2) ^ 2 := by
      have : 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) := by ring
      rw [this]
      exact sq_pos_of_pos (mul_pos (by linarith [hx.left]) (by linarith [hx.right]))
    exact div_neg_of_neg_of_pos (by nlinarith [hx.left]) hsq
  have hcont_g : ContinuousOn g (Ico 0 (1 / 2)) := fun x hx ↦
    (hasDerivAt_doubleKellyAux (by linarith [hx.left])
      (by linarith [hx.right])).continuousAt.continuousWithinAt
  have hanti_g : StrictAntiOn g (Ico 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _) hcont_g fun x hx ↦ ?_
    rw [interior_Ico] at hx
    rw [(hasDerivAt_doubleKellyAux (by linarith [hx.left]) (by linarith [hx.right])).deriv]
    have hg'0 : g' 0 = 0 := by simp [g']
    simpa only [hg'0] using hanti_g' ⟨le_rfl, by norm_num⟩ ⟨hx.left.le, hx.right⟩ hx.left
  set u := 2 * p - 1
  have hu : g u < g 0 := hanti_g ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hg0 : g 0 = 0 := by simp [g]
  have heq : kellyGrowth p 1 (2 * kellyFraction p 1) = g u := by
    rw [kellyFraction_one_of_half_le hp₁.le, kellyGrowth_def]
    simp only [g, u]
    ring_nf
  linarith

/-- **Ruin limit.** Whenever `p < 1`, the expected logarithmic growth rate tends to `-∞` as the
betting fraction approaches `1` from below. -/
theorem tendsto_kellyGrowth_nhdsLT_one {p o : ℝ} (hp : p < 1) :
    Tendsto (kellyGrowth p o) (𝓝[<] 1) atBot := by
  have hsub : Tendsto (fun f : ℝ ↦ 1 - f) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun f : ℝ ↦ 1 - f) 1 := continuousAt_const.sub continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with f hf
      exact sub_pos.2 hf
  have hlog2 : Tendsto (fun f : ℝ ↦ Real.log (1 - f)) (𝓝[<] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub
  rcases eq_or_ne o (-1) with rfl | ho
  · have heq : kellyGrowth p (-1) = fun f ↦ Real.log (1 - f) := by
      ext f
      simp only [kellyGrowth_def]
      have : 1 + (-1 : ℝ) * f = 1 - f := by ring
      rw [this]
      ring
    rw [heq]
    exact hlog2
  · have h1o : 1 + o ≠ 0 := fun h ↦ ho (by linarith)
    have hlog1 : Tendsto (fun f : ℝ ↦ p * Real.log (1 + o * f)) (𝓝[<] 1)
        (𝓝 (p * Real.log (1 + o))) := by
      have hlin : ContinuousAt (fun f : ℝ ↦ 1 + o * f) 1 :=
        continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have hlogc : ContinuousAt Real.log (1 + o * (1 : ℝ)) :=
        Real.continuousAt_log (by simpa using h1o)
      have hcont : ContinuousAt (fun f : ℝ ↦ p * Real.log (1 + o * f)) 1 :=
        continuousAt_const.mul (ContinuousAt.comp (f := fun f : ℝ ↦ 1 + o * f) hlogc hlin)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hterm2 : Tendsto (fun f : ℝ ↦ (1 - p) * Real.log (1 - f)) (𝓝[<] 1) atBot :=
      Tendsto.const_mul_atBot (sub_pos.2 hp) hlog2
    exact hlog1.add_atBot hterm2

/-- For `p < 1` and nonnegative odds `o`, overbetting sufficiently close to `1` always produces a
strictly negative growth rate. -/
theorem exists_overbet_kellyGrowth_neg {p o : ℝ} (hp : p < 1) (ho : 0 ≤ o) :
    ∃ f ∈ Ioo (kellyFraction p o) 1, kellyGrowth p o f < 0 := by
  have hlt : kellyFraction p o < 1 := kellyFraction_lt_one hp ho
  have h1 : Ioo (kellyFraction p o) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT hlt
  have h2 : {f | kellyGrowth p o f < 0} ∈ 𝓝[<] 1 :=
    (tendsto_kellyGrowth_nhdsLT_one hp).eventually (eventually_lt_atBot 0)
  exact (Filter.nonempty_of_mem (Filter.inter_mem h1 h2)).imp fun f ⟨hf1, hf2⟩ ↦ ⟨hf1, hf2⟩

/-! ### Concrete checks and sharpness examples -/

/-- Even-money coin with `p = 3 / 5`: `kellyFraction = 1 / 5`, optimal growth rate is
`log 2 - binEntropy (3 / 5)`, and growth is strictly positive. -/
example :
    kellyFraction (3 / 5) 1 = 1 / 5 ∧
      kellyGrowth (3 / 5) 1 (1 / 5) = Real.log 2 - Real.binEntropy (3 / 5) ∧
      0 < kellyGrowth (3 / 5) 1 (1 / 5) := by
  have hf : kellyFraction (3 / 5) 1 = 1 / 5 := by
    rw [kellyFraction_one_of_half_le (by norm_num)]
    norm_num
  refine ⟨hf, ?_, ?_⟩
  · rw [← hf]
    exact kellyGrowth_kellyFraction_one (by norm_num)
  · rw [← hf]
    exact (kellyGrowth_kellyFraction_pos_iff (by norm_num) zero_lt_one).2 (by norm_num)

/-- Odds `3` to `1`: `p = 3 / 10` gives `kellyFraction = 1 / 15`, while the unfavorable bet
`p = 1 / 5` gives `kellyFraction = 0`. -/
example : kellyFraction (3 / 10) 3 = 1 / 15 ∧ kellyFraction (1 / 5) 3 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [kellyFraction_eq_sub_div (by norm_num) (by norm_num)]
    norm_num
  · exact (kellyFraction_eq_zero_iff (by norm_num)).2 (by norm_num)

/-- Junk value at `f = 1`: for `p = 9 / 10` and `o = 1`, `kellyFraction = 4 / 5`, yet the junk
value `kellyGrowth (9 / 10) 1 1 = (9 / 10) * log 2` (from `Real.log 0 = 0`) strictly exceeds the
true maximum on `[0, 1)`. This confirms why `[0, 1)` excludes `1`. -/
example :
    kellyFraction (9 / 10) 1 = 4 / 5 ∧
      kellyGrowth (9 / 10) 1 (4 / 5) < kellyGrowth (9 / 10) 1 1 := by
  refine ⟨by rw [kellyFraction_one_of_half_le (by norm_num)]; norm_num, ?_⟩
  simp only [kellyGrowth_def]
  have h1 : Real.log (9 / 5 : ℝ) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log (1 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num
  linarith

/-- Sharpness of `p < 1` in `kelly_isGreatest`: at `p = 1` and `o = 1`, `kellyGrowth 1 1` is
strictly increasing on `[0, 1)` and attains no maximum there. -/
example :
    StrictMonoOn (kellyGrowth 1 1) (Ico 0 1) ∧
      ¬ ∃ f ∈ Ico 0 1, IsMaxOn (kellyGrowth 1 1) (Ico 0 1) f := by
  have hmono : StrictMonoOn (kellyGrowth 1 1) (Ico 0 1) := by
    intro x hx y _ hxy
    simp only [kellyGrowth_one_left, one_mul]
    exact Real.log_lt_log (by linarith [hx.left]) (by linarith)
  refine ⟨hmono, ?_⟩
  rintro ⟨f, hf, hmax⟩
  have hmid : (f + 1) / 2 ∈ Ico 0 1 := ⟨by linarith [hf.left], by linarith [hf.right]⟩
  have hlt := hmono hf hmid (by linarith [hf.right])
  exact not_lt_of_ge (hmax hmid) hlt

/-- Sharpness of `0 < o` in `kelly_isGreatest`: at `p = 1 / 2` and `o = 0`, `kellyFraction` is
`1 / 2` (due to `x / 0 = 0`), which achieves strictly lower growth than `f = 0`. -/
example :
    kellyFraction (1 / 2) 0 = 1 / 2 ∧
      kellyGrowth (1 / 2) 0 (kellyFraction (1 / 2) 0) < kellyGrowth (1 / 2) 0 0 := by
  have hf : kellyFraction (1 / 2) 0 = 1 / 2 := by
    simp [kellyFraction_def]
  refine ⟨hf, ?_⟩
  rw [hf, kellyGrowth_zero, kellyGrowth_def]
  have hlog : Real.log (1 - (1 / 2 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num
  linarith

/-- Sharpness of `0 ≤ p` in `concaveOn_kellyGrowth` and `strictConcaveOn_kellyGrowth`: at
`p = -1` and `o = 10`, midpoint concavity fails for `0` and `1 / 5`. -/
example : ¬ ConcaveOn ℝ (Ico 0 1) (kellyGrowth (-1) 10) := by
  intro h
  have hmid := h.right (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
    (show (1 / 5 : ℝ) ∈ Ico 0 1 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, kellyGrowth_def] at hmid
  have h1 : Real.log (81 / 200 : ℝ) = -Real.log 2 + 2 * Real.log (9 / 10) := by
    rw [show (81 / 200 : ℝ) = (9 / 10) ^ 2 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    ring
  have h2 : Real.log (16 / 75 : ℝ) = -Real.log 3 + 2 * Real.log (4 / 5) := by
    rw [show (16 / 75 : ℝ) = (4 / 5) ^ 2 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    ring
  have hcmp : 2 * Real.log (81 / 200 : ℝ) < Real.log (16 / 75 : ℝ) := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by norm_num) (by norm_num : (81 / 200 : ℝ) ^ 2 < 16 / 75)
  norm_num at hmid
  linarith

/-- Sharpness of `p ≤ 1` in `concaveOn_kellyGrowth`: at `p = 2` and `o = 1`, midpoint concavity
fails for `0` and `3 / 4`. -/
example : ¬ ConcaveOn ℝ (Ico 0 1) (kellyGrowth 2 1) := by
  intro h
  have hmid := h.right (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
    (show (3 / 4 : ℝ) ∈ Ico 0 1 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, kellyGrowth_def] at hmid
  have h1 : Real.log (121 / 40 : ℝ) = 2 * Real.log (11 / 8) - Real.log (5 / 8) := by
    rw [show (121 / 40 : ℝ) = (11 / 8) ^ 2 / (5 / 8) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    ring
  have h2 : Real.log (49 / 4 : ℝ) = 2 * Real.log (7 / 4) - Real.log (1 / 4) := by
    rw [show (49 / 4 : ℝ) = (7 / 4) ^ 2 / (1 / 4) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    ring
  have hcmp : 2 * Real.log (121 / 40 : ℝ) < Real.log (49 / 4 : ℝ) := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by norm_num) (by norm_num : (121 / 40 : ℝ) ^ 2 < 49 / 4)
  norm_num at hmid
  linarith

/-- Sharpness of `-1 ≤ o` in `concaveOn_kellyGrowth`: at `p = 1 / 2` and `o = -2`, midpoint
concavity fails for `0` and `1 / 2`. -/
example : ¬ ConcaveOn ℝ (Ico 0 1) (kellyGrowth (1 / 2) (-2)) := by
  intro h
  have hmid := h.right (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, kellyGrowth_def] at hmid
  have h1 : Real.log (3 / 8 : ℝ) = Real.log (1 / 2) + Real.log (3 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hcmp : 2 * Real.log (3 / 8 : ℝ) < Real.log (1 / 2 : ℝ) := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by norm_num) (by norm_num : (3 / 8 : ℝ) ^ 2 < 1 / 2)
  norm_num at hmid
  linarith

/-- Sharpness of `p < 1` in `strictConcaveOn_kellyGrowth`: at `p = 1` and `o = 0`, `kellyGrowth`
is identically zero on `[0, 1)`, hence not strictly concave. -/
example : ¬ StrictConcaveOn ℝ (Ico 0 1) (kellyGrowth 1 0) := by
  intro h
  have hmid := h.right (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp [kellyGrowth_def] at hmid

/-- Sharpness of `p ≤ 1` in `kellyGrowth_kellyFraction_nonneg` and
`kellyGrowth_kellyFraction_pos_iff`: at `p = 2` and `o = 1 / 10`, `1 < p * (1 + o)` holds yet
`kellyGrowth p o (kellyFraction p o) < 0`. -/
example :
    1 < (2 : ℝ) * (1 + 1 / 10) ∧ kellyGrowth 2 (1 / 10) (kellyFraction 2 (1 / 10)) < 0 := by
  refine ⟨by norm_num, ?_⟩
  have hf : kellyFraction 2 (1 / 10) = 12 := by
    rw [kellyFraction_eq_sub_div (by norm_num) (by norm_num)]
    norm_num
  rw [hf, kellyGrowth_def]
  have h1 : Real.log (11 / 25 : ℝ) = 2 * Real.log (11 / 5) - Real.log 11 := by
    rw [show (11 / 25 : ℝ) = (11 / 5) ^ 2 / 11 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    ring
  have hneg : Real.log (11 / 25 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num
  linarith

/-- Double-Kelly at `p = 3 / 5`, `o = 1` has strictly negative growth, whereas at `p = 3 / 4` the
boundary `2 * kellyFraction (3 / 4) 1 = 1` hits the junk value `(3 / 4) * log 2 > 0`. -/
example :
    kellyGrowth (3 / 5) 1 (2 * kellyFraction (3 / 5) 1) < 0 ∧
      0 < kellyGrowth (3 / 4) 1 (2 * kellyFraction (3 / 4) 1) := by
  refine ⟨kellyGrowth_two_mul_kellyFraction_one_neg (by norm_num) (by norm_num), ?_⟩
  have hf : kellyFraction (3 / 4) 1 = 1 / 2 := by
    rw [kellyFraction_one_of_half_le (by norm_num)]
    norm_num
  rw [hf, kellyGrowth_def]
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  norm_num
  linarith

end TauCeti.Finance
