/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.LocalLogDeriv
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Zeros on the disc about two and their multiplicities near one

Let `H` be analytic on the closed disc `‖s - 2‖ ≤ 3 / 2`, with `H 2 ≠ 0` and
`‖H w‖ ≤ M ‖H 2‖` on its boundary circle. This is the situation of an `L`-function, or a product
of `L`-functions with their poles removed, near `s = 1`: then `H 2` is bounded below by the Euler
product, and `M` comes from a convexity bound, typically `M = K ^ B` for an analytic conductor `K`.
This file records what Jensen's formula and Landau's local lemma give on that disc, with constants
that do not depend on `H` or `M`.

* `H` has at most `log M / log (6 / 5)` zeros in `‖ρ - 2‖ ≤ 5 / 4`, counted with multiplicity
  (`TauCeti.LFunctions.finsum_analyticOrderNatAt_le_log_div_log`).
* For `‖s - 2‖ ≤ 1` and `H s ≠ 0`, `H′(s) / H(s) = ∑ m(ρ) / (s - ρ) + O(log M)`, the sum over
  the zeros `ρ` of `H` with `‖ρ - 2‖ ≤ 5 / 4`, each weighted by its order `m(ρ)`
  (`TauCeti.LFunctions.exists_norm_logDeriv_sub_finsum_le`).
* If `H` has no zeros with real part greater than `1` in that disc, then at real `σ ≥ 1` every term
  `m(ρ) / (σ - ρ)` has nonnegative real part
  (`TauCeti.LFunctions.re_analyticOrderNatAt_div_sub_nonneg`), so for `1 < σ ≤ 3` any single zero
  `ρ` of the disc satisfies `m(ρ) Re (σ - ρ)⁻¹ ≤ Re H′(σ) / H(σ) + O(log M)`
  (`TauCeti.LFunctions.exists_analyticOrderNatAt_mul_re_inv_sub_le`).

The last inequality gives the multiplicity argument of Goldfeld, Hoffstein and Lieman. Suppose in
addition that `M = K ^ B` with `K ≥ 3`, and that `Re H′(σ) / H(σ) ≤ 2 / (σ - 1)` for
`1 < σ ≤ 2`, as for `H(s) = (s - 1)² D(s)` when `D′(σ) / D(σ) ≤ 0` on that segment. Then there
is `c > 0`, depending only on `B`, such that every zero `ρ` of `H` with `‖ρ - 1‖ ≤ c / log K` has
order at most `2` (`TauCeti.LFunctions.exists_analyticOrderNatAt_le_two`). A zero of order
`m ≥ 3` would contribute at least `3 · (90 / 121) / δ` at `σ = 1 + δ`, `δ = 10 c / log K`, which
exceeds the bound `2 / δ + O(B log K)`. So if `H = G ^ 3 F` with `F` and `G` analytic on
`closedBall 2 (3 / 2)`, then `G` has no zero in that disc.

## References

* D. Goldfeld, J. Hoffstein and D. Lieman, *An effective zero-free region*, appendix to
  J. Hoffstein and P. Lockhart, *Coefficients of Maass forms and the Siegel zero*,
  Ann. of Math. 140 (1994), 177–181, pp. 179–180.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Lemma 6.3, pp. 170–171.
-/

public section

open Metric

namespace TauCeti.LFunctions

/-- **Zero count on the disc about two.** Let `H` be analytic on `closedBall 2 (3 / 2)` with
`H 2 ≠ 0` and `‖H w‖ ≤ M ‖H 2‖` on `sphere 2 (3 / 2)`. Then the zeros `ρ` of `H` with
`‖ρ - 2‖ ≤ 5 / 4`, counted with multiplicity, number at most `log M / log (6 / 5)`. -/
theorem finsum_analyticOrderNatAt_le_log_div_log {H : ℂ → ℂ} {M : ℝ}
    (hH : AnalyticOnNhd ℂ H (closedBall 2 (3 / 2))) (hH2 : H 2 ≠ 0)
    (hM : ∀ w ∈ sphere (2 : ℂ) (3 / 2), ‖H w‖ ≤ M * ‖H 2‖) :
    ∑ᶠ ρ : {z : ℂ // ‖z - 2‖ ≤ 5 / 4 ∧ H z = 0}, (analyticOrderNatAt H ρ.val : ℝ) ≤
      Real.log M / Real.log (6 / 5) := by
  have h := hH.sum_divisor_le_log_div_log (r := 5 / 4) (by norm_num) (by norm_num) hH2 hM
  have hfin := (MeromorphicOn.divisor H (closedBall (2 : ℂ) (5 / 4))).finiteSupport
    (isCompact_closedBall _ _)
  have hcast : ((∑ᶠ ρ, MeromorphicOn.divisor H (closedBall (2 : ℂ) (5 / 4)) ρ : ℤ) : ℝ) =
      ∑ᶠ ρ, (MeromorphicOn.divisor H (closedBall (2 : ℂ) (5 / 4)) ρ : ℝ) :=
    map_finsum (Int.castRingHom ℝ) hfin
  have hH' : AnalyticOnNhd ℂ H (closedBall 2 (5 / 4)) :=
    hH.mono (closedBall_subset_closedBall (by norm_num))
  have hsum := hH'.finsum_subtype_eq_finsum_divisor (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at hsum
  rw [hsum, ← hcast]
  convert h using 3
  norm_num

/-- **The logarithmic derivative on the disc about two.** There is an absolute constant `A` with
the following property. Let `H` be analytic on `closedBall 2 (3 / 2)` with `H 2 ≠ 0` and
`‖H w‖ ≤ M ‖H 2‖` on `sphere 2 (3 / 2)`. Then at every `s` with `‖s - 2‖ ≤ 1` and `H s ≠ 0`,
`H′(s) / H(s)` differs from `∑ m(ρ) / (s - ρ)` by at most `A log M`, the sum running over the
zeros `ρ` of `H` with `‖ρ - 2‖ ≤ 5 / 4`, each weighted by its order `m(ρ)`. -/
theorem exists_norm_logDeriv_sub_finsum_le :
    ∃ A : ℝ, ∀ {H : ℂ → ℂ} {M : ℝ} {s : ℂ}, AnalyticOnNhd ℂ H (closedBall 2 (3 / 2)) →
      H 2 ≠ 0 → (∀ w ∈ sphere (2 : ℂ) (3 / 2), ‖H w‖ ≤ M * ‖H 2‖) → ‖s - 2‖ ≤ 1 → H s ≠ 0 →
      ‖logDeriv H s - ∑ᶠ ρ : {z : ℂ // ‖z - 2‖ ≤ 5 / 4 ∧ H z = 0},
          (analyticOrderNatAt H ρ.val : ℂ) / (s - ρ.val)‖ ≤ A * Real.log M := by
  obtain ⟨A, hA⟩ := TauCeti.exists_norm_logDeriv_sub_finsum_divisor_le
    (r := 1) (r' := 5 / 4) (R := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨A, fun {H M s} hH hH2 hM hs hHs ↦ ?_⟩
  have hsum : ∑ᶠ ρ : {z : ℂ // ‖z - 2‖ ≤ 5 / 4 ∧ H z = 0},
      (analyticOrderNatAt H ρ.val : ℂ) / (s - ρ.val) =
        ∑ᶠ ρ, (MeromorphicOn.divisor H (closedBall (2 : ℂ) (5 / 4)) ρ : ℂ) / (s - ρ) := by
    simpa only [div_eq_mul_inv] using
      (hH.mono (closedBall_subset_closedBall (by norm_num))).finsum_subtype_eq_finsum_divisor
        (fun ρ ↦ (s - ρ)⁻¹)
  rw [hsum]
  exact hA hH hM hH2 hs hHs

/-- **The terms of the expansion at real points.** If `H` has no zero `z` with `‖z - 2‖ ≤ 5 / 4`
and `1 < Re z`, then at real `σ ≥ 1` every term `m(ρ) / (σ - ρ)` of the sum over the zeros `ρ` of
`H` with `‖ρ - 2‖ ≤ 5 / 4`, of order `m(ρ)`, has nonnegative real part. -/
theorem re_analyticOrderNatAt_div_sub_nonneg {H : ℂ → ℂ}
    (hzero : ∀ z ∈ closedBall (2 : ℂ) (5 / 4), 1 < z.re → H z ≠ 0) {σ : ℝ} (hσ : 1 ≤ σ)
    (ρ : {z : ℂ // ‖z - 2‖ ≤ 5 / 4 ∧ H z = 0}) :
    0 ≤ ((analyticOrderNatAt H ρ.val : ℂ) / (σ - ρ.val)).re := by
  have hρ : ρ.val.re ≤ 1 := not_lt.1 fun h ↦
    hzero ρ.val (by rw [mem_closedBall, dist_eq_norm]; exact ρ.prop.left) h ρ.prop.right
  rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  exact mul_nonneg (Nat.cast_nonneg _)
    (Complex.inv_re_nonneg.2 (by rw [Complex.sub_re, Complex.ofReal_re]; linarith))

/-- **A retained zero on the disc about two.** There is an absolute constant `A` with the
following property. Let `H` be analytic on `closedBall 2 (3 / 2)` with `H 2 ≠ 0` and
`‖H w‖ ≤ M ‖H 2‖` on `sphere 2 (3 / 2)`, and suppose `H` has no zero `z` with
`‖z - 2‖ ≤ 5 / 4` and `1 < Re z`. Then for real `σ` with `1 < σ ≤ 3`, every zero `ρ` of `H` in
the disc of the expansion has a nonnegative term `m(ρ) / (σ - ρ)`, so any single point `ρ` with
`‖ρ - 2‖ ≤ 5 / 4`, of order `m(ρ)`, satisfies
`m(ρ) Re (σ - ρ)⁻¹ ≤ Re H′(σ) / H(σ) + A log M`. -/
theorem exists_analyticOrderNatAt_mul_re_inv_sub_le :
    ∃ A : ℝ, ∀ {H : ℂ → ℂ} {M σ : ℝ} {ρ : ℂ}, AnalyticOnNhd ℂ H (closedBall 2 (3 / 2)) →
      H 2 ≠ 0 → (∀ w ∈ sphere (2 : ℂ) (3 / 2), ‖H w‖ ≤ M * ‖H 2‖) →
      (∀ z ∈ closedBall (2 : ℂ) (5 / 4), 1 < z.re → H z ≠ 0) → 1 < σ → σ ≤ 3 →
      ‖ρ - 2‖ ≤ 5 / 4 →
      analyticOrderNatAt H ρ * (((σ : ℂ) - ρ)⁻¹).re ≤ (logDeriv H σ).re + A * Real.log M := by
  obtain ⟨A, hA⟩ := TauCeti.exists_norm_logDeriv_sub_finsum_divisor_le
    (r := 1) (r' := 5 / 4) (R := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨A, fun {H M σ ρ} hH hH2 hM hzero hσ₁ hσ₃ hρ ↦ ?_⟩
  have hH' : AnalyticOnNhd ℂ H (closedBall 2 (5 / 4)) :=
    hH.mono (closedBall_subset_closedBall (by norm_num))
  have hσ2 : ‖(σ : ℂ) - 2‖ ≤ 1 := by
    rw [show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hσmem : (σ : ℂ) ∈ closedBall (2 : ℂ) (5 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hHσ : H σ ≠ 0 := hzero _ hσmem (by simpa using hσ₁)
  have hρmem : ρ ∈ closedBall (2 : ℂ) (5 / 4) := by
    rwa [mem_closedBall, dist_eq_norm]
  have key := hH'.neg_re_logDeriv_add_sum_divisor_le_of_norm_le
    ((MeromorphicOn.divisor H _).finiteSupport (isCompact_closedBall _ _)) {ρ}
    (fun z hz _ hHz ↦ by
      have : z.re ≤ 1 := not_lt.1 fun h ↦ hzero z hz h hHz
      simp only [Complex.ofReal_re]
      linarith)
    (hA hH hM hH2 hσ2 hHσ)
  rw [Finset.sum_singleton,
    hH'.meromorphicOn.divisor_eq_analyticOrderNatAt (hH' ρ hρmem) hρmem, Int.cast_natCast] at key
  linarith

/-- If the relative bound on `sphere 2 (3 / 2)` holds with `H 2 = 0`, then `H` vanishes on the
open disc, so its order there is `0` by convention. -/
private lemma analyticOrderNatAt_eq_zero_of_eq_zero {H : ℂ → ℂ} {M : ℝ} {ρ : ℂ}
    (hH : AnalyticOnNhd ℂ H (closedBall 2 (3 / 2)))
    (hM : ∀ w ∈ sphere (2 : ℂ) (3 / 2), ‖H w‖ ≤ M * ‖H 2‖) (hH2 : H 2 = 0)
    (hρ : ρ ∈ ball (2 : ℂ) (3 / 2)) :
    analyticOrderNatAt H ρ = 0 := by
  have hball (z : ℂ) (hz : z ∈ ball (2 : ℂ) (3 / 2)) : H z = 0 := by
    have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hH.differentiableOn.diffContOnCl_ball subset_rfl) (C := 0) (fun w hw ↦ by
        rw [frontier_ball _ (by norm_num)] at hw
        simpa [hH2] using hM w hw) (subset_closure hz)
    simpa using this
  have htop : analyticOrderAt H ρ = ⊤ :=
    analyticOrderAt_eq_top.2 (Filter.eventually_of_mem (isOpen_ball.mem_nhds hρ) hball)
  simp [analyticOrderNatAt, htop]

/-- At `σ = 1 + δ`, a point `ρ` with `‖ρ - 1‖ ≤ δ / 10` has `Re (σ - ρ)⁻¹ ≥ (90 / 121) / δ`. -/
private lemma div_le_re_inv_one_add_sub {δ : ℝ} {ρ : ℂ} (hδ : 0 < δ) (hρ : ‖ρ - 1‖ ≤ δ / 10) :
    90 / 121 / δ ≤ ((((1 + δ : ℝ) : ℂ) - ρ)⁻¹).re := by
  set w : ℂ := ((1 + δ : ℝ) : ℂ) - ρ with hw_def
  have hre_ρ : ρ.re - 1 ≤ δ / 10 := by
    have := Complex.re_le_norm (ρ - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have hw_re : 9 / 10 * δ ≤ w.re := by
    rw [hw_def, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hw_norm : ‖w‖ ≤ 11 / 10 * δ := by
    have := norm_sub_le ((δ : ℂ)) (ρ - 1)
    rw [show (δ : ℂ) - (ρ - 1) = w by rw [hw_def]; push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hδ.le] at this
    linarith
  have hw_pos : 0 < ‖w‖ := (norm_pos_iff).2 fun h ↦ by
    rw [h, Complex.zero_re] at hw_re
    linarith
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  calc 90 / 121 / δ = 9 / 10 * δ / (11 / 10 * δ) ^ 2 := by field_simp; ring
    _ ≤ w.re / ‖w‖ ^ 2 :=
      div_le_div₀ (by linarith) hw_re (by positivity) (pow_le_pow_left₀ hw_pos.le hw_norm 2)

/-- **Multiplicities of zeros near one.** Fix a real `B`. There is `c > 0`, depending only on
`B`, with the following property. Let `K ≥ 3`, and let `H` be analytic on `closedBall 2 (3 / 2)`
with `‖H w‖ ≤ K ^ B ‖H 2‖` on `sphere 2 (3 / 2)`. Suppose `H` has no zero `z` with
`‖z - 2‖ ≤ 5 / 4` and `1 < Re z`, and `Re H′(σ) / H(σ) ≤ 2 / (σ - 1)` for real `1 < σ ≤ 2`.
Then `H` vanishes to order at most `2` at every point `ρ` with `‖ρ - 1‖ ≤ c / log K`
(Goldfeld, Hoffstein and Lieman). -/
theorem exists_analyticOrderNatAt_le_two (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {H : ℂ → ℂ} {K : ℝ}, 3 ≤ K →
      AnalyticOnNhd ℂ H (closedBall 2 (3 / 2)) →
      (∀ w ∈ sphere (2 : ℂ) (3 / 2), ‖H w‖ ≤ K ^ B * ‖H 2‖) →
      (∀ z ∈ closedBall (2 : ℂ) (5 / 4), 1 < z.re → H z ≠ 0) →
      (∀ σ : ℝ, 1 < σ → σ ≤ 2 → (logDeriv H σ).re ≤ 2 / (σ - 1)) →
      ∀ ρ : ℂ, ‖ρ - 1‖ ≤ c / Real.log K → analyticOrderNatAt H ρ ≤ 2 := by
  obtain ⟨A, hA⟩ := exists_analyticOrderNatAt_mul_re_inv_sub_le
  set a : ℝ := 1 / (20 * (|A * B| + 1)) with ha_def
  have ha : 0 < a := by positivity
  have ha20 : a ≤ 1 / 20 := by
    rw [ha_def]
    gcongr
    linarith [abs_nonneg (A * B)]
  have haAB : |A * B| * a ≤ 1 / 20 := by
    rw [ha_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg (A * B)]
  refine ⟨a / 10, by positivity, fun {H K} hK hH hM hzero hlog ρ hρ ↦ ?_⟩
  set L := Real.log K with hL_def
  have hL : 1 ≤ L := by
    rw [hL_def, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  set δ := a / L with hδ_def
  have hδ : 0 < δ := by positivity
  have hδ20 : δ ≤ 1 / 20 := (div_le_self ha.le hL).trans ha20
  have hLδ : L * δ = a := by
    rw [hδ_def]
    field_simp
  have hρ' : ‖ρ - 1‖ ≤ δ / 10 := by rwa [hδ_def, div_right_comm]
  have hρ2 : ‖ρ - 2‖ ≤ 5 / 4 := by
    have := norm_sub_le (ρ - 1) 1
    rw [show ρ - 1 - 1 = ρ - 2 by ring, norm_one] at this
    linarith
  by_cases hH2 : H 2 = 0
  · exact (analyticOrderNatAt_eq_zero_of_eq_zero hH hM hH2 (by
      rw [mem_ball, dist_eq_norm]
      linarith)).trans_le (Nat.zero_le 2)
  have key := hA hH hH2 hM hzero (σ := 1 + δ) (by linarith) (by linarith) hρ2
  rw [Real.log_rpow (by linarith)] at key
  have hpole := hlog (1 + δ) (by linarith) (by linarith)
  rw [add_sub_cancel_left] at hpole
  have hre := div_le_re_inv_one_add_sub hδ hρ'
  by_contra hm
  have hm3 : (3 : ℝ) ≤ analyticOrderNatAt H ρ := by
    exact_mod_cast (Nat.lt_of_not_le hm : 2 < analyticOrderNatAt H ρ)
  have hlower : 3 * (90 / 121 / δ) ≤
      analyticOrderNatAt H ρ * ((((1 + δ : ℝ) : ℂ) - ρ)⁻¹).re :=
    mul_le_mul hm3 hre (by positivity) (by positivity)
  have hmain : 270 / 121 / δ ≤ 2 / δ + A * (B * L) := by
    have : 3 * (90 / 121 / δ) = 270 / 121 / δ := by ring
    linarith
  have hfinal : 28 / 121 ≤ A * B * a := by
    have h := mul_le_mul_of_nonneg_right hmain hδ.le
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', div_mul_cancel₀ _ hδ.ne',
      show A * (B * L) * δ = A * B * (L * δ) by ring, hLδ] at h
    linarith
  linarith [le_abs_self (A * B), mul_le_mul_of_nonneg_right (le_abs_self (A * B)) ha.le]

end TauCeti.LFunctions
