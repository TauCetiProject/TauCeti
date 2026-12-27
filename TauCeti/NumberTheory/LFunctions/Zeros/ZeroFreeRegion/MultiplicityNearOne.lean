/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Complex.LocalLogDeriv

/-!
# Multiplicities of zeros near one

Let `H` be analytic on the closed disc `‖s - 2‖ ≤ 3 / 2`, with `‖H w‖ ≤ M ‖H 2‖` on its boundary
circle. This is the situation of an `L`-function, or a product of `L`-functions with their poles
removed, near `s = 1`: then `H 2` is bounded below by the Euler product, and `M` comes from a
convexity bound, typically `M = K ^ B` for an analytic conductor `K`. The general lemmas on such a
disc give, with constants that do not depend on `H` or `M`:

* if `H 2 ≠ 0`, at most `log M / log (6 / 5)` zeros with `‖ρ - 2‖ ≤ 5 / 4`, counted with
  multiplicity (`AnalyticOnNhd.finsum_analyticOrderNatAt_le_log_div_log` with radii `5 / 4` and
  `3 / 2`);
* for `‖s - 2‖ ≤ 1` and `H s ≠ 0`, `H′(s) / H(s) = ∑ m(ρ) / (s - ρ) + O(log M)`, the sum over the
  zeros `ρ` of `H` with `‖ρ - 2‖ ≤ 5 / 4`, each weighted by its order `m(ρ)`
  (`TauCeti.exists_norm_logDeriv_sub_finsum_analyticOrderNatAt_le` with radii `1`, `5 / 4` and
  `3 / 2`);
* every term `m(ρ) / (s - ρ)` with `Re ρ ≤ Re s` has nonnegative real part
  (`TauCeti.analyticOrderNatAt_mul_re_one_div_sub_nonneg`), so if the zeros of that disc other
  than `ρ` lie weakly left of `s`, then
  `m(ρ) Re (s - ρ)⁻¹ ≤ Re H′(s) / H(s) + O(log M)`
  (`TauCeti.exists_analyticOrderNatAt_mul_re_inv_sub_le`).

This file derives from the last inequality the multiplicity argument of Goldfeld, Hoffstein and
Lieman. Fix `k : ℕ`, suppose that `M = K ^ B` with `K ≥ 3`, that `H` has no zero `z` with
`‖z - 2‖ ≤ 5 / 4` and `1 < Re z`, and that `Re H′(σ) / H(σ) ≤ k / (σ - 1)` for `1 < σ ≤ 2`, as
for `H(s) = (s - 1) ^ k D(s)` when `D′(σ) / D(σ) ≤ 0` on that segment. Then there is `c > 0`,
depending only on `B` and `k`, such that every zero `ρ` of `H` with `‖ρ - 1‖ ≤ c / log K` has
order at most `k` (`TauCeti.LFunctions.exists_analyticOrderNatAt_le`). A zero of order
`m ≥ k + 1` would contribute at least `(k + 1 / 2) / δ` at `σ = 1 + δ`, with `δ` a fixed multiple
of `1 / log K`, which exceeds the bound `k / δ + O(B log K)`. So if `H = G ^ (k + 1) F` with `F`
and `G` analytic on `closedBall 2 (3 / 2)`, then `G` has no zero `ρ` with
`‖ρ - 1‖ ≤ c / log K`.

## References

* D. Goldfeld, J. Hoffstein and D. Lieman, *An effective zero-free region*, appendix to
  J. Hoffstein and P. Lockhart, *Coefficients of Maass forms and the Siegel zero*,
  Ann. of Math. 140 (1994), 177–181, pp. 179–180.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Lemma 6.3, pp. 170–171.
-/

public section

open Metric

namespace TauCeti.LFunctions

/-- At `σ = 1 + δ` with `δ > 0`, a point `ρ` with `‖ρ - 1‖ ≤ η δ`, where `η ≤ 1`, has
`Re (σ - ρ)⁻¹ ≥ (1 - η) / ((1 + η) ^ 2 δ)`. -/
private lemma div_le_re_inv_one_add_sub {δ η : ℝ} {ρ : ℂ} (hδ : 0 < δ) (hη : η ≤ 1)
    (hρ : ‖ρ - 1‖ ≤ η * δ) :
    (1 - η) / ((1 + η) ^ 2 * δ) ≤ ((((1 + δ : ℝ) : ℂ) - ρ)⁻¹).re := by
  set w : ℂ := ((1 + δ : ℝ) : ℂ) - ρ with hw_def
  have hη0 : 0 ≤ η := by nlinarith [norm_nonneg (ρ - 1)]
  have hw_re : (1 - η) * δ ≤ w.re := by
    have := Complex.re_le_norm (ρ - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    rw [hw_def, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hw_norm : ‖w‖ ≤ (1 + η) * δ := by
    have := norm_sub_le ((δ : ℂ)) (ρ - 1)
    rw [show (δ : ℂ) - (ρ - 1) = w by rw [hw_def]; push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hδ.le] at this
    linarith
  rcases eq_or_ne w 0 with hw | hw
  · rw [hw, inv_zero, Complex.zero_re]
    rw [hw, Complex.zero_re] at hw_re
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  calc (1 - η) / ((1 + η) ^ 2 * δ) = (1 - η) * δ / ((1 + η) * δ) ^ 2 := by field_simp
    _ ≤ w.re / ‖w‖ ^ 2 :=
      div_le_div₀ ((mul_nonneg (by linarith) hδ.le).trans hw_re) hw_re
        (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2)

/-- At `σ = 1 + δ`, a point `ρ` with `‖ρ - 1‖ ≤ δ / (10 (k + 1))` and a natural number `m > k`
satisfy `(k + 1 / 2) / δ ≤ m Re (σ - ρ)⁻¹`. This is the contribution of a zero of order `m` at
`ρ`. -/
private lemma add_half_div_le_mul_re_inv {k m : ℕ} {δ : ℝ} {ρ : ℂ} (hkm : k < m)
    (hρ : ‖ρ - 1‖ ≤ δ / (10 * (k + 1))) :
    ((k : ℝ) + 1 / 2) / δ ≤ m * ((((1 + δ : ℝ) : ℂ) - ρ)⁻¹).re := by
  have hδ0 : 0 ≤ δ := by
    simpa using (le_div_iff₀ (by positivity)).1 ((norm_nonneg _).trans hρ)
  rcases hδ0.eq_or_lt with rfl | hδ
  · rw [zero_div, norm_le_zero_iff, sub_eq_zero] at hρ
    simp [hρ]
  set η : ℝ := 1 / (10 * (k + 1)) with hη_def
  have hη0 : 0 < η := by positivity
  have hηk : η * k + η = 1 / 10 := by rw [hη_def]; field_simp
  have hη1 : η ≤ 1 / 10 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hre := div_le_re_inv_one_add_sub (ρ := ρ) (η := η) hδ (by linarith)
    (by rwa [hη_def, one_div_mul_eq_div])
  have hm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
  have hpoly : ((k : ℝ) + 1 / 2) * (1 + η) ^ 2 ≤ ((k : ℝ) + 1) * (1 - η) := by
    have hη2 : η ^ 2 * k + η ^ 2 = η / 10 := by linear_combination η * hηk
    nlinarith
  have hcoef : ((k : ℝ) + 1 / 2) / δ ≤ ((k : ℝ) + 1) * ((1 - η) / ((1 + η) ^ 2 * δ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hδ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpoly hδ.le]
  exact hcoef.trans (mul_le_mul hm hre (div_nonneg (by linarith) (by positivity)) (by positivity))

/-- **Multiplicities of zeros near one.** Fix a real `B` and a natural number `k`. There is
`c > 0`, depending only on `B` and `k`, with the following property. Let `K ≥ 3`, and let `H` be
analytic on `closedBall 2 (3 / 2)` with `‖H w‖ ≤ K ^ B ‖H 2‖` on `sphere 2 (3 / 2)`. Suppose `H`
has no zero `z` with `‖z - 2‖ ≤ 5 / 4` and `1 < Re z`, and `Re H′(σ) / H(σ) ≤ k / (σ - 1)` for
real `1 < σ ≤ 2`. Then `H` vanishes to order at most `k` at every point `ρ` with
`‖ρ - 1‖ ≤ c / log K` (Goldfeld, Hoffstein and Lieman). -/
theorem exists_analyticOrderNatAt_le (B : ℝ) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {H : ℂ → ℂ} {K : ℝ}, 3 ≤ K →
      AnalyticOnNhd ℂ H (closedBall 2 (3 / 2)) →
      (∀ w ∈ sphere (2 : ℂ) (3 / 2), ‖H w‖ ≤ K ^ B * ‖H 2‖) →
      (∀ z ∈ closedBall (2 : ℂ) (5 / 4), 1 < z.re → H z ≠ 0) →
      (∀ σ : ℝ, 1 < σ → σ ≤ 2 → (logDeriv H σ).re ≤ k / (σ - 1)) →
      ∀ ρ : ℂ, ‖ρ - 1‖ ≤ c / Real.log K → analyticOrderNatAt H ρ ≤ k := by
  obtain ⟨A, hA⟩ := TauCeti.exists_analyticOrderNatAt_mul_re_inv_sub_le
    (r := 1) (r' := 5 / 4) (R := 3 / 2) (by norm_num) (by norm_num)
  obtain ⟨a, ha, -, hcut⟩ := TauCeti.exists_pos_le_mul_and_mul_lt_mul_inv
    (cutoff := (1 : ℝ)) (L₀ := 1) (weight := 1 / 2) (M := |A * B| + 1)
    one_pos one_pos (by norm_num) (by positivity)
  refine ⟨a / (10 * (k + 1)), by positivity, fun {H K} hK hH hM hzero hlog ρ hρ ↦ ?_⟩
  set L := Real.log K with hL_def
  have hL : 1 ≤ L := by
    rw [hL_def, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  set δ := a / L with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨hδ1, hAB⟩ := hcut hδ hL le_rfl
  have hρ' : ‖ρ - 1‖ ≤ δ / (10 * (k + 1)) := by rwa [hδ_def, div_right_comm]
  have hρ2 : ‖ρ - 2‖ ≤ 5 / 4 := by
    have := norm_sub_le (ρ - 1) 1
    rw [show ρ - 1 - 1 = ρ - 2 by ring, norm_one] at this
    have : δ / (10 * (k + 1)) ≤ δ / 10 :=
      div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hσ2 : ‖((1 + δ : ℝ) : ℂ) - 2‖ ≤ 1 := by
    rw [show ((1 + δ : ℝ) : ℂ) - 2 = ((δ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hHσ : H ((1 + δ : ℝ) : ℂ) ≠ 0 :=
    hzero _ (mem_closedBall_iff_norm.2 (by linarith)) (by simpa using hδ)
  have key := hA hH hM hσ2 hHσ hρ2 fun w hw _ hHw ↦ by
    have : w.re ≤ 1 := not_lt.1 fun h ↦ hzero w hw h hHw
    simp only [Complex.ofReal_re]
    linarith
  rw [Real.log_rpow (by linarith), ← hL_def] at key
  have hpole := hlog (1 + δ) (by linarith) (by linarith)
  rw [add_sub_cancel_left] at hpole
  by_contra hm
  have hlower := add_half_div_le_mul_re_inv (Nat.lt_of_not_le hm) hρ'
  have hABL : A * (B * L) ≤ (|A * B| + 1) * L := by
    rw [← mul_assoc]
    nlinarith [le_abs_self (A * B)]
  have hsplit : ((k : ℝ) + 1 / 2) / δ = k / δ + 1 / 2 * δ⁻¹ := by ring
  linarith

end TauCeti.LFunctions
