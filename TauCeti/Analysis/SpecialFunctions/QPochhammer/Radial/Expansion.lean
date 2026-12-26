/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import TauCeti.Analysis.SpecialFunctions.QPochhammer.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy

/-!
# The asymptotic expansion of the infinite q-Pochhammer product as `q → 1`

For `w` in a compact subset of `ℂ ∖ [1, ∞)`, a complex shift `s` and `ε → 0⁺`, the logarithm
`∑ⱼ Log (1 - exp (-ε (j + s)) w)` of the infinite q-Pochhammer product
`(exp (-ε s) w; exp (-ε))_∞` has the asymptotic expansion

`∑ᵣ (-ε) ^ (r - 1) Bᵣ(s) / r! Li_{2 - r}(w) = -Li₂(w) / ε - (s - 1 / 2) Log (1 - w) + O(ε)`,

where `Bᵣ` is the Bernoulli polynomial and `Li_{2 - r}` the principal polylogarithm
`TauCeti.Polylog.polylog (2 - r)`. For `s = 0` this is the Euler–Maclaurin formula for
`t ↦ Log (1 - exp (-ε t) w)`. Taylor's formula in the shift turns the Bernoulli numbers into
Bernoulli polynomials.

## Main results

* `TauCeti.exists_norm_logQPochhammerInf_exp_neg_mul_sub_sum_le`: the expansion to any order `J`,
  with an error `O(ε ^ J (1 + ‖s‖) ^ (J + 1))` that is uniform in `ε`, `s` and `w` as long as the
  path from `w` to `exp (-ε s) w` stays in a fixed compact subset of `ℂ ∖ [1, ∞)`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Lemma 2.1 and equations (4)–(5).
-/

public section

open Filter Finset Set
open scoped Topology Nat

namespace TauCeti

open Polylog

variable {K : Set ℂ} {w : ℂ} {ε : ℝ}

/-- If `ζ ^ n = 1` with `n ≠ 0`, then the base `ζ exp (-ε / n)` lies in the open unit disc for
every `ε > 0`. It tends radially to `ζ` as `ε → 0⁺`. -/
theorem norm_mul_exp_neg_div_lt_one {n : ℕ} {ζ : ℂ} (hζ : ζ ^ n = 1) (hn : n ≠ 0) (hε : 0 < ε) :
    ‖ζ * (Real.exp (-(ε / n)) : ℂ)‖ < 1 := by
  have : 0 < ε / n := div_pos hε (by positivity)
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ hn, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.2 (by linarith)

/-! ### The Euler–Maclaurin formula -/

private theorem exp_neg_mul_mem_Icc {x : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    Real.exp (-ε * x) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith)⟩

/-- The `i`-th derivative of `x ↦ Li₁(exp (-ε x) w)`. -/
private noncomputable def radialDeriv (w : ℂ) (ε : ℝ) (i : ℕ) (x : ℝ) : ℂ :=
  (-ε : ℂ) ^ i * polylog (1 - i) ((Real.exp (-ε * x) : ℂ) * w)

private theorem radialDeriv_zero (w : ℂ) (ε x : ℝ) :
    radialDeriv w ε 0 x = polylog 1 ((Real.exp (-ε * x) : ℂ) * w) := by
  simp [radialDeriv]

private theorem hasDerivAt_radialDeriv (hw : 1 - w ∈ Complex.slitPlane) (hε : 0 ≤ ε) (i : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (radialDeriv w ε i) (radialDeriv w ε (i + 1) x) x := by
  refine ((hasDerivAt_polylog_exp_mul (1 - i) (Complex.one_sub_ofReal_mul_mem_slitPlane hw
    (exp_neg_mul_mem_Icc hε hx))).const_mul ((-ε : ℂ) ^ i)).congr_deriv ?_
  simp only [radialDeriv, pow_succ]
  push_cast
  rw [sub_sub]
  ring

private theorem continuousOn_radialDeriv (hw : 1 - w ∈ Complex.slitPlane) (hε : 0 ≤ ε) (i : ℕ) :
    ContinuousOn (radialDeriv w ε i) (Ici 0) :=
  fun _ hx ↦ (hasDerivAt_radialDeriv hw hε i hx).continuousAt.continuousWithinAt

/-- The integral of the last derivative in the Euler–Maclaurin formula of order `k + 1` is
`O(ε ^ k)`. -/
private theorem integral_norm_radialDeriv_le {M : ℝ} (hε : 0 ≤ ε) (k : ℕ)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖polylog (1 - (k + 1 : ℕ)) ((t : ℂ) * w)‖ ≤ M * t) (N : ℕ) :
    ∫ x in (0 : ℝ)..N, ‖radialDeriv w ε (k + 1) x‖ ≤ M * ε ^ k := by
  have hM₀ : 0 ≤ M := by simpa using (norm_nonneg _).trans (hM 1 (by simp))
  have hE (x : ℝ) : HasDerivAt (fun x ↦ -(M * ε ^ k * Real.exp (-ε * x)))
      (M * ε ^ (k + 1) * Real.exp (-ε * x)) x := by
    refine ((((hasDerivAt_id x).const_mul (-ε)).exp).const_mul (M * ε ^ k)).neg.congr_deriv ?_
    simp only [id_eq]
    ring
  have hEc : Continuous fun x : ℝ ↦ M * ε ^ (k + 1) * Real.exp (-ε * x) := by fun_prop
  refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le N.cast_nonneg
    (Eventually.of_forall fun x hx ↦ ?_) (hEc.intervalIntegrable 0 N)).trans ?_)
  · rw [norm_norm, radialDeriv, norm_mul, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hε]
    exact (mul_le_mul_of_nonneg_left (hM _ (exp_neg_mul_mem_Icc hε hx.1.le))
      (by positivity)).trans_eq (by ring)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hE x)
      (hEc.intervalIntegrable 0 N)]
    have : 0 ≤ M * ε ^ k * Real.exp (-ε * N) := by positivity
    simpa using this

private theorem tendsto_polylog_exp_neg_mul (hε : 0 < ε) (n : ℤ) (w : ℂ) :
    Tendsto (fun N : ℕ ↦ polylog n ((Real.exp (-ε * N) : ℂ) * w)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ ↦ (Real.exp (-ε * N) : ℂ) * w) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hε))
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp this).mul_const w
  simpa [Function.comp_def] using
    (differentiableAt_polylog n (z := 0) (by simp)).continuousAt.tendsto.comp h

/-- The terms of the Euler–Maclaurin formula at the endpoint `0`. -/
private theorem sum_range_bernoulli_mul_polylog_eq (w : ℂ) (ε : ℝ) (k : ℕ) :
    ∑ r ∈ range (k + 2), (-ε : ℂ) ^ (r - 1 : ℤ) / r ! * bernoulli r * polylog (2 - r) w =
      -(polylog 2 w / ε + ∑ i ∈ Finset.Icc 1 (k + 1),
        (bernoulliFun i 0 / i ! : ℝ) • (0 - radialDeriv w ε (i - 1) 0)) := by
  rw [sum_range_succ', ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  have hterm (i : ℕ) : (bernoulliFun (1 + i) 0 / (1 + i)! : ℝ) •
      (0 - radialDeriv w ε (1 + i - 1) 0) = -((-ε : ℂ) ^ ((i + 1 : ℕ) - 1 : ℤ) / (i + 1)! *
        bernoulli (i + 1) * polylog (2 - (i + 1 : ℕ)) w) := by
    have h1 : ((i + 1 : ℕ) : ℤ) - 1 = i := by omega
    have h2 : (2 : ℤ) - (i + 1 : ℕ) = 1 - i := by omega
    rw [h1, h2, add_comm 1 i, Nat.add_sub_cancel, bernoulliFun_eval_zero, Complex.real_smul,
      radialDeriv, zpow_natCast]
    simp
    ring
  simp only [hterm, Order.succ_eq_add_one, Nat.add_sub_cancel, sum_neg_distrib]
  simp [div_eq_mul_inv]
  ring

/-- The unshifted expansion: `∑ⱼ Log (1 - exp (-ε j) w)` agrees with
`∑_{r ≤ k + 1} (-ε) ^ (r - 1) Bᵣ / r! Li_{2 - r}(w)` up to `O(ε ^ k)`, uniformly in `w ∈ K`. -/
private theorem exists_norm_logQPochhammerInf_exp_neg_sub_le (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) (k : ℕ) :
    ∃ C, ∀ w ∈ K, ∀ ε > (0 : ℝ),
      ‖logQPochhammerInf w (Real.exp (-ε)) - ∑ r ∈ range (k + 2),
        (-ε : ℂ) ^ (r - 1 : ℤ) / r ! * bernoulli r * polylog (2 - r) w‖ ≤ C * ε ^ k := by
  obtain ⟨M, hM⟩ := exists_norm_polylog_ofReal_mul_le (1 - (k + 1 : ℕ)) hK hKΩ
  set D : ℝ := (⨆ v : Icc (0 : ℝ) 1, |bernoulliFun (k + 1) v|) / (k + 1)!
  have hD₀ : 0 ≤ D := div_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _) (by positivity)
  refine ⟨D * M, fun w hw ε hε ↦ ?_⟩
  have hq : ‖(Real.exp (-ε) : ℂ)‖ < 1 := by
    simpa using norm_mul_exp_neg_div_lt_one (one_pow 1) one_ne_zero hε
  have hEM (N : ℕ) := (norm_sum_range_add_sub_eulerMaclaurin_le_of_hasDerivAt
    (g := radialDeriv w ε) (a := 0) (θ := 0) (M := N) (k := k + 1) (by simp) (by omega)
    (fun i _ ↦ (continuousOn_radialDeriv (hKΩ hw) hε.le i).mono Icc_subset_Ici_self)
    (fun i _ x hx ↦ hasDerivAt_radialDeriv (hKΩ hw) hε.le i hx.1.le)
    (((continuousOn_radialDeriv (hKΩ hw) hε.le (k + 1)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (by simp))).trans
    (mul_le_mul_of_nonneg_left
      (by simpa using integral_norm_radialDeriv_le hε.le k (hM w hw) N) hD₀)
  have hsum : Tendsto (fun N : ℕ ↦ ∑ j ∈ range N, radialDeriv w ε 0 (0 + j + 0)) atTop
      (𝓝 (-logQPochhammerInf w (Real.exp (-ε)))) := by
    have h := (summable_log_one_sub_mul_pow hq w).hasSum.neg.tendsto_sum_nat
    rw [← logQPochhammerInf_def] at h
    refine h.congr fun N ↦ sum_congr rfl fun j _ ↦ ?_
    rw [zero_add, add_zero, radialDeriv_zero, polylog_one, mul_comm (-ε), Real.exp_natCast_mul,
      Complex.ofReal_pow, mul_comm w]
  -- `x ↦ -Li₂(exp (-ε x) w) / ε` is an antiderivative of `x ↦ Li₁(exp (-ε x) w)`.
  have hprim (N : ℕ) : ∫ x in (0 : ℝ)..N, radialDeriv w ε 0 x =
      (polylog 2 w - polylog 2 ((Real.exp (-ε * N) : ℂ) * w)) / ε := by
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hN : uIcc (0 : ℝ) N ⊆ Ici 0 := by
      rw [Set.uIcc_of_le N.cast_nonneg]
      exact Icc_subset_Ici_self
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ -(polylog 2 ((Real.exp (-ε * x) : ℂ) * w) / ε)) (fun x hx ↦ ?_)
      ((continuousOn_radialDeriv (hKΩ hw) hε.le 0).mono hN).intervalIntegrable]
    · simp
      ring
    · refine ((hasDerivAt_polylog_exp_mul 2 (Complex.one_sub_ofReal_mul_mem_slitPlane (hKΩ hw)
        (exp_neg_mul_mem_Icc hε.le (hN hx)))).div_const (ε : ℂ)).neg.congr_deriv ?_
      rw [radialDeriv_zero]
      push_cast
      field_simp
  have hint : Tendsto (fun N : ℕ ↦ ∫ x in (0 : ℝ)..0 + N, radialDeriv w ε 0 x) atTop
      (𝓝 (polylog 2 w / ε)) := by
    simp only [zero_add, hprim]
    simpa using (tendsto_const_nhds.sub (tendsto_polylog_exp_neg_mul hε 2 w)).div_const (ε : ℂ)
  have hbdry (i : ℕ) : Tendsto (fun N : ℕ ↦ radialDeriv w ε i (0 + N)) atTop (𝓝 0) := by
    simpa [radialDeriv] using (tendsto_polylog_exp_neg_mul hε (1 - i) w).const_mul ((-ε : ℂ) ^ i)
  have hlimit := (hsum.sub (hint.add (tendsto_finsetSum (Finset.Icc 1 (k + 1)) fun i _ ↦
    ((hbdry (i - 1)).sub_const (radialDeriv w ε (i - 1) 0)).const_smul
      (bernoulliFun i 0 / i !)))).norm
  rw [sum_range_bernoulli_mul_polylog_eq, ← norm_neg, neg_sub', neg_neg, mul_assoc]
  exact le_of_tendsto hlimit (Eventually.of_forall hEM)

/-! ### Complex shifts -/

/-- The terms of order less than `n` in the expansion with a shift `s`, sorted by the Bernoulli
numbers of the unshifted expansion. -/
private theorem sum_range_bernoulli_eq (hε : ε ≠ 0) (s w : ℂ) (n : ℕ) :
    ∑ p ∈ range n, (-ε : ℂ) ^ (p - 1 : ℤ) / p ! *
        Polynomial.aeval s (Polynomial.bernoulli p) * polylog (2 - p) w =
      ∑ r ∈ range n, (-ε : ℂ) ^ (r - 1 : ℤ) / r ! * bernoulli r *
        ∑ l ∈ range (n - r), (-(ε * s)) ^ l / l ! * polylog (2 - r - l) w := by
  simp only [mul_sum]
  rw [← sum_range_diag_flip n fun r l ↦ (-ε : ℂ) ^ (r - 1 : ℤ) / r ! * bernoulli r *
    ((-(ε * s)) ^ l / l ! * polylog (2 - r - l) w)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.bernoulli, map_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr : r ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have hp : (2 : ℤ) - r - (p - r : ℕ) = 2 - p := by omega
  have hz : (-ε : ℂ) ^ (p - 1 : ℤ) = (-ε : ℂ) ^ (r - 1 : ℤ) * (-ε : ℂ) ^ (p - r) := by
    rw [← zpow_natCast, ← zpow_add₀ (by simpa using hε)]
    congr 1
    omega
  have hr₀ : (r ! : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have hp₀ : (p ! : ℂ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  rw [Polynomial.aeval_monomial, hp, neg_mul_eq_neg_mul, mul_pow, hz, map_mul, map_natCast,
    Nat.cast_choose ℂ hr, eq_ratCast]
  field_simp

/-- A summand of the error in the expansion with a shift `s`. -/
private theorem norm_bernoulli_mul_le {C : ℝ} {r J : ℕ} {s x : ℂ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hr : r ≤ J + 1) (hx : ‖x‖ ≤ C * ‖ε * s‖ ^ (J + 1 - r)) :
    ‖(-ε : ℂ) ^ (r - 1 : ℤ) / r ! * bernoulli r * x‖ ≤
      |(bernoulli r : ℝ)| / r ! * C * (ε ^ J * (1 + ‖s‖) ^ (J + 1)) := by
  have hpow : ε ^ (r - 1 : ℤ) * ε ^ (J + 1 - r) = ε ^ J := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hε.ne']
    congr 1
    omega
  rw [norm_mul, norm_mul, norm_div, norm_zpow, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hε.le, Complex.norm_natCast, Complex.norm_ratCast]
  calc _ ≤ ε ^ (r - 1 : ℤ) / r ! * |(bernoulli r : ℝ)| * (C * ‖(ε : ℂ) * s‖ ^ (J + 1 - r)) := by
        gcongr
    _ = |(bernoulli r : ℝ)| / r ! * C * (ε ^ J * ‖s‖ ^ (J + 1 - r)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, mul_pow, ← hpow]
        ring
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg s) (by simp) _).trans
          (pow_le_pow_right₀ (by simp) (Nat.sub_le _ _))

/-- **The asymptotic expansion of the infinite q-Pochhammer product as `q → 1`.** For every `J`,
`log (exp (-ε s) w; exp (-ε))_∞ = ∑_{r ≤ J} (-ε) ^ (r - 1) Bᵣ(s) / r! Li_{2 - r}(w)
+ O(ε ^ J (1 + ‖s‖) ^ (J + 1))`, where `Bᵣ(s)` is the Bernoulli polynomial. The constant depends
only on `J` and on a compact subset `K` of `ℂ ∖ [1, ∞)` that contains the path
`t ↦ exp (-t ε s) w`, `0 ≤ t ≤ 1`. The shift `s` may be complex. -/
theorem exists_norm_logQPochhammerInf_exp_neg_mul_sub_sum_le (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) (J : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ s w : ℂ,
      (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (-(t * (ε * s))) * w ∈ K) →
      ‖logQPochhammerInf (Complex.exp (-(ε * s)) * w) (Real.exp (-ε)) -
        ∑ r ∈ range (J + 1), (-ε : ℂ) ^ (r - 1 : ℤ) / r ! *
          Polynomial.aeval s (Polynomial.bernoulli r) * polylog (2 - r) w‖ ≤
        C * ε ^ J * (1 + ‖s‖) ^ (J + 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_logQPochhammerInf_exp_neg_sub_le hK hKΩ J
  choose C hC hT using fun r : ℕ ↦
    exists_norm_polylog_exp_neg_mul_sub_sum_le (2 - r) (J + 1 - r) hK hKΩ
  refine ⟨|C₀| + ∑ r ∈ range (J + 2), |(bernoulli r : ℝ)| / r ! * C r,
    add_nonneg (abs_nonneg _) (sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (hC r)),
    fun ε hε s w hs ↦ ?_⟩
  -- Expand at the shifted point, then expand each polylogarithm there around `w`.
  have h0 : ‖logQPochhammerInf (Complex.exp (-(ε * s)) * w) (Real.exp (-ε)) -
      ∑ r ∈ range (J + 2), (-ε : ℂ) ^ (r - 1 : ℤ) / r ! * bernoulli r *
        polylog (2 - r) (Complex.exp (-(ε * s)) * w)‖ ≤ |C₀| * (ε ^ J * (1 + ‖s‖) ^ (J + 1)) := by
    refine (hC₀ _ (by simpa using hs 1 (by simp)) ε hε).trans ?_
    gcongr
    · exact le_abs_self C₀
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
  have h1 := norm_sum_le_of_le (range (J + 2)) fun r hr ↦ norm_bernoulli_mul_le hε (hC r)
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) (hT r _ w hs)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h1
  -- The last polylogarithm is only bounded, so it does not contribute to the expansion.
  have hlast := sum_range_succ (fun r ↦ (-ε : ℂ) ^ (r - 1 : ℤ) / r ! * bernoulli r *
    ∑ l ∈ range (J + 1 - r), (-(ε * s)) ^ l / l ! * polylog (2 - r - l) w) (J + 1)
  rw [Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero] at hlast
  rw [sum_range_bernoulli_eq hε.ne', ← hlast]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h0 h1).trans_eq ?_)
  ring

end TauCeti
