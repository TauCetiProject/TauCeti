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
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Image
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy

/-!
# The radial asymptotic expansion of the infinite q-Pochhammer product

For `w` in a compact subset of `ℂ ∖ [1, ∞)`, a complex shift `s` and `ε → 0⁺`, the logarithm
`∑ⱼ Log (1 - exp (-ε (j + s)) w)` of the infinite q-Pochhammer product
`(exp (-ε s) w; exp (-ε))_∞` has the asymptotic expansion

`∑ᵣ (-ε) ^ (r - 1) Bᵣ(s) / r! Li_{2 - r}(w) = -Li₂(w) / ε - (s - 1 / 2) Log (1 - w) + O(ε)`,

where `Bᵣ` is the Bernoulli polynomial and `Li_{2 - r}` the principal polylogarithm
`TauCeti.Polylog.polylog (2 - r)`. For `s = 0` this is the Euler–Maclaurin formula for
`t ↦ Log (1 - exp (-ε t) w)`. Taylor's formula in the shift turns the Bernoulli numbers into
Bernoulli polynomials.

If `q = ζ exp (-ε / m)` tends radially to an `m`-th root of unity `ζ`, sorting the factors by
exponent modulo `m` writes the product as `m` products of this form. So its logarithm has an
expansion of the same kind, with a sum over the powers of `ζ`.

## Main results

* `TauCeti.exists_norm_logQPochhammerInf_exp_neg_mul_sub_sum_le`: the expansion to any order `J`,
  with an error `O(ε ^ J (1 + ‖s‖) ^ (J + 1))` that is uniform in `ε`, `s` and `w` as long as the
  path from `w` to `exp (-ε s) w` stays in a fixed compact subset of `ℂ ∖ [1, ∞)`.
* `TauCeti.exists_norm_logQPochhammerInf_radial_sub_sum_le`: the expansion at an `m`-th root of
  unity, as a double sum over the powers of the root of unity and the powers of `ε`.
* `TauCeti.sum_range_two_bernoulli_mul_polylog`,
  `TauCeti.sum_range_sum_range_two_bernoulli_mul_polylog`: the terms with `r ≤ 1` of these
  expansions, in terms of `Li₂` and `Log`.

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

/-! ### The Euler–Maclaurin formula -/

/-- The `i`-th derivative of `x ↦ Li₁(exp (-ε x) w)`. -/
private noncomputable def radialDeriv (w : ℂ) (ε : ℝ) (i : ℕ) (x : ℝ) : ℂ :=
  (-ε : ℂ) ^ i * polylog (1 - i) ((Real.exp (-ε * x) : ℂ) * w)

private theorem radialDeriv_zero (w : ℂ) (ε x : ℝ) :
    radialDeriv w ε 0 x = polylog 1 ((Real.exp (-ε * x) : ℂ) * w) := by
  simp [radialDeriv]

private theorem hasDerivAt_radialDeriv (hw : 1 - w ∈ Complex.slitPlane) (hε : 0 ≤ ε) (i : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (radialDeriv w ε i) (radialDeriv w ε (i + 1) x) x := by
  refine ((hasDerivAt_polylog_exp_mul (1 - i) (Complex.one_sub_ofReal_mul_mem_slitPlane hw
    (Real.exp_neg_mul_mem_Icc hε hx))).const_mul ((-ε : ℂ) ^ i)).congr_deriv ?_
  simp only [radialDeriv, pow_succ]
  push_cast
  rw [sub_sub]
  ring

private theorem continuousOn_radialDeriv (hw : 1 - w ∈ Complex.slitPlane) (hε : 0 ≤ ε) (i : ℕ) :
    ContinuousOn (radialDeriv w ε i) (Ici 0) :=
  fun _ hx ↦ (hasDerivAt_radialDeriv hw hε i hx).continuousAt.continuousWithinAt

/-- The integral of `x ↦ Li₁(exp (-ε x) w)`, whose antiderivative is `-Li₂(exp (-ε x) w) / ε`. -/
private theorem integral_radialDeriv_zero (hw : 1 - w ∈ Complex.slitPlane) (hε : 0 < ε) (N : ℕ) :
    ∫ x in (0 : ℝ)..N, radialDeriv w ε 0 x =
      (polylog 2 w - polylog 2 ((Real.exp (-ε * N) : ℂ) * w)) / ε := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hN : uIcc (0 : ℝ) N ⊆ Ici 0 := by
    rw [Set.uIcc_of_le N.cast_nonneg]
    exact Icc_subset_Ici_self
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ -(polylog 2 ((Real.exp (-ε * x) : ℂ) * w) / ε)) (fun x hx ↦ ?_)
    ((continuousOn_radialDeriv hw hε.le 0).mono hN).intervalIntegrable]
  · simp
    ring
  · refine ((hasDerivAt_polylog_exp_mul 2 (Complex.one_sub_ofReal_mul_mem_slitPlane hw
      (Real.exp_neg_mul_mem_Icc hε.le (hN hx)))).div_const (ε : ℂ)).neg.congr_deriv ?_
    rw [radialDeriv_zero]
    push_cast
    field_simp

/-- The integral of the last derivative in the Euler–Maclaurin formula of order `k + 1` is
`O(ε ^ k)`. -/
private theorem integral_norm_radialDeriv_le {M : ℝ} (hε : 0 < ε) (k : ℕ)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖polylog (1 - (k + 1 : ℕ)) ((t : ℂ) * w)‖ ≤ M * t) (N : ℕ) :
    ∫ x in (0 : ℝ)..N, ‖radialDeriv w ε (k + 1) x‖ ≤ M * ε ^ k := by
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_exp_bound (M := M * ε ^ (k + 1)) hε
    N.cast_nonneg fun x hx ↦ ?_).trans_eq (by rw [pow_succ]; field_simp))
  rw [norm_norm, radialDeriv, norm_mul, norm_pow, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hε.le, ← neg_mul]
  exact (mul_le_mul_of_nonneg_left (hM _ (Real.exp_neg_mul_mem_Icc hε.le hx.1))
    (by positivity)).trans_eq (by ring)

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
    simpa using Complex.norm_mul_exp_neg_lt_one norm_one.le hε
  have hEM (N : ℕ) := (norm_sum_range_add_sub_eulerMaclaurin_le_of_hasDerivAt
    (g := radialDeriv w ε) (a := 0) (θ := 0) (M := N) (k := k + 1) (by simp) (by omega)
    (fun i _ ↦ (continuousOn_radialDeriv (hKΩ hw) hε.le i).mono Icc_subset_Ici_self)
    (fun i _ x hx ↦ hasDerivAt_radialDeriv (hKΩ hw) hε.le i hx.1.le)
    (((continuousOn_radialDeriv (hKΩ hw) hε.le (k + 1)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (by simp))).trans
    (mul_le_mul_of_nonneg_left
      (by simpa using integral_norm_radialDeriv_le hε k (hM w hw) N) hD₀)
  have hsum : Tendsto (fun N : ℕ ↦ ∑ j ∈ range N, radialDeriv w ε 0 (0 + j + 0)) atTop
      (𝓝 (-logQPochhammerInf w (Real.exp (-ε)))) := by
    refine (hasSum_logQPochhammerInf hq w).neg.tendsto_sum_nat.congr fun N ↦
      sum_congr rfl fun j _ ↦ ?_
    rw [zero_add, add_zero, radialDeriv_zero, polylog_one, mul_comm (-ε), Real.exp_natCast_mul,
      Complex.ofReal_pow, mul_comm w]
  have hlim (n : ℤ) : Tendsto (fun N : ℕ ↦ polylog n ((Real.exp (-ε * N) : ℂ) * w)) atTop (𝓝 0) :=
    (tendsto_polylog_exp_mul_atTop_nhds_zero n (neg_neg_of_pos hε) w).comp
      tendsto_natCast_atTop_atTop
  have hint : Tendsto (fun N : ℕ ↦ ∫ x in (0 : ℝ)..0 + N, radialDeriv w ε 0 x) atTop
      (𝓝 (polylog 2 w / ε)) := by
    simp only [zero_add, integral_radialDeriv_zero (hKΩ hw) hε]
    simpa using (tendsto_const_nhds.sub (hlim 2)).div_const (ε : ℂ)
  have hbdry (i : ℕ) : Tendsto (fun N : ℕ ↦ radialDeriv w ε i (0 + N)) atTop (𝓝 0) := by
    simpa [radialDeriv] using (hlim (1 - i)).const_mul ((-ε : ℂ) ^ i)
  have hlimit := (hsum.sub (hint.add (tendsto_finsetSum (Finset.Icc 1 (k + 1)) fun i _ ↦
    ((hbdry (i - 1)).sub_const (radialDeriv w ε (i - 1) 0)).const_smul
      (bernoulliFun i 0 / i !)))).norm
  rw [sum_range_bernoulli_mul_polylog_eq, ← norm_neg, neg_sub', neg_neg, mul_assoc]
  exact le_of_tendsto hlimit (Eventually.of_forall hEM)

/-! ### Complex shifts -/

/-- The terms with `r ≤ 1` of `exists_norm_logQPochhammerInf_exp_neg_mul_sub_sum_le`. -/
theorem sum_range_two_bernoulli_mul_polylog (ε : ℝ) (s w : ℂ) :
    ∑ r ∈ range 2, (-ε : ℂ) ^ (r - 1 : ℤ) / r ! *
        Polynomial.aeval s (Polynomial.bernoulli r) * polylog (2 - r) w =
      -(polylog 2 w / ε) - (s - 1 / 2) * Complex.log (1 - w) := by
  simp [sum_range_succ, polylog_one, Polynomial.bernoulli_one]
  ring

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

/-- The powers of `ε` and `s` in a summand of the error of the expansion with a shift `s`: `b` is
the Bernoulli number and `x` the remainder of the Taylor expansion of the polylogarithm. -/
private theorem norm_zpow_div_mul_mul_le {C : ℝ} {r J : ℕ} {s x : ℂ} (b : ℂ) (hε : 0 < ε)
    (hC : 0 ≤ C) (hr : r ≤ J + 1) (hx : ‖x‖ ≤ C * ‖ε * s‖ ^ (J + 1 - r)) :
    ‖(-ε : ℂ) ^ (r - 1 : ℤ) / r ! * b * x‖ ≤
      ‖b‖ / r ! * C * (ε ^ J * (1 + ‖s‖) ^ (J + 1)) := by
  have hpow : ε ^ (r - 1 : ℤ) * ε ^ (J + 1 - r) = ε ^ J := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hε.ne']
    congr 1
    omega
  rw [norm_mul, norm_mul, norm_div, norm_zpow, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hε.le, Complex.norm_natCast]
  calc _ ≤ ε ^ (r - 1 : ℤ) / r ! * ‖b‖ * (C * ‖(ε : ℂ) * s‖ ^ (J + 1 - r)) := by
        gcongr
    _ = ‖b‖ / r ! * C * (ε ^ J * ‖s‖ ^ (J + 1 - r)) := by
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
  refine ⟨|C₀| + ∑ r ∈ range (J + 2), ‖(bernoulli r : ℂ)‖ / r ! * C r,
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
  have h1 := norm_sum_le_of_le (range (J + 2)) fun r hr ↦
    norm_zpow_div_mul_mul_le (bernoulli r) hε (hC r)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) (hT r _ w hs)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h1
  -- The last polylogarithm is only bounded, so it does not contribute to the expansion.
  have hlast := sum_range_succ (fun r ↦ (-ε : ℂ) ^ (r - 1 : ℤ) / r ! * bernoulli r *
    ∑ l ∈ range (J + 1 - r), (-(ε * s)) ^ l / l ! * polylog (2 - r - l) w) (J + 1)
  rw [Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero] at hlast
  rw [sum_range_bernoulli_eq hε.ne', ← hlast]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h0 h1).trans_eq ?_)
  ring

/-! ### Roots of unity -/

variable {m : ℕ} {ζ : ℂ}

/-- Sorting the factors of `(q w exp (-ν ε / m); q)_∞`, `q = ζ exp (-ε / m)`, by exponent modulo
`m`. -/
private theorem logQPochhammerInf_radial_eq_sum (hζ : ζ ^ m = 1) (hm : m ≠ 0) (w ν : ℂ) (ε : ℝ) :
    logQPochhammerInf (ζ * Real.exp (-(ε / m)) * w * Complex.exp (-(ν * ε / m)))
        (ζ * Real.exp (-(ε / m))) =
      ∑ a ∈ range m, logQPochhammerInf
        (Complex.exp (-(ε * ((a + 1 + ν) / m))) * (ζ ^ (a + 1) * w)) (Real.exp (-ε)) := by
  rw [logQPochhammerInf_eq_sum_range _ _ hm]
  refine sum_congr rfl fun a _ ↦ ?_
  have harg : Complex.exp (-(ε * ((a + 1 + ν) / m))) =
      (Real.exp (-(ε / m)) : ℂ) ^ (a + 1) * Complex.exp (-(ν * ε / m)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [Complex.mul_exp_neg_div_pow_of_pow_eq_one hζ hm, harg]
  ring_nf

/-- The terms with `r ≤ 1` of `exists_norm_logQPochhammerInf_radial_sub_sum_le`. -/
theorem sum_range_sum_range_two_bernoulli_mul_polylog (m : ℕ) (ζ w ν : ℂ) (ε : ℝ) :
    ∑ a ∈ range m, ∑ r ∈ range 2, (-ε : ℂ) ^ (r - 1 : ℤ) / r ! *
        Polynomial.aeval ((a + 1 + ν) / m) (Polynomial.bernoulli r) *
          polylog (2 - r) (ζ ^ (a + 1) * w) =
      -((∑ a ∈ range m, polylog 2 (ζ ^ (a + 1) * w)) / ε) -
        (∑ a ∈ range m, (a + 1 : ℂ) * Complex.log (1 - ζ ^ (a + 1) * w)) / m -
        (ν / m - 1 / 2) * ∑ a ∈ range m, Complex.log (1 - ζ ^ (a + 1) * w) := by
  simp only [sum_range_two_bernoulli_mul_polylog]
  rw [sum_div, sum_div, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ by ring

/-- **The expansion of `(q w exp (-ν ε / m); q)_∞` at a root of unity.** Let `ζ ^ m = 1` with
`m ≠ 0` and `q = ζ exp (-ε / m)`. For every `J`, the logarithm of the product by factors is
`∑_{1 ≤ a ≤ m} ∑_{r ≤ J} (-ε) ^ (r - 1) Bᵣ((a + ν) / m) / r! Li_{2 - r}(ζ ^ a w)
+ O(ε ^ J (1 + ‖ν‖) ^ (J + 1))`. The constant depends only on `m`, `J` and on a compact subset `K`
of `ℂ ∖ [1, ∞)` that contains the `m` paths from `ζ ^ a w` to `exp (-ε (a + ν) / m) ζ ^ a w`. -/
theorem exists_norm_logQPochhammerInf_radial_sub_sum_le (hm : m ≠ 0) (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) (J : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ζ : ℂ, ζ ^ m = 1 → ∀ ε > (0 : ℝ), ∀ w ν : ℂ,
      (∀ a < m, ∀ t ∈ Icc (0 : ℝ) 1,
        Complex.exp (-(t * (ε * ((a + 1 + ν) / m)))) * (ζ ^ (a + 1) * w) ∈ K) →
      ‖logQPochhammerInf (ζ * Real.exp (-(ε / m)) * w * Complex.exp (-(ν * ε / m)))
          (ζ * Real.exp (-(ε / m))) -
        ∑ a ∈ range m, ∑ r ∈ range (J + 1), (-ε : ℂ) ^ (r - 1 : ℤ) / r ! *
          Polynomial.aeval ((a + 1 + ν) / m) (Polynomial.bernoulli r) *
            polylog (2 - r) (ζ ^ (a + 1) * w)‖ ≤ C * ε ^ J * (1 + ‖ν‖) ^ (J + 1) := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_logQPochhammerInf_exp_neg_mul_sub_sum_le hK hKΩ J
  refine ⟨m * (C * 2 ^ (J + 1)), by positivity, fun ζ hζ ε hε w ν hw ↦ ?_⟩
  have hshift (a : ℕ) (ha : a < m) : 1 + ‖(a + 1 + ν) / m‖ ≤ 2 * (1 + ‖ν‖) := by
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
    have h1 : ‖(a : ℂ) + 1 + ν‖ ≤ m + ‖ν‖ := by
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [← Nat.cast_add_one, Complex.norm_natCast]
      exact_mod_cast ha
    have h2 : ‖(a + 1 + ν) / m‖ ≤ 1 + ‖ν‖ := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg ν]
    linarith [norm_nonneg ν]
  rw [logQPochhammerInf_radial_eq_sum hζ hm, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ C * ε ^ J * (2 * (1 + ‖ν‖)) ^ (J + 1))
    fun a ha ↦ ?_).trans_eq ?_
  · have ha := Finset.mem_range.1 ha
    refine (hC ε hε _ _ (hw a ha)).trans ?_
    gcongr
    exact hshift a ha
  · rw [sum_const, card_range, nsmul_eq_mul, mul_pow]
    ring

end TauCeti
