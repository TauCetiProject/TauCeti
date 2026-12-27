/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import TauCeti.Analysis.SpecialFunctions.QPochhammer.Log
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Distribution
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Radial.Expansion
import TauCeti.NumberTheory.Bernoulli.Polynomials
import TauCeti.RingTheory.RootsOfUnity.Averaging

/-!
# The radial remainder of the infinite q-Pochhammer product at a root of unity

Let `ζ` be a primitive `m`-th root of unity and let `q = ζ exp (-ε / m)` tend radially to `ζ` as
`ε → 0⁺`. For a shift `ν`, the logarithm of `(q w exp (-ν ε / m); q)_∞` by factors is

`-Li₂(w ^ m) / (m ε) - (ν / m - 1 / 2) Log (1 - w ^ m) - ε ν ^ 2 w ^ m / (2 m (1 - w ^ m))
- (1 / m) ∑_{r < m} r Log (1 - ζ ^ r w) - Log (1 - w) + ψ_{w,ζ}(ν, ε)`,

and this file expands the remainder `ψ_{w,ζ}(ν, ε)`:

`ψ_{w,ζ}(ν, ε) ∼ -∑_{r ≥ 2} ε ^ (r - 1) / r! ∑_{1 ≤ a ≤ m}
(Bᵣ(1 - (a + ν) / m) - [r = 2] ν ^ 2 / m ^ 2) Li_{2 - r}(ζ ^ a w)`.

The truncation after `r = J` has an error `O(ε ^ J (1 + ‖ν‖) ^ (J + 1))`, uniformly in `w` and `ν`
as long as the `m` paths `t ↦ exp (-t ε (a + ν) / m) ζ ^ a w`, `0 ≤ t ≤ 1`, `1 ≤ a ≤ m`, stay in a
fixed compact subset of `ℂ ∖ [1, ∞)`. The uniformity in `ν` matters for a sum over `ν` that is
concentrated on `ν = O(ε ^ (-1 / 2))`, such as a Nahm sum near a root of unity. There the quadratic
term `ε ν ^ 2 w ^ m / (2 m (1 - w ^ m))` has order one and is part of the leading terms, and the
remainder is small.

## Main definitions

* `TauCeti.pochhammerRadialPsi m ζ w ν ε`: the remainder `ψ_{w,ζ}(ν, ε)`.
* `TauCeti.pochhammerRadialCoeff m ζ w r`: the coefficient of `ε ^ (r - 1)` in its expansion, as a
  polynomial in `ν`.

## Main results

* `TauCeti.exists_norm_logQPochhammerInf_radial_sub_sum_le`: the expansion of the logarithm of the
  product as a double sum, before the leading terms are collected.
* `TauCeti.exists_norm_pochhammerRadialPsi_sub_sum_le`: the expansion of the remainder for complex
  shifts, uniformly as long as the `m` paths from `ζ ^ a w` to `exp (-ε (a + ν) / m) ζ ^ a w` stay
  in a fixed compact subset of `ℂ ∖ [1, ∞)`.
* `TauCeti.exists_norm_pochhammerRadialPsi_sub_sum_le_of_norm_le`: the same expansion for
  `‖w‖ ≤ ρ < 1`, with an explicit condition on the shift.
* `IsPrimitiveRoot.pochhammerRadialPsi_mul_left`,
  `IsPrimitiveRoot.eval_pochhammerRadialCoeff_mul_left`: the effect of replacing `w` by `ζ w` on the
  remainder and on the coefficients of its expansion.
* `TauCeti.natDegree_pochhammerRadialCoeff_le`, `TauCeti.natDegree_pochhammerRadialCoeff_two_le`:
  the coefficient of `ε ^ (r - 1)` has degree at most `r` in `ν`, and at most `1` if `r = 2`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Lemma 2.1, equations (4)–(5), and §4.1.
* M. Vlasenko and S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), 617–642; arXiv:1104.4008, Lemma 2.2.
-/

public section

open Finset Set
open scoped Nat Polynomial

namespace TauCeti

open Polylog

variable {K : Set ℂ} {m : ℕ} {ζ w ν : ℂ} {ε : ℝ}

/-! ### The expansion before the leading terms are collected -/

/-- Sorting the factors of `(q w exp (-ν ε / m); q)_∞`, `q = ζ exp (-ε / m)`, by exponent modulo
`m`. -/
private theorem logQPochhammerInf_radial_eq_sum (hζ : ζ ^ m = 1) (hm : m ≠ 0) (w ν : ℂ) (ε : ℝ) :
    logQPochhammerInf (ζ * Real.exp (-(ε / m)) * w * Complex.exp (-(ν * ε / m)))
        (ζ * Real.exp (-(ε / m))) =
      ∑ a ∈ range m, logQPochhammerInf
        (Complex.exp (-(ε * ((a + 1 + ν) / m))) * (ζ ^ (a + 1) * w)) (Real.exp (-ε)) := by
  rw [logQPochhammerInf_eq_sum_range _ _ hm]
  refine sum_congr rfl fun a _ ↦ ?_
  have hbase : (ζ * (Real.exp (-(ε / m)) : ℂ)) ^ m = Real.exp (-ε) := by
    rw [mul_pow, hζ, one_mul, ← Complex.ofReal_pow, ← Real.exp_natCast_mul]
    field_simp
  have harg : Complex.exp (-(ε * ((a + 1 + ν) / m))) =
      (Real.exp (-(ε / m)) : ℂ) ^ (a + 1) * Complex.exp (-(ν * ε / m)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [hbase, harg]
  ring_nf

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

/-! ### The remainder -/

/-- The radial remainder `ψ_{w,ζ}(ν, ε)` of the infinite q-Pochhammer product at a root of unity
`ζ` of order `m`. With `q = ζ exp (-ε / m)`, it is the difference between the logarithm of
`(q w exp (-ν ε / m); q)_∞` by factors and
`-Li₂(w ^ m) / (m ε) - (ν / m - 1 / 2) Log (1 - w ^ m) - ε ν ^ 2 w ^ m / (2 m (1 - w ^ m))
- (1 / m) ∑_{r < m} r Log (1 - ζ ^ r w) - Log (1 - w)`. -/
noncomputable def pochhammerRadialPsi (m : ℕ) (ζ w ν : ℂ) (ε : ℝ) : ℂ :=
  logQPochhammerInf (ζ * Real.exp (-(ε / m)) * w * Complex.exp (-(ν * ε / m)))
      (ζ * Real.exp (-(ε / m))) +
    polylog 2 (w ^ m) / (m * ε) + (ν / m - 1 / 2) * Complex.log (1 - w ^ m) +
    ε * ν ^ 2 * w ^ m / (2 * m * (1 - w ^ m)) +
    (∑ r ∈ range m, r * Complex.log (1 - ζ ^ r * w)) / m + Complex.log (1 - w)

/-- The logarithm of `(q w exp (-ν ε / m); q)_∞`, `q = ζ exp (-ε / m)`, as the sum of its leading
terms and the remainder `pochhammerRadialPsi m ζ w ν ε`. -/
theorem logQPochhammerInf_eq_add_pochhammerRadialPsi (m : ℕ) (ζ w ν : ℂ) (ε : ℝ) :
    logQPochhammerInf (ζ * Real.exp (-(ε / m)) * w * Complex.exp (-(ν * ε / m)))
        (ζ * Real.exp (-(ε / m))) =
      -(polylog 2 (w ^ m) / (m * ε)) - (ν / m - 1 / 2) * Complex.log (1 - w ^ m) -
        ε * ν ^ 2 * w ^ m / (2 * m * (1 - w ^ m)) -
        (∑ r ∈ range m, r * Complex.log (1 - ζ ^ r * w)) / m - Complex.log (1 - w) +
        pochhammerRadialPsi m ζ w ν ε := by
  rw [pochhammerRadialPsi]
  ring

@[simp]
theorem pochhammerRadialPsi_zero (m : ℕ) (ζ ν : ℂ) (ε : ℝ) :
    pochhammerRadialPsi m ζ 0 ν ε = 0 := by
  rcases eq_or_ne m 0 with rfl | hm <;> simp [pochhammerRadialPsi, *]

/-- The distribution relation of `Li₀(z) = z / (1 - z)` for the powers `ζ, …, ζ ^ m`. -/
private theorem sum_range_polylog_zero_pow_succ (hζ : IsPrimitiveRoot ζ m) (hw : w ^ m ≠ 1) :
    ∑ a ∈ range m, polylog 0 (ζ ^ (a + 1) * w) = m * polylog 0 (w ^ m) := by
  have hm : (m : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    rintro rfl
    exact hw (pow_zero w)
  rw [sum_range_pow_succ_of_pow_eq_one hζ.pow_eq_one fun z ↦ polylog 0 (z * w),
    polylog_zero_weight_pow_of_isPrimitiveRoot hζ hw, mul_inv_cancel_left₀ hm]

/-- **Cyclic root shift.** Replacing `w` by `ζ w` amounts to replacing `ν` by `ν - 1`, up to the
first factor of the product and the change of the term quadratic in `ν`. -/
theorem _root_.IsPrimitiveRoot.pochhammerRadialPsi_mul_left (hζ : IsPrimitiveRoot ζ m)
    (hw : w ^ m ≠ 1) (hε : 0 < ε) (ν : ℂ) :
    pochhammerRadialPsi m ζ (ζ * w) ν ε = pochhammerRadialPsi m ζ w (ν - 1) ε +
      Complex.log (1 - ζ * w) - Complex.log (1 - ζ * w * Complex.exp (-(ν * ε / m))) +
      ε * (2 * ν - 1) * w ^ m / (2 * m * (1 - w ^ m)) := by
  have hm : m ≠ 0 := by rintro rfl; exact hw (pow_zero w)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hq := Complex.norm_mul_exp_neg_lt_one (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hm).le
    (show 0 < ε / m by positivity)
  have hexp : ζ * Real.exp (-(ε / m)) * w * Complex.exp (-((ν - 1) * ε / m)) =
      ζ * w * Complex.exp (-(ν * ε / m)) := by
    rw [mul_right_comm ζ, mul_assoc (ζ * w), Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  have hL := logQPochhammerInf_eq_add hq (ζ * w * Complex.exp (-(ν * ε / m)))
  have hlog : Complex.log (1 - w ^ m) = ∑ r ∈ range m, Complex.log (1 - ζ ^ r * w) := by
    simpa using polylog_distribution_of_isPrimitiveRoot 1 hζ hm (.inl hw)
  have hD := sum_range_succ_nsmul_pow_succ_of_pow_eq_one hζ.pow_eq_one
    fun z ↦ Complex.log (1 - z * w)
  have hD' := sum_range_pow_succ_of_pow_eq_one hζ.pow_eq_one fun z ↦ Complex.log (1 - z * w)
  simp only [nsmul_eq_mul, Nat.cast_add_one, add_mul, one_mul, sum_add_distrib, hD', ← hlog] at hD
  have hrot (r : ℕ) : ζ ^ r * (ζ * w) = ζ ^ (r + 1) * w := by ring
  have harg : ζ * w * Complex.exp (-(ν * ε / m)) * (ζ * Real.exp (-(ε / m))) =
      ζ * Real.exp (-(ε / m)) * (ζ * w) * Complex.exp (-(ν * ε / m)) := by ring
  rw [harg] at hL
  simp only [pochhammerRadialPsi, hexp, hL, hrot, mul_pow, hζ.pow_eq_one, one_mul,
    eq_sub_of_add_eq hD]
  field_simp
  ring

/-- The remainder is what is left of the logarithm of the product after the terms with `r ≤ 1` of
its expansion and the quadratic term in `ν` are subtracted. -/
private theorem pochhammerRadialPsi_eq_sub_sum (hζ : IsPrimitiveRoot ζ m) (hw : w ^ m ≠ 1)
    (ν : ℂ) (ε : ℝ) :
    pochhammerRadialPsi m ζ w ν ε =
      logQPochhammerInf (ζ * Real.exp (-(ε / m)) * w * Complex.exp (-(ν * ε / m)))
          (ζ * Real.exp (-(ε / m))) -
        ∑ a ∈ range m, ∑ r ∈ range 2, (-ε : ℂ) ^ (r - 1 : ℤ) / r ! *
          Polynomial.aeval ((a + 1 + ν) / m) (Polynomial.bernoulli r) *
            polylog (2 - r) (ζ ^ (a + 1) * w) + ε * ν ^ 2 * polylog 0 (w ^ m) / (2 * m) := by
  have hm : m ≠ 0 := by rintro rfl; exact hw (pow_zero w)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hlog : Complex.log (1 - w ^ m) = ∑ r ∈ range m, Complex.log (1 - ζ ^ r * w) := by
    simpa using polylog_distribution_of_isPrimitiveRoot 1 hζ hm (.inl hw)
  have hdil : polylog 2 (w ^ m) = m * ∑ r ∈ range m, polylog 2 (ζ ^ r * w) := by
    simpa using polylog_distribution_of_isPrimitiveRoot 2 hζ hm (.inr le_rfl)
  have hD := sum_range_succ_nsmul_pow_succ_of_pow_eq_one hζ.pow_eq_one
    fun z ↦ Complex.log (1 - z * w)
  have hD' := sum_range_pow_succ_of_pow_eq_one hζ.pow_eq_one fun z ↦ Complex.log (1 - z * w)
  simp only [nsmul_eq_mul, Nat.cast_add_one, one_mul] at hD
  have hP := sum_range_pow_succ_of_pow_eq_one hζ.pow_eq_one fun z ↦ polylog 2 (z * w)
  have hsum : ∑ a ∈ range m, ∑ r ∈ range 2, (-ε : ℂ) ^ (r - 1 : ℤ) / r ! *
      Polynomial.aeval ((a + 1 + ν) / m) (Polynomial.bernoulli r) *
        polylog (2 - r) (ζ ^ (a + 1) * w) =
      -(∑ a ∈ range m, polylog 2 (ζ ^ (a + 1) * w)) / ε -
        (∑ a ∈ range m, (a + 1 : ℂ) * Complex.log (1 - ζ ^ (a + 1) * w)) / m -
        (ν / m - 1 / 2) * ∑ a ∈ range m, Complex.log (1 - ζ ^ (a + 1) * w) := by
    rw [neg_div, sum_div, sum_div, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    simp [sum_range_succ, polylog_one, Polynomial.bernoulli_one]
    ring
  rw [hsum, hD, hD', hP, ← hlog, pochhammerRadialPsi, hdil, polylog_zero_weight]
  field_simp
  ring

/-! ### The coefficients -/

/-- The coefficient of `ε ^ (r - 1)`, `2 ≤ r`, in the expansion of `pochhammerRadialPsi m ζ w ν ε`,
as a polynomial in `ν`: it is
`-(1 / r!) ∑_{1 ≤ a ≤ m} (Bᵣ(1 - (a + ν) / m) - [r = 2] ν ^ 2 / m ^ 2) Li_{2 - r}(ζ ^ a w)`. -/
noncomputable def pochhammerRadialCoeff (m : ℕ) (ζ w : ℂ) (r : ℕ) : ℂ[X] :=
  -Polynomial.C (r ! : ℂ)⁻¹ * ∑ a ∈ range m, Polynomial.C (polylog (2 - r) (ζ ^ (a + 1) * w)) *
    (((Polynomial.bernoulli r).map (algebraMap ℚ ℂ)).comp
      (1 - Polynomial.C (m : ℂ)⁻¹ * (Polynomial.X + Polynomial.C (a + 1 : ℂ))) -
        if r = 2 then Polynomial.C ((m : ℂ) ^ 2)⁻¹ * Polynomial.X ^ 2 else 0)

theorem eval_pochhammerRadialCoeff (m : ℕ) (ζ w : ℂ) (r : ℕ) (ν : ℂ) :
    (pochhammerRadialCoeff m ζ w r).eval ν = -(∑ a ∈ range m,
      (Polynomial.aeval (1 - (a + 1 + ν) / m) (Polynomial.bernoulli r) -
        if r = 2 then ν ^ 2 / m ^ 2 else 0) * polylog (2 - r) (ζ ^ (a + 1) * w)) / r ! := by
  have h (a : ℕ) : 1 - (m : ℂ)⁻¹ * (ν + (a + 1)) = 1 - (a + 1 + ν) / m := by ring
  rw [pochhammerRadialCoeff, neg_mul, Polynomial.eval_neg, Polynomial.eval_C_mul,
    Polynomial.eval_finsetSum, neg_div, div_eq_inv_mul]
  congr 2
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp [Polynomial.eval_comp, Polynomial.eval_map_algebraMap, h] <;> ring

@[simp]
theorem pochhammerRadialCoeff_zero (m : ℕ) (ζ : ℂ) (r : ℕ) : pochhammerRadialCoeff m ζ 0 r = 0 := by
  simp [pochhammerRadialCoeff]

/-- **Cyclic root shift of the coefficients.** Replacing `w` by `ζ w` amounts to replacing `ν` by
`ν - 1`, up to the contribution of the first factor of the product and, for `r = 2`, the change of
the term quadratic in `ν`. -/
theorem _root_.IsPrimitiveRoot.eval_pochhammerRadialCoeff_mul_left (hζ : IsPrimitiveRoot ζ m)
    (hw : w ^ m ≠ 1) (r : ℕ) (ν : ℂ) :
    (pochhammerRadialCoeff m ζ (ζ * w) r).eval ν = (pochhammerRadialCoeff m ζ w r).eval (ν - 1) +
      r * (-(ν / m)) ^ (r - 1) / r ! * polylog (2 - r) (ζ * w) +
      if r = 2 then (2 * ν - 1) * w ^ m / (2 * m * (1 - w ^ m)) else 0 := by
  have hm : (m : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    rintro rfl
    exact hw (pow_zero w)
  -- Both sums run over values of `G`, at `2, …, m + 1` and at `1, …, m`.
  let G (a : ℕ) : ℂ := Polynomial.aeval (1 - (a + (ν - 1)) / m) (Polynomial.bernoulli r) *
    polylog (2 - r) (ζ ^ a * w)
  have hG := (sum_range_succ' (fun a ↦ G (a + 1)) m).symm.trans
    (sum_range_succ (fun a ↦ G (a + 1)) m)
  have hG₀ : G (0 + 1) = Polynomial.aeval (1 + -(ν / m)) (Polynomial.bernoulli r) *
      polylog (2 - r) (ζ * w) := by
    simp only [G, zero_add, pow_one, Nat.cast_one]
    ring_nf
  have hGm : G (m + 1) = Polynomial.aeval (-(ν / m)) (Polynomial.bernoulli r) *
      polylog (2 - r) (ζ * w) := by
    simp only [G, pow_succ, hζ.pow_eq_one, one_mul, Nat.cast_add_one]
    congr 3
    field_simp
    ring
  have hB : Polynomial.aeval (1 + -(ν / m)) (Polynomial.bernoulli r) =
      Polynomial.aeval (-(ν / m)) (Polynomial.bernoulli r) + r * (-(ν / m)) ^ (r - 1) := by
    simpa [Polynomial.aeval_comp] using congrArg (Polynomial.aeval (-(ν / m)))
      (Polynomial.bernoulli_comp_one_add r Polynomial.X)
  have hl (a : ℕ) : Polynomial.aeval (1 - (a + 1 + ν) / m) (Polynomial.bernoulli r) *
      polylog (2 - r) (ζ ^ (a + 1) * (ζ * w)) = G (a + 1 + 1) := by
    simp only [G, pow_succ, mul_assoc]
    push_cast
    ring_nf
  have hr (a : ℕ) : Polynomial.aeval (1 - (a + 1 + (ν - 1)) / m) (Polynomial.bernoulli r) *
      polylog (2 - r) (ζ ^ (a + 1) * w) = G (a + 1) := by
    simp only [G, Nat.cast_add_one]
  rw [hG₀, hGm, hB] at hG
  simp only [eval_pochhammerRadialCoeff, sub_mul, sum_sub_distrib, hl, hr, eq_sub_of_add_eq hG]
  split_ifs with h
  · subst h
    have hw' : (ζ * w) ^ m ≠ 1 := by rwa [mul_pow, hζ.pow_eq_one, one_mul]
    have hw₁ : 1 - w ^ m ≠ 0 := sub_ne_zero.2 hw.symm
    simp only [Nat.cast_ofNat, sub_self, ← mul_sum, sum_range_polylog_zero_pow_succ hζ hw,
      sum_range_polylog_zero_pow_succ hζ hw', Nat.factorial_two]
    rw [mul_pow, hζ.pow_eq_one, one_mul, polylog_zero_weight (w ^ m)]
    field_simp
    ring
  · simp only [zero_mul, sum_const_zero]
    ring

/-- The coefficient of `ε ^ (r - 1)` in the radial remainder has degree at most `r` in `ν`. -/
theorem natDegree_pochhammerRadialCoeff_le (m : ℕ) (ζ w : ℂ) (r : ℕ) :
    (pochhammerRadialCoeff m ζ w r).natDegree ≤ r := by
  rw [pochhammerRadialCoeff, ← Polynomial.C_neg]
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le_of_le ?_ ?_).trans_eq (max_self r)))
  · refine Polynomial.natDegree_comp_le.trans ?_
    refine (Nat.mul_le_mul (m₂ := 1) Polynomial.natDegree_map_le ?_).trans_eq (by simp)
    compute_degree
  · split_ifs with h
    · subst h
      compute_degree
    · simp

/-- The coefficient of `ε` in the radial remainder has degree at most `1` in `ν`: the quadratic
term is one of the leading terms that `pochhammerRadialPsi` subtracts. -/
theorem natDegree_pochhammerRadialCoeff_two_le (m : ℕ) (ζ w : ℂ) :
    (pochhammerRadialCoeff m ζ w 2).natDegree ≤ 1 := by
  rw [pochhammerRadialCoeff, ← Polynomial.C_neg]
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ?_)
  have h : ((Polynomial.bernoulli 2).map (algebraMap ℚ ℂ)).comp
        (1 - Polynomial.C (m : ℂ)⁻¹ * (Polynomial.X + Polynomial.C (a + 1 : ℂ))) -
          (if 2 = 2 then Polynomial.C ((m : ℂ) ^ 2)⁻¹ * Polynomial.X ^ 2 else 0) =
      Polynomial.C ((m : ℂ)⁻¹ * (2 * (m : ℂ)⁻¹ * (a + 1) - 1)) * Polynomial.X +
        Polynomial.C ((m : ℂ)⁻¹ * (a + 1) * ((m : ℂ)⁻¹ * (a + 1) - 1) + 6⁻¹) := by
    rw [Polynomial.bernoulli_two, ite_eq_left rfl, ← inv_pow, Polynomial.C_pow]
    simp [map_ofNat]
    ring
  rw [h]
  compute_degree

/-- The terms with `r ≥ 1` of the expansion of the logarithm of the product, in terms of
`pochhammerRadialCoeff`. -/
private theorem pow_mul_eval_pochhammerRadialCoeff (hζ : IsPrimitiveRoot ζ m) (hw : w ^ m ≠ 1)
    (ν : ℂ) (ε : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    (ε : ℂ) ^ (r - 1) * (pochhammerRadialCoeff m ζ w r).eval ν =
      ∑ a ∈ range m, (-ε : ℂ) ^ (r - 1 : ℤ) / r ! *
          Polynomial.aeval ((a + 1 + ν) / m) (Polynomial.bernoulli r) *
            polylog (2 - r) (ζ ^ (a + 1) * w) +
        if r = 2 then ε * ν ^ 2 * polylog 0 (w ^ m) / (2 * m) else 0 := by
  have hm : m ≠ 0 := by rintro rfl; exact hw (pow_zero w)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hB (s : ℂ) : Polynomial.aeval (1 - s) (Polynomial.bernoulli r) =
      (-1) ^ r * Polynomial.aeval s (Polynomial.bernoulli r) := by
    simpa [Polynomial.aeval_comp] using
      congrArg (Polynomial.aeval s) (Polynomial.bernoulli_comp_one_sub_X r)
  have hz : (-ε : ℂ) ^ (r - 1 : ℤ) = -((-1) ^ r * ε ^ (r - 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [Nat.add_sub_cancel, Nat.cast_add_one, add_sub_cancel_right, zpow_natCast, neg_pow, pow_succ]
    ring
  rw [eval_pochhammerRadialCoeff]
  simp only [hB, hz, sub_mul, sum_sub_distrib]
  split_ifs with h
  · subst h
    simp only [Nat.cast_ofNat, sub_self, ← mul_sum, mul_assoc, Nat.factorial_two,
      sum_range_polylog_zero_pow_succ hζ hw]
    generalize ∑ a ∈ range m, _ * polylog 0 (ζ ^ (a + 1) * w) = S
    field_simp
    ring
  · simp only [zero_mul, sum_const_zero, sub_zero, add_zero, mul_assoc, ← mul_sum]
    ring

/-! ### The expansion of the remainder -/

/-- The expansion of the remainder is the expansion of the logarithm of the product. If it is
truncated after the leading terms, the quadratic term in `ν` is left over. -/
private theorem pochhammerRadialPsi_sub_sum_eq (hζ : IsPrimitiveRoot ζ m) (hw : w ^ m ≠ 1)
    (ν : ℂ) (ε : ℝ) {J : ℕ} (hJ : 1 ≤ J) :
    pochhammerRadialPsi m ζ w ν ε - ∑ r ∈ Finset.Icc 2 J,
        (ε : ℂ) ^ (r - 1) * (pochhammerRadialCoeff m ζ w r).eval ν =
      logQPochhammerInf (ζ * Real.exp (-(ε / m)) * w * Complex.exp (-(ν * ε / m)))
          (ζ * Real.exp (-(ε / m))) -
        ∑ a ∈ range m, ∑ r ∈ range (J + 1), (-ε : ℂ) ^ (r - 1 : ℤ) / r ! *
          Polynomial.aeval ((a + 1 + ν) / m) (Polynomial.bernoulli r) *
            polylog (2 - r) (ζ ^ (a + 1) * w) +
        if 2 ≤ J then 0 else ε * ν ^ 2 * polylog 0 (w ^ m) / (2 * m) := by
  rw [pochhammerRadialPsi_eq_sub_sum hζ hw, ← Finset.Ico_add_one_right_eq_Icc,
    sum_congr rfl fun r hr ↦ pow_mul_eval_pochhammerRadialCoeff hζ hw ν ε
      (one_le_two.trans (Finset.mem_Ico.1 hr).1), sum_add_distrib, sum_ite_eq',
    sum_comm (s := Finset.Ico 2 (J + 1))]
  simp only [← sum_range_add_sum_Ico _ (show 2 ≤ J + 1 by omega), sum_add_distrib,
    Finset.mem_Ico, le_refl, true_and, Nat.lt_add_one_iff]
  split_ifs <;> ring

/-- **The Bernoulli expansion of the radial remainder.** Let `ζ` be a primitive `m`-th root of
unity, `m ≠ 0`, and `J ≥ 1`. Then
`ψ_{w,ζ}(ν, ε) = ∑_{2 ≤ r ≤ J} ε ^ (r - 1) c_r(ν) + O(ε ^ J (1 + ‖ν‖) ^ (J + 1))`, where `c_r` is
the polynomial `pochhammerRadialCoeff m ζ w r`. The shift `ν` may be complex. The constant depends
only on `m`, `J` and on a compact subset `K` of `ℂ ∖ [1, ∞)` that contains the `m` paths from
`ζ ^ a w` to `exp (-ε (a + ν) / m) ζ ^ a w`, `1 ≤ a ≤ m`. -/
theorem exists_norm_pochhammerRadialPsi_sub_sum_le (hm : m ≠ 0) (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ C, 0 ≤ C ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ m → ∀ ε > (0 : ℝ), ∀ w ν : ℂ,
      (∀ a < m, ∀ t ∈ Icc (0 : ℝ) 1,
        Complex.exp (-(t * (ε * ((a + 1 + ν) / m)))) * (ζ ^ (a + 1) * w) ∈ K) →
      ‖pochhammerRadialPsi m ζ w ν ε - ∑ r ∈ Finset.Icc 2 J,
        (ε : ℂ) ^ (r - 1) * (pochhammerRadialCoeff m ζ w r).eval ν‖ ≤
          C * ε ^ J * (1 + ‖ν‖) ^ (J + 1) := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_logQPochhammerInf_radial_sub_sum_le hm hK hKΩ J
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((analyticOnNhd_polylog 0).continuousOn.mono hKΩ)
  refine ⟨C + |M|, by positivity, fun ζ hζ ε hε w ν hw ↦ ?_⟩
  have hwK (a : ℕ) (ha : a < m) : ζ ^ (a + 1) * w ∈ K := by simpa using hw a ha 0 (by simp)
  have hwm : w ^ m ≠ 1 := by
    intro h
    have : NeZero m := ⟨hm⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one h
    refine Complex.slitPlane_ne_zero (hKΩ (hwK (m - i - 1) (by omega))) ?_
    rw [← pow_add, show m - i - 1 + 1 + i = m by omega, hζ.pow_eq_one, sub_self]
  rw [pochhammerRadialPsi_sub_sum_eq hζ hwm ν ε hJ, add_mul, add_mul]
  refine norm_add_le_of_le (hC ζ hζ.pow_eq_one ε hε w ν hw) ?_
  split_ifs with h
  · simp only [norm_zero]
    positivity
  · obtain rfl : J = 1 := by omega
    have hzero : ‖polylog 0 (w ^ m)‖ ≤ |M| := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < m by positivity)
      rw [← Complex.norm_natCast, ← norm_mul, ← sum_range_polylog_zero_pow_succ hζ hwm]
      refine (norm_sum_le_of_le _ fun a ha ↦
        (hM _ (hwK a (Finset.mem_range.1 ha))).trans (le_abs_self M)).trans_eq (by simp)
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
    have h2m : 1 ≤ ‖(2 * m : ℂ)‖ := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      linarith
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
    calc _ ≤ ε * ‖ν‖ ^ 2 * ‖polylog 0 (w ^ m)‖ := div_le_self (by positivity) h2m
      _ ≤ ε * (1 + ‖ν‖) ^ 2 * |M| := by gcongr; simp
      _ = _ := by ring

/-- **The Bernoulli expansion of the radial remainder in a disc.** Let `ζ` be a primitive `m`-th
root of unity, `m ≠ 0`, `ρ < 1` and `J ≥ 1`. For `‖w‖ ≤ ρ` and every shift `ν` with
`-Re ν ε / m ≤ -Log ρ / 2`, the remainder `ψ_{w,ζ}(ν, ε)` agrees with the truncated expansion
`∑_{2 ≤ r ≤ J} ε ^ (r - 1) c_r(ν)` up to `C ε ^ J (1 + ‖ν‖) ^ (J + 1)`, where `C` depends only on
`m`, `ρ` and `J`. The condition on `ν` keeps the factors of the product away from `0`. -/
theorem exists_norm_pochhammerRadialPsi_sub_sum_le_of_norm_le (hm : m ≠ 0) {ρ : ℝ} (hρ : ρ < 1)
    {J : ℕ} (hJ : 1 ≤ J) :
    ∃ C, 0 ≤ C ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ m → ∀ ε > (0 : ℝ), ∀ w ν : ℂ, ‖w‖ ≤ ρ →
      -(ν.re * ε / m) ≤ -Real.log ρ / 2 →
      ‖pochhammerRadialPsi m ζ w ν ε - ∑ r ∈ Finset.Icc 2 J,
        (ε : ℂ) ^ (r - 1) * (pochhammerRadialCoeff m ζ w r).eval ν‖ ≤
          C * ε ^ J * (1 + ‖ν‖) ^ (J + 1) := by
  have hsqrt : √ρ < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hdisc : Metric.closedBall (0 : ℂ) √ρ ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    fun z hz ↦ Complex.one_sub_mem_slitPlane_of_norm_lt_one
      ((mem_closedBall_zero_iff.1 hz).trans_lt hsqrt)
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_pochhammerRadialPsi_sub_sum_le hm (isCompact_closedBall _ _) hdisc hJ
  refine ⟨C, hC₀, fun ζ hζ ε hε w ν hw hν ↦ hC ζ hζ ε hε w ν fun a _ t ht ↦ ?_⟩
  have hρ₀ : 0 ≤ ρ := (norm_nonneg w).trans hw
  rw [mem_closedBall_zero_iff, norm_mul, norm_mul, norm_pow,
    Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hm, one_pow, one_mul, Complex.norm_exp]
  have hlog : 0 ≤ -Real.log ρ / 2 := by linarith [Real.log_nonpos hρ₀ hρ.le]
  have hre : (-(t * (ε * ((a + 1 + ν) / m))) : ℂ).re =
      t * -(ν.re * ε / m) - t * (ε * ((a + 1) / m)) := by
    rw [show (-(t * (ε * ((a + 1 + ν) / m))) : ℂ) =
      ((-(t * (ε / m)) : ℝ) : ℂ) * (((a + 1 : ℝ) : ℂ) + ν) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    ring
  have hle : (-(t * (ε * ((a + 1 + ν) / m))) : ℂ).re ≤ -Real.log ρ / 2 := by
    rw [hre]
    have h1 : 0 ≤ t * (ε * ((a + 1) / m)) := mul_nonneg ht.1 (by positivity)
    linarith [mul_le_mul_of_nonneg_left hν ht.1, mul_le_of_le_one_left hlog ht.2]
  refine (mul_le_mul (Real.exp_le_exp.2 hle) hw (norm_nonneg w) (Real.exp_pos _).le).trans ?_
  rcases hρ₀.eq_or_lt with rfl | hρ₀
  · simp
  · rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log hρ₀, inv_mul_eq_div, Real.div_sqrt]

end TauCeti
