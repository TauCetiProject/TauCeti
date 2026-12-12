/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk, The PrimeNumberTheoremAnd contributors, The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.LSeries.EulerProduct
import TauCeti.NumberTheory.LSeries.Positivity

/-!
# The Dirichlet series of the square of the Möbius function

The squarefree-indicator series converges absolutely exactly on `Re s > 1`, so its abscissa of
absolute convergence is `1`: at `s = 1` its terms at the primes are the divergent `1/p`. On
`Re s > 1` it satisfies `ζ(s) = ζ(2s) L(μ²,s)`. Its local factor at a prime is `1 + p^(-s)`.
At index zero the coefficient and the Dirichlet-series term are both zero.

The argument is adapted from `zeta_alt` and its Möbius-square Euler-product stages in
[Arend Mellendijk and the PNT+ contributors, Prime Number Theorem and More][PNT].
Specializing to real `σ > 1`
gives the real identity `∑ |μ(n)| n^(-σ) = ζ(σ)/ζ(2σ)`.

For a positive integer `N`, `TauCeti.tsum_coprime_nat_rpow_eq` expresses the real zeta series
restricted to indices coprime to `N` by a finite Möbius sum times the unrestricted series.
At exponent two, `TauCeti.tsum_coprime_moebius_div_sq` gives
`∑_{(d,q)=1} μ(d)/d² = (6/π²) ∏_{p∣q} (1 - p⁻²)⁻¹` for positive `q`.
This uses Mathlib's principal-character formula
`DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta` and `riemannZeta_two`.

Comparing it termwise with `1/L(χ,s) = ∑ χ(n) μ(n) n^(-s)` gives, for every Dirichlet character
`χ`, the lower bound `ζ(2σ)/ζ(σ) ≤ |L(χ,s)|` for `σ = Re s > 1`. For `ζ` itself this is
`1/|ζ(s)| ≤ ζ(σ)/ζ(2σ)`. The bound for `ζ` is
`norm_riemannZeta_ratio_le_on_verticalLine` in
`PrimeNumberTheoremAnd/Mathlib/NumberTheory/LSeries/RiemannZetaConvexity.lean` of [PNTConvexity],
which proves it through the Euler product.

[PNT]: https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/05076dfe4e396e6dbdea50fde395a5154341f59e/PrimeNumberTheoremAnd/IwaniecKowalskiCh1.lean#L1530-L1696
[PNTConvexity]: https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/f761e9afa785412f0df0a0de48ef807996a9456f/PrimeNumberTheoremAnd/Mathlib/NumberTheory/LSeries/RiemannZetaConvexity.lean#L35-L54
-/

public section

open Nat Complex
open scoped ArithmeticFunction.Moebius LSeries.notation ComplexOrder

namespace TauCeti

/-- The Möbius-square and Möbius Dirichlet-series terms have the same norm. -/
private theorem norm_term_moebius_sq (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun n ↦ (μ n : ℂ) ^ 2) s n‖ = ‖LSeries.term ↗μ s n‖ := by
  simp only [LSeries.norm_term_eq]
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

/-- The Dirichlet series of the square of the Möbius function converges absolutely exactly on
`Re s > 1`. -/
theorem LSeriesSummable_moebius_sq_iff {s : ℂ} :
    LSeriesSummable (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2) s ↔ 1 < s.re := by
  constructor
  · intro hf
    by_contra! hs
    have hf1 : LSeriesSummable (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2) 1 :=
      hf.of_re_le_re (by simpa using hs)
    refine Nat.Primes.not_summable_one_div ((hf1.comp_injective Subtype.val_injective).norm.congr
      fun p ↦ ?_)
    simp [p.prop.ne_zero, ArithmeticFunction.moebius_apply_prime p.prop]
  · intro hs
    rw [LSeriesSummable, ← summable_norm_iff, funext (norm_term_moebius_sq s)]
    exact (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).norm

/-- The abscissa of absolute convergence of the Dirichlet series of the square of the Möbius
function is one. -/
theorem abscissaOfAbsConv_moebius_sq :
    _root_.LSeries.abscissaOfAbsConv (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2) = 1 :=
  (LSeries.abscissaOfAbsConv_eq_of_LSeriesSummable_iff fun _ ↦
    LSeriesSummable_moebius_sq_iff).trans EReal.coe_one

private theorem moebius_sq_prime_pow_sum {s : ℂ} {p : Nat.Primes} :
    (∑' e : ℕ, _root_.LSeries.term (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2)
      s (p.val ^ e)) = 1 + (p : ℂ) ^ (-s) := by
  rw [tsum_eq_sum (s := {0, 1})]
  · have hμ := ArithmeticFunction.moebius_apply_prime p.prop
    simp [TauCeti.LSeries.term_pow p p.prop.ne_zero, hμ]
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    rw [TauCeti.LSeries.term_pow p p.prop.ne_zero e]
    simp [ArithmeticFunction.moebius_apply_prime_pow p.prop he.1, he.2]

/-- The Möbius-square Dirichlet series has the squarefree Euler product on `Re s > 1`. -/
theorem LSeries_moebius_sq_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ 1 + (p : ℂ) ^ (-s))
      (_root_.LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2) s) := by
  have hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      (ArithmeticFunction.moebius (m * n) : ℂ) ^ 2 =
        (ArithmeticFunction.moebius m : ℂ) ^ 2 *
          (ArithmeticFunction.moebius n : ℂ) ^ 2 := by
    intro m n _ _ hmn
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn]
    push_cast
    ring
  have hp : HasProd (fun p : Nat.Primes ↦ ∑' e : ℕ,
      _root_.LSeries.term (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2) s (p.val ^ e))
      (_root_.LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2) s) :=
    EulerProduct.eulerProduct_hasProd (by simp)
    (TauCeti.LSeries.term_mul_of_coprime hmul)
      (LSeriesSummable_moebius_sq_iff.mpr hs).norm
    (_root_.LSeries.term_zero (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2) s)
  simpa only [moebius_sq_prime_pow_sum] using hp

/-- The Möbius-square series gives the Euler correction `ζ(s) = ζ(2s) L(μ²,s)`
throughout the full complex half-plane `Re s > 1`. -/
theorem riemannZeta_eq_mul_LSeries_moebius_sq {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = riemannZeta (2 * s) *
      _root_.LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2) s := by
  have hs2 := one_lt_re_two_mul hs
  have hfactor (p : Nat.Primes) :
      (1 - (p : ℂ) ^ (-(2 * s)))⁻¹ * (1 + (p : ℂ) ^ (-s)) =
        (1 - (p : ℂ) ^ (-s))⁻¹ := by
    have hexp : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
      have hneg : -(2 * s) = -s + -s := by ring
      rw [hneg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr p.prop.ne_zero), pow_two]
    have h1 := Complex.one_sub_prime_cpow_ne_zero p.prop hs
    have h2 := Complex.one_sub_prime_cpow_ne_zero p.prop hs2
    rw [hexp] at h2 ⊢
    field_simp
    ring
  have hprod := (riemannZeta_eulerProduct_hasProd hs2).mul
    (LSeries_moebius_sq_eulerProduct_hasProd hs)
  have H : HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹)
      (riemannZeta (2 * s) *
        _root_.LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ) ^ 2) s) := by
    simpa only [hfactor] using hprod
  exact (riemannZeta_eulerProduct_hasProd hs).unique H

/-- Removing multiples of the primes dividing `N` from the real zeta series multiplies
its sum by the finite Möbius divisor sum. -/
theorem tsum_coprime_nat_rpow_eq {N : ℕ} (hN : N ≠ 0) {s : ℝ} (hs : 1 < s) :
    (∑' m : {m : ℕ // 0 < m ∧ m.Coprime N}, (m.val : ℝ) ^ (-s)) =
      (∑ r ∈ N.divisors, (μ r : ℝ) * (r : ℝ) ^ (-s)) * ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  classical
  let f (m : ℕ) := (m : ℝ) ^ (-s)
  have hsum : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hmem (r m : ℕ) : m ∈ Set.range (r * ·) ↔ (r : ℤ) ∣ (m : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact exists_congr fun _ ↦ eq_comm
  calc
    _ = ∑' m : ℕ, ∑ r ∈ N.divisors, (μ r : ℝ) * (Set.range (r * ·)).indicator f m := by
      refine (tsum_subtype {m : ℕ | 0 < m ∧ m.Coprime N} f).trans (tsum_congr fun m ↦ ?_)
      -- Positivity excludes only the zero index, whose summand already vanishes.
      rcases eq_or_ne m 0 with rfl | hm
      · simp [f, Real.zero_rpow (by linarith : -s ≠ 0)]
      · simpa only [Set.indicator_apply, hmem, Set.mem_ofPred_eq, Nat.pos_of_ne_zero hm, true_and,
          Nat.isCoprime_iff_coprime, Nat.coprime_comm, Finset.sum_mul, mul_ite, ite_mul,
          mul_zero, zero_mul, one_mul] using
          congrArg (· * f m)
            (ArithmeticFunction.sum_moebius_divisors_ite_dvd (K := ℝ) hN (m : ℤ)).symm
    _ = _ := by
      rw [Summable.tsum_finsetSum fun r _ ↦ (hsum.indicator (Set.range (r * ·))).mul_left _,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      -- The multiples of each positive divisor are indexed by multiplication by that divisor.
      rw [tsum_mul_left, ← tsum_subtype _ f, tsum_range f
        (mul_right_injective₀ (Nat.pos_of_mem_divisors hr).ne')]
      simp only [f, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        tsum_mul_left, mul_assoc]

/-- The real Möbius coefficient divided by the square of the index, restricted to indices
coprime to the modulus. -/
noncomputable def coprimeMoebiusTerm (q d : ℕ) : ℝ :=
  if d.Coprime q then (μ d : ℝ) * (1 / (d : ℝ) ^ 2) else 0

/-- The coprime Möbius term is the reciprocal-square weighted coefficient on coprime
indices and zero elsewhere. -/
theorem coprimeMoebiusTerm_def (q d : ℕ) :
    coprimeMoebiusTerm q d = if d.Coprime q then (μ d : ℝ) * (1 / (d : ℝ) ^ 2) else 0 := (rfl)

/-- When the index and modulus have gcd one, the term is the Möbius coefficient divided by the
square of the index. The gcd hypothesis matches the normal form used by `simp`. -/
@[simp] theorem coprimeMoebiusTerm_of_gcd_eq_one {q d : ℕ} (h : d.gcd q = 1) :
    coprimeMoebiusTerm q d = (μ d : ℝ) * (1 / (d : ℝ) ^ 2) := by
  rw [coprimeMoebiusTerm_def, ite_eq_left (Nat.coprime_iff_gcd_eq_one.mpr h)]

/-- At an index coprime to the modulus, the term is the Möbius coefficient divided by its
square. -/
theorem coprimeMoebiusTerm_of_coprime {q d : ℕ} (h : d.Coprime q) :
    coprimeMoebiusTerm q d = (μ d : ℝ) * (1 / (d : ℝ) ^ 2) :=
  coprimeMoebiusTerm_of_gcd_eq_one (Nat.coprime_iff_gcd_eq_one.mp h)

/-- At an index sharing a factor with the modulus, the term is zero. -/
@[simp] theorem coprimeMoebiusTerm_of_not_coprime {q d : ℕ} (h : ¬d.Coprime q) :
    coprimeMoebiusTerm q d = 0 := by
  rw [coprimeMoebiusTerm_def, ite_eq_right h]

/-- The coprime Möbius term at index zero vanishes for every modulus. -/
@[simp] theorem coprimeMoebiusTerm_zero_right (q : ℕ) : coprimeMoebiusTerm q 0 = 0 := by
  by_cases h : Nat.Coprime 0 q
  · rw [coprimeMoebiusTerm_of_coprime h]
    simp
  · exact coprimeMoebiusTerm_of_not_coprime h

/-- The coprime Möbius term at index one is one for every modulus. -/
@[simp high] theorem coprimeMoebiusTerm_one_right (q : ℕ) : coprimeMoebiusTerm q 1 = 1 := by
  rw [coprimeMoebiusTerm_of_coprime (Nat.coprime_one_left q)]
  simp

/-- The coprime Möbius term is bounded in norm by the reciprocal square. -/
theorem norm_coprimeMoebiusTerm_le (q d : ℕ) :
    ‖coprimeMoebiusTerm q d‖ ≤ 1 / (d : ℝ) ^ 2 := by
  by_cases h : d.Coprime q
  · rw [Real.norm_eq_abs, coprimeMoebiusTerm_of_coprime h]
    exact (ArithmeticFunction.abs_moebius_mul_le d _).trans_eq (abs_of_nonneg (by positivity))
  · rw [coprimeMoebiusTerm_of_not_coprime h, norm_zero]
    positivity

/-- The coprime Möbius terms form a summable real series. -/
theorem summable_coprimeMoebiusTerm (q : ℕ) : Summable (coprimeMoebiusTerm q) :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded (norm_coprimeMoebiusTerm_le q)

/-- Truncating the coprime Möbius series at a positive index `T` gives an error of
absolute value at most `1 / T`. -/
theorem abs_tsum_coprimeMoebiusTerm_sub_sum_le (q T : ℕ) (hT : 0 < T) :
    |(∑' d : ℕ, coprimeMoebiusTerm q d) -
      ∑ d ∈ Finset.range (T + 1), coprimeMoebiusTerm q d| ≤ 1 / (T : ℝ) := by
  have hg : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  rw [← (summable_coprimeMoebiusTerm q).sum_add_tsum_nat_add (T + 1), add_sub_cancel_left]
  have hgShift := (summable_nat_add_iff (T + 1)).mpr hg
  refine (tsum_of_norm_bounded hgShift.hasSum
    (fun k ↦ norm_coprimeMoebiusTerm_le q (k + (T + 1)))).trans ?_
  simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
    tsum_one_div_natCast_add_add_one_sq_le hT

/-- For every modulus, the coprime Möbius series has absolute value at most two. -/
theorem abs_tsum_coprimeMoebiusTerm_le (q : ℕ) :
    |∑' d : ℕ, coprimeMoebiusTerm q d| ≤ 2 := by
  have hTail := abs_tsum_coprimeMoebiusTerm_sub_sum_le q 1 one_pos
  have hsum : ∑ d ∈ Finset.range (1 + 1), coprimeMoebiusTerm q d = 1 := by
    simp [Finset.sum_range_succ]
  rw [hsum, Nat.cast_one, div_one, abs_le] at hTail
  rw [abs_le]
  constructor <;> linarith

/-- At exponent two, the Möbius series over integers coprime to a positive modulus equals
`6 / π²` times the reciprocal Euler factors at primes dividing the modulus. -/
theorem tsum_coprime_moebius_div_sq (q : ℕ) (hq : 0 < q) :
    (∑' d : ℕ, coprimeMoebiusTerm q d) =
      (6 / Real.pi ^ 2) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  let : NeZero q := ⟨hq.ne'⟩
  have hre : 1 < (2 : ℂ).re := by norm_num
  have h := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ q) hre
  have hTriv := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q)
    (by norm_num : (2 : ℂ) ≠ 1)
  simp only [DirichletCharacter.LFunctionTrivChar, riemannZeta_two] at hTriv
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hre, hTriv] at h
  have hsum : _root_.LSeries ((fun d : ℕ ↦ (1 : DirichletCharacter ℂ q) d) *
      (fun d ↦ (μ d : ℂ))) 2 =
      ((∑' d : ℕ, coprimeMoebiusTerm q d) : ℝ) := by
    rw [_root_.LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd
    · simp [_root_.LSeries.term]
    · by_cases hc : d.Coprime q
      · have hu := (ZMod.isUnit_iff_coprime d q).mpr hc
        rw [coprimeMoebiusTerm_of_coprime hc]
        simp [_root_.LSeries.term, hd, MulChar.one_apply hu, div_eq_mul_inv]
      · have hu : ¬IsUnit (d : ZMod q) := mt (ZMod.isUnit_iff_coprime d q).mp hc
        rw [coprimeMoebiusTerm_of_not_coprime hc]
        simp [_root_.LSeries.term, hd, MulChar.map_nonunit _ hu]
  rw [hsum] at h
  simp only [Complex.cpow_neg, Complex.cpow_two, ← one_div] at h
  have hprod : Complex.ofReal (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) =
      ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ) ^ 2) := by
    simp
  have hreal : ((∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) * (Real.pi ^ 2 / 6)) *
      (∑' d : ℕ, coprimeMoebiusTerm q d) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, hprod, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one] using h
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  calc
    _ = (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) / (Real.pi ^ 2 / 6) := by
      apply (eq_div_iff hpi).mpr
      rw [Finset.prod_inv_distrib]
      apply eq_inv_of_mul_eq_one_right
      simpa only [mul_assoc, mul_comm (Real.pi ^ 2 / 6)] using hreal
    _ = _ := by rw [div_eq_mul_inv, inv_div, mul_comm]

end TauCeti

namespace DirichletCharacter

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-- For `1 < re s`, `‖L(χ, s)‖` is bounded below by `ζ(2 re s)/ζ(re s)`, uniformly in the positive
level `N` and the character `χ`. -/
theorem norm_riemannZeta_two_mul_re_div_le_norm_LFunction [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta (2 * s.re) / riemannZeta s.re‖ ≤ ‖LFunction χ s‖ := by
  have hσ : 1 < (s.re : ℂ).re := by simpa using hs
  have hσ2 : 1 < (2 * (s.re : ℂ)).re := by simpa using (by linarith : (1 : ℝ) < 2 * s.re)
  have hμ2 := TauCeti.LSeriesSummable_moebius_sq_iff.mpr hσ
  have hnn : 0 ≤ fun n ↦ (μ n : ℂ) ^ 2 := fun n ↦ by
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  have hinv := LSeries.mul_mu_eq_one χ hs
  have hζ2 : riemannZeta (2 * s.re) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hσ2
  have hχμ : L (↗χ * ↗μ) s ≠ 0 := right_ne_zero_of_mul_eq_one hinv
  have hbound : ‖L (↗χ * ↗μ) s‖ ≤ ‖L (fun n ↦ (μ n : ℂ) ^ 2) s.re‖ := by
    calc _ ≤ ∑' n, ‖LSeries.term (fun n ↦ (μ n : ℂ) ^ 2) s.re n‖ := by
          refine tsum_of_norm_bounded hμ2.norm.hasSum fun n ↦ ?_
          calc ‖LSeries.term (↗χ * ↗μ) s n‖ ≤ ‖LSeries.term ↗μ s n‖ :=
                LSeries.norm_term_le s
                  (by simpa using mul_le_of_le_one_left (norm_nonneg (μ n : ℂ)) (χ.norm_le_one n))
            _ = _ := by
                rw [← TauCeti.norm_term_moebius_sq, LSeries.norm_term_eq, LSeries.norm_term_eq,
                  ofReal_re]
      _ = (L (fun n ↦ (μ n : ℂ) ^ 2) s.re).re := by
          rw [TauCeti.LSeries.LSeries_eq_ofReal_tsum_norm_of_nonneg hnn, ofReal_re]
      _ ≤ _ := re_le_norm _
  rw [TauCeti.riemannZeta_eq_mul_LSeries_moebius_sq hσ, div_mul_cancel_left₀ hζ2, norm_inv,
    LFunction_eq_LSeries χ hs, eq_inv_of_mul_eq_one_left hinv, norm_inv]
  exact inv_anti₀ (norm_pos_iff.2 hχμ) hbound

end DirichletCharacter

namespace TauCeti

/-- For `1 < re s`, `1/‖ζ(s)‖` is at most `ζ(re s)/ζ(2 re s)`. -/
theorem inv_norm_riemannZeta_le_norm_riemannZeta_re_div {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖⁻¹ ≤ ‖riemannZeta s.re / riemannZeta (2 * s.re)‖ := by
  have hζ : riemannZeta s.re ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using hs)
  have hζ2 : riemannZeta (2 * s.re) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using (by linarith : (1 : ℝ) < 2 * s.re))
  have h := (1 : DirichletCharacter ℂ 1).norm_riemannZeta_two_mul_re_div_le_norm_LFunction hs
  rw [DirichletCharacter.LFunction_modOne_eq] at h
  rw [← inv_div, norm_inv]
  exact inv_anti₀ (norm_pos_iff.2 (div_ne_zero hζ2 hζ)) h

end TauCeti
