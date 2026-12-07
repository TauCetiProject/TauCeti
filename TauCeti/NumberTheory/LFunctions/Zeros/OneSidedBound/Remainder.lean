/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.LegendreTwist
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LocalPrimeSum
import TauCeti.NumberTheory.Chebyshev.ResidueClass

/-!
# The remainders `R_q` of the one-sided prime sum bound

Let `d` be a prime, `χ_K = (· / d)` its Legendre symbol and `q` a natural number. This file
defines

* the weight `λ_q(n) = Λ(n) (1 - χ_K(n))` if `n ≡ 1 (mod q)` and `λ_q(n) = 0` otherwise
  (`primeWeight d q`);
* the product `ψ χ_K`, a Dirichlet character modulo `q d` (`quadraticTwist d ψ`);
* the mean of logarithmic derivatives
  `G_q(s) = φ(q)⁻¹ (Σ_ψ (E'_{ψχ_K} / E_{ψχ_K}(s) - E'_ψ / E_ψ(s)) - 1)`, the sum over all
  Dirichlet characters modulo `q`, where `E_ψ = DirichletCharacter.entireLFunction ψ` is `L(s, ψ)`
  if `ψ` is not principal and the entire continuation of `(s - 1) L(s, ψ)` if it is
  (`logDerivMean d q`);
* the remainder `R_q(y) = Σ_{1 ≤ n ≤ y} λ_q(n) (1/n - 1/y) - (log y) / φ(q) - c_q` with
  `c_q = Re G_q(1)` (`primeRemainder d q`),

and proves the elementary facts about them: `0 ≤ λ_q(n) ≤ 2 Λ(n)`; the positive-part identity
`Σ_{n=1}^{A} λ_q(n) (A/n - A/z)₊ = A (R_q(z) + (log z) / φ(q) + c_q)` for `0 < z` and an
integer `A ≥ ⌊z⌋`; and the Lipschitz-type bound `|R_q(z) - R_q(y)| ≤ 13 (z - y) / y` for
`0 < y ≤ z`. The value of `c_q` is not used: it cancels in each of these statements.

The remainder `R_q(y)` compares the smoothed sum of `λ_q` up to `y` with its expected size
`(log y) / φ(q) + c_q`. A one-sided bound for the zeros of Dirichlet `L`-functions is a bound on
`R_q(y)` from one side for all large `y`: the positive-part identity writes such sums at an
integer length `A`, and the Lipschitz-type bound passes from a real `y` to nearby real points.

## Main definitions

* `TauCeti.OneSidedBound.primeWeight`, `TauCeti.OneSidedBound.quadraticTwist`,
  `TauCeti.OneSidedBound.logDerivMean`, `TauCeti.OneSidedBound.primeRemainder`.

## Main results

* `TauCeti.OneSidedBound.primeWeight_nonneg`,
  `TauCeti.OneSidedBound.primeWeight_le_two_mul_vonMangoldt`: `0 ≤ λ_q(n) ≤ 2 Λ(n)`.
* `TauCeti.OneSidedBound.sum_primeWeight_le`: `Σ_{n ≤ z} λ_q(n) ≤ 2 (log 4 + 4) z`.
* `TauCeti.OneSidedBound.sum_primeWeight_mul_max_eq`: the positive-part identity.
* `TauCeti.OneSidedBound.abs_primeRemainder_sub_le`: `|R_q(z) - R_q(y)| ≤ 13 (z - y) / y`.

## References

* The definitions and statements follow the formal proof in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207:
  `New.lambdaKResidueClass`, `New.logDerivMean`, `New.primeRemainder`,
  `New.lambdaKResidueClass_le_two_mul_vonMangoldt`, `New.primeRemainder_eq_sum` and
  `New.abs_primeRemainder_sub_le`.
-/

public section

namespace TauCeti.OneSidedBound

open ArithmeticFunction

section Remainder

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

/-- The weight `λ_q(n) = Λ(n) (1 - χ_K(n))` if `n ≡ 1 (mod q)` and `0` otherwise, with
`χ_K = (· / d)` the Legendre symbol of the prime `d`. -/
noncomputable def primeWeight (n : ℕ) : ℝ :=
  if (n : ZMod q) = 1 then Λ n * (1 - (legendreSym d n : ℝ)) else 0

/-- The definition of `primeWeight`. -/
theorem primeWeight_def (n : ℕ) :
    primeWeight d q n = if (n : ZMod q) = 1 then Λ n * (1 - (legendreSym d n : ℝ)) else 0 :=
  (rfl)

/-- The signed weight in the class `1` is the restricted von Mangoldt weight scaled by
one minus the complex-valued quadratic character. -/
theorem residueClass_smul_one_sub_quadraticChar_eq_primeWeight (n : ℕ) :
    ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod q) n •
      (1 - (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ) (n : ZMod d)) =
        (primeWeight d q n : ℂ) := by
  simp only [primeWeight_def, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
    Set.mem_ofPred_eq]
  split_ifs
  · rw [Complex.real_smul, MulChar.ringHomComp_apply, legendreSym, Int.cast_natCast]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_intCast,
      eq_intCast]
  · rw [zero_smul, Complex.ofReal_zero]

/-- At modulus one the congruence condition on `primeWeight` is automatic. -/
theorem primeWeight_one (n : ℕ) : primeWeight d 1 n = Λ n * (1 - (legendreSym d n : ℝ)) :=
  (primeWeight_def d 1 n).trans (ite_eq_left (Subsingleton.elim _ _))

/-- For a kernel truncated at `A`, multiplication by `2 log p` recovers the terms of the
Legendre-weighted von Mangoldt sum at the positive powers of `p` up to `A`, without any
assumption on the original kernel beyond `A`. -/
theorem two_mul_log_mul_localPrimeSum_ite_le_eq_sum_primeWeight {A p : ℕ} (hp : p.Prime)
    (f : ℕ → ℝ) :
    (2 * Real.log p) * localPrimeSum d p (fun n ↦ if n ≤ A then f n else 0) =
      ∑ e ∈ Finset.Icc 1 (Nat.log p A), primeWeight d 1 (p ^ e) * f (p ^ e) := by
  rw [localPrimeSum_eq_sum_Icc_log hp (N := A) (fun _ _ hA ↦ ite_eq_right hA.not_ge),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨he₁, he₂⟩ := Finset.mem_Icc.mp he
  have hA : A ≠ 0 := by rintro rfl; simp at he
  rw [ite_eq_left (Nat.pow_le_of_le_log hA he₂), primeWeight_one,
    vonMangoldt_apply_pow (Nat.ne_of_gt he₁), vonMangoldt_apply_prime hp]
  ring

/-- The product `ψ χ_K` of a Dirichlet character `ψ` modulo `q` and the quadratic character
`χ_K = (· / d)`, a Dirichlet character modulo `q d`. The second factor is Mathlib's quadratic
character of `ZMod d` with values cast to `ℂ`, which is `TauCeti.jacobiChar ℂ d` by
`TauCeti.jacobiChar_eq_ringHomComp_quadraticChar`. -/
noncomputable def quadraticTwist {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (q * d) :=
  DirichletCharacter.changeLevel (Dvd.intro d rfl) ψ *
    DirichletCharacter.changeLevel (Dvd.intro_left q rfl)
      ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ))

/-- The definition of `quadraticTwist`. -/
theorem quadraticTwist_def {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    quadraticTwist d ψ = DirichletCharacter.changeLevel (Dvd.intro d rfl) ψ *
      DirichletCharacter.changeLevel (Dvd.intro_left q rfl)
        ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)) :=
  (rfl)

/-- The value of `ψ χ_K` at a unit `a` modulo `q d`: the product of `ψ` and `χ_K` at the
reductions of `a` modulo `q` and modulo `d`. -/
@[simp]
theorem quadraticTwist_apply {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : (ZMod (q * d))ˣ) :
    quadraticTwist d ψ a =
      ψ (ZMod.cast (a : ZMod (q * d))) * quadraticChar (ZMod d) (ZMod.cast (a : ZMod (q * d))) := by
  simp [quadraticTwist_def, DirichletCharacter.changeLevel_eq_cast_of_dvd]

/-- The quadratic twist at level `q * d` is the Legendre twist by `d`. -/
theorem quadraticTwist_eq_legendreTwist {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    quadraticTwist d ψ = ψ.legendreTwist d := by
  refine MulChar.ext fun a ↦ ?_
  rw [quadraticTwist_apply, ← ZMod.intCast_zmod_cast (a : ZMod (q * d)),
    DirichletCharacter.legendreTwist_apply]
  simp [legendreSym]

/-- At a natural number `n`, the quadratic twist has value `ψ(n) (n / d)`. -/
@[simp]
theorem quadraticTwist_apply_natCast {q : ℕ} (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    quadraticTwist d ψ n = ψ n * legendreSym d n := by
  rw [quadraticTwist_eq_legendreTwist, DirichletCharacter.legendreTwist_apply_natCast]

variable [NeZero q]

/-- The signed progression weight times the totient is the sum of the differences between
the untwisted and Legendre-twisted von Mangoldt coefficients. -/
theorem totient_mul_primeWeight_eq_sum (n : ℕ) :
    (q.totient : ℂ) * (primeWeight d q n : ℂ) =
      ∑ ψ : DirichletCharacter ℂ q, (ψ n - quadraticTwist d ψ n) * (Λ n : ℂ) := by
  simp only [quadraticTwist_apply_natCast, ← mul_one_sub, mul_assoc, ← Finset.sum_mul,
    DirichletCharacter.sum_characters_eq]
  by_cases hn : (n : ZMod q) = 1 <;> simp [primeWeight_def, hn, NeZero.ne q]
  ring

/-- The mean of logarithmic derivatives
`G_q(s) = φ(q)⁻¹ (Σ_ψ (E'_{ψχ_K} / E_{ψχ_K}(s) - E'_ψ / E_ψ(s)) - 1)`, the sum over all
Dirichlet characters `ψ` modulo `q`. -/
noncomputable def logDerivMean (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (logDeriv (quadraticTwist d ψ).entireLFunction s - logDeriv ψ.entireLFunction s) - 1) /
      (Nat.totient q : ℂ)

/-- The definition of `logDerivMean`. -/
theorem logDerivMean_def (s : ℂ) :
    logDerivMean d q s =
      (∑ ψ : DirichletCharacter ℂ q,
        (logDeriv (quadraticTwist d ψ).entireLFunction s -
          logDeriv ψ.entireLFunction s) - 1) / (Nat.totient q : ℂ) :=
  (rfl)

/-- The remainder `R_q(y) = Σ_{1 ≤ n ≤ y} λ_q(n) (1/n - 1/y) - (log y) / φ(q) - c_q`, with
`c_q = Re G_q(1)` the real part of `logDerivMean d q 1`. -/
noncomputable def primeRemainder (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, primeWeight d q n * (1 / (n : ℝ) - 1 / y) -
    Real.log y / (Nat.totient q : ℝ) - (logDerivMean d q 1).re

/-- The definition of `primeRemainder`. -/
theorem primeRemainder_def (y : ℝ) :
    primeRemainder d q y =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, primeWeight d q n * (1 / (n : ℝ) - 1 / y) -
        Real.log y / (Nat.totient q : ℝ) - (logDerivMean d q 1).re :=
  (rfl)

end Remainder

section Bounds

/-- The weight vanishes when the Legendre prime divides the progression modulus: any
`n ≡ 1 (mod q)` is then `1` modulo `d`, so its Legendre symbol is `1`. -/
@[simp]
theorem primeWeight_eq_zero_of_dvd_level {d q : ℕ} [Fact d.Prime] (hdq : d ∣ q) (n : ℕ) :
    primeWeight d q n = 0 := by
  by_cases hn : (n : ZMod q) = 1
  · have hnd : (n : ZMod d) = 1 := by
      have hm := congrArg (ZMod.castHom hdq (ZMod d)) hn
      rw [map_one, ZMod.castHom_apply, ZMod.cast_natCast hdq] at hm
      exact hm
    simp [primeWeight_def, hn, legendreSym, hnd]
  · simp [primeWeight_def, hn]

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

/-- The weight `λ_q` is nonnegative. -/
theorem primeWeight_nonneg (n : ℕ) : 0 ≤ primeWeight d q n := by
  rw [primeWeight_def]
  split_ifs
  · refine mul_nonneg vonMangoldt_nonneg (sub_nonneg.2 ?_)
    -- the Legendre symbol takes the values `0`, `1` and `-1`
    rcases quadraticChar_isQuadratic (ZMod d) (n : ZMod d) with h | h | h <;>
      norm_num [legendreSym, h]
  · exact le_rfl

/-- The weight `λ_q` is at most twice the von Mangoldt function. -/
theorem primeWeight_le_two_mul_vonMangoldt (n : ℕ) : primeWeight d q n ≤ 2 * Λ n := by
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  rw [primeWeight_def]
  split_ifs
  · rw [mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ hΛ
    -- the Legendre symbol takes the values `0`, `1` and `-1`
    rcases quadraticChar_isQuadratic (ZMod d) (n : ZMod d) with h | h | h <;>
      norm_num [legendreSym, h]
  · linarith

/-- Chebyshev's bound for the weight: `Σ_{1 ≤ n ≤ z} λ_q(n) ≤ 2 (log 4 + 4) z` for `z ≥ 0`,
from `λ_q ≤ 2 Λ` and `Chebyshev.psi_le_const_mul_self`. -/
theorem sum_primeWeight_le {z : ℝ} (hz : 0 ≤ z) :
    ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, primeWeight d q n ≤ 2 * (Real.log 4 + 4) * z := by
  have hψ : ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n = Chebyshev.psi z := by
    rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  calc ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, primeWeight d q n
      ≤ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, 2 * Λ n :=
        Finset.sum_le_sum fun n _ ↦ primeWeight_le_two_mul_vonMangoldt d q n
    _ = 2 * Chebyshev.psi z := by rw [← Finset.mul_sum, hψ]
    _ ≤ 2 * (Real.log 4 + 4) * z := by
        linarith [Chebyshev.psi_le_const_mul_self hz]

/-- For the Legendre prime `2`, only even prime powers contribute to the weight, so its
sum up to `t ≥ 1` is at most `log t`. -/
theorem sum_primeWeight_two_le_log {q : ℕ} {t : ℝ} (ht : 1 ≤ t) :
    ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, primeWeight 2 q n ≤ Real.log t := by
  refine le_trans (b := Chebyshev.psiAP 2 0 t) ?_ (Chebyshev.psiAP_zero_le_log Nat.prime_two ht)
  rw [Chebyshev.psiAP_def, Finset.sum_filter, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  by_cases hn : (n : ZMod 2) = 0
  · simp only [primeWeight_def, legendreSym, Int.cast_natCast, hn, quadraticChar_zero,
      Int.cast_zero, sub_zero, mul_one, ite_true]
    split_ifs <;> simp [vonMangoldt_nonneg]
  · simp [primeWeight_def, legendreSym, hn,
      quadraticChar_eq_one_of_char_two (ZMod.ringChar_zmod_n 2) hn]

/-- For `0 < y` and `⌊y⌋ ≤ N`, a sum against `(1/n - 1/y)₊` over `1 ≤ n ≤ N` is the sum
against `1/n - 1/y` over `1 ≤ n ≤ y`. -/
private lemma sum_mul_max_eq (f : ℕ → ℝ) {y : ℝ} (hy : 0 < y) {N : ℕ} (hN : ⌊y⌋₊ ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, f n * max (1 / (n : ℝ) - 1 / y) 0 =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (1 / (n : ℝ) - 1 / y) := by
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hN) ?_]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.1 hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn₁
    rw [max_eq_left (sub_nonneg.2 (one_div_le_one_div_of_le hn₀
      ((Nat.le_floor_iff hy.le).1 hn₂)))]
  · intro n hn hn'
    have hyn : y < n := (Nat.floor_lt hy.le).1 <|
      Nat.lt_of_not_le fun h ↦ hn' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, h⟩)
    rw [max_eq_right (sub_nonpos.2 (one_div_le_one_div_of_le hy hyn.le)), mul_zero]

/-- **The positive-part identity.** For `0 < z` and a natural number `A ≥ ⌊z⌋` (in particular
for `0 < z ≤ A`), `Σ_{n=1}^{A} λ_q(n) (A/n - A/z)₊ = A (R_q(z) + (log z) / φ(q) + c_q)`. -/
theorem sum_primeWeight_mul_max_eq [NeZero q] {z : ℝ} (hz : 0 < z) {A : ℕ} (hA : ⌊z⌋₊ ≤ A) :
    ∑ n ∈ Finset.Icc 1 A, primeWeight d q n * max ((A : ℝ) / n - A / z) 0 =
      A * (primeRemainder d q z + Real.log z / (Nat.totient q : ℝ) +
        (logDerivMean d q 1).re) := by
  have hA₀ : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have h : ∀ n : ℕ, primeWeight d q n * max ((A : ℝ) / n - A / z) 0 =
      A * (primeWeight d q n * max (1 / (n : ℝ) - 1 / z) 0) := fun n ↦ by
    have hA' : (A : ℝ) / n - A / z = A * (1 / n - 1 / z) := by ring
    have hmax : max ((A : ℝ) * (1 / n - 1 / z)) 0 = A * max (1 / (n : ℝ) - 1 / z) 0 := by
      rw [mul_max_of_nonneg _ _ hA₀, mul_zero]
    rw [hA', hmax]
    ring
  simp only [h]
  rw [← Finset.mul_sum, sum_mul_max_eq _ hz hA, primeRemainder_def]
  ring

/-- The smoothed sums at `y ≤ z` differ by at most `(1/y - 1/z) Σ_{n ≤ z} f(n)` for `f ≥ 0`. -/
private lemma sum_sub_sum_mem_Icc (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {y z : ℝ} (hy : 0 < y)
    (hyz : y ≤ z) :
    0 ≤ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, f n * (1 / (n : ℝ) - 1 / z) -
        ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (1 / (n : ℝ) - 1 / y) ∧
      ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, f n * (1 / (n : ℝ) - 1 / z) -
        ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (1 / (n : ℝ) - 1 / y) ≤
      (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, f n) * (1 / y - 1 / z) := by
  rw [← sum_mul_max_eq f hy (Nat.floor_le_floor hyz), ← sum_mul_max_eq f (hy.trans_le hyz) le_rfl,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  have hyz' : 1 / z ≤ 1 / y := one_div_le_one_div_of_le hy hyz
  constructor
  · refine Finset.sum_nonneg fun n _ ↦ ?_
    rw [← mul_sub]
    exact mul_nonneg (hf n) (sub_nonneg.2 (max_le_max (by linarith) le_rfl))
  · refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hf n)
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (1 / (n : ℝ) - 1 / y) 0])
      (by linarith [le_max_right (1 / (n : ℝ) - 1 / y) 0])

/-- **The Lipschitz-type bound** `|R_q(z) - R_q(y)| ≤ 13 (z - y) / y` for `0 < y ≤ z`. -/
theorem abs_primeRemainder_sub_le [NeZero q] {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    |primeRemainder d q z - primeRemainder d q y| ≤ 13 * (z - y) / y := by
  -- No integrals: with `t = (z - y) / y`, the smoothed sums differ by a quantity in
  -- `[0, (1/y - 1/z) Σ_{n ≤ z} λ_q(n)] ⊆ [0, 2 (log 4 + 4) t]` (`sum_sub_sum_mem_Icc` and
  -- Chebyshev's bound), the logarithmic terms by `log (z / y) / φ(q) ∈ [0, t]`, and `c_q` cancels.
  have hz : 0 < z := hy.trans_le hyz
  obtain ⟨h₀, h₁⟩ := sum_sub_sum_mem_Icc _ (primeWeight_nonneg d q) hy hyz
  have hS := sum_primeWeight_le d q hz.le
  have ht : (1 / y - 1 / z) * z = (z - y) / y := by field_simp
  have hD : (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, primeWeight d q n) * (1 / y - 1 / z) ≤
      2 * (Real.log 4 + 4) * ((z - y) / y) :=
    calc _ ≤ 2 * (Real.log 4 + 4) * z * (1 / y - 1 / z) :=
          mul_le_mul_of_nonneg_right hS (sub_nonneg.2 (one_div_le_one_div_of_le hy hyz))
      _ = 2 * (Real.log 4 + 4) * ((z - y) / y) := by rw [← ht]; ring
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hlog : Real.log z - Real.log y ≤ (z - y) / y := by
    have hzy : z / y - 1 = (z - y) / y := by field_simp
    rw [← Real.log_div hz.ne' hy.ne', ← hzy]
    exact Real.log_le_sub_one_of_pos (div_pos hz hy)
  have hlog₀ : 0 ≤ Real.log z - Real.log y := sub_nonneg.2 (Real.log_le_log hy hyz)
  have hL := div_le_self hlog₀ hφ
  have hL₀ := div_nonneg hlog₀ (zero_le_one.trans hφ)
  have h4 : Real.log 4 ≤ 2 := by
    have h2 := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    have h22 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h22, Real.log_pow]
    push_cast
    linarith
  have h4t := mul_le_mul_of_nonneg_right h4 (div_nonneg (sub_nonneg.2 hyz) hy.le)
  have hLsub : Real.log z / Nat.totient q - Real.log y / Nat.totient q =
      (Real.log z - Real.log y) / Nat.totient q := by ring
  rw [primeRemainder_def, primeRemainder_def, mul_div_assoc, abs_le]
  constructor <;> linarith

end Bounds

end TauCeti.OneSidedBound
