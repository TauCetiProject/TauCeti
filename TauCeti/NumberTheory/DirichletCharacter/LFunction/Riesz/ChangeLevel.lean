/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor
import TauCeti.NumberTheory.DirichletCharacter.ArithmeticFunction
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ChangeLevel
import TauCeti.NumberTheory.SumPrimePow

/-!
# Riesz remainders of a Dirichlet character and of its primitive character

For a Dirichlet character `χ` modulo `N`, write `χ°` for the primitive character inducing it and
`E_χ` for its entire L-function (`DirichletCharacter.entireLFunction`: `L(s, χ)`, times `s - 1`
if `χ` is principal). The corrected first Riesz sum
`rieszSum (χ Λ) y + y (E_χ′/E_χ)(1)` of `χ` differs from that of `χ°` by at most
`2 (1 + log y) log N` for `y ≥ 1`.

The coefficients `χ(n) Λ(n)` and `χ°(n) Λ(n)` differ only at the powers `p ^ k` of the primes
`p ∣ N`, where the first vanishes and the second is `χ°(p) ^ k log p`; and `E_χ` is `E_{χ°}` times
the Euler factors `1 - χ°(p) p ^ (-s)` of these primes. At each such prime, the terms with
`p ^ k ≤ y` of the logarithmic derivative of the Euler factor at `1` cancel against the Riesz
weights `y / p ^ k`, leaving at most `log y / log p` terms of size at most `log p` and a geometric
tail of size at most `2 log p`.

When `χ` is principal, so is `χ°`, and the Riesz remainder of either one also subtracts
`y log y - y`; these terms cancel in the difference, which is therefore the one bounded here.
`TauCeti.PrimitiveDirichletCharacter.rieszRemainder_of` rewrites the bundled remainder of `χ°`
in this form. For the principal character modulo a prime `p`, the exact difference at
`y ≥ 1` is `log p · (K + y / (p ^ K · (p - 1)))`, where `K = ⌊log_p y⌋`.
It grows without bound, already for the principal character modulo two.

## Main results

* `DirichletCharacter.rieszSum_add_mul_logDeriv_entireLFunction_sub_primitiveCharacter`:
  the exact correction as a sum over prime factors of the modulus.
* `DirichletCharacter.rieszSum_add_mul_logDeriv_entireLFunction_one_sub_of_prime`:
  the correction for the principal character at a prime modulus.
* `DirichletCharacter.rieszSum_ite_dvd_mul_vonMangoldt`: the first Riesz sum of `ψ Λ` restricted
  to the multiples of a prime `p` is `∑_{1 ≤ k, p ^ k ≤ y} ψ(p) ^ k log p (y / p ^ k - 1)`.
* `DirichletCharacter.norm_rieszSum_add_mul_logDeriv_entireLFunction_sub_primitiveCharacter_le`:
  for `y ≥ 1`, the corrected first Riesz sums of `χ` and of `χ°` differ by at most
  `2 (1 + log y) log N`.

## References

* David Loeffler and Michael Stoll, `DirichletCharacter.LFunction_changeLevel` in
  `Mathlib.NumberTheory.LSeries.DirichletContinuation`: the deleted Euler factors under a change
  of level.
-/

public section

open ArithmeticFunction Filter Finset TauCeti

namespace DirichletCharacter

/-- The first Riesz sum of the twisted von Mangoldt coefficients `ψ(n) Λ(n)` restricted to the
multiples `n` of a prime `p` is a sum over the powers `p ^ k ≤ y`, `k ≥ 1`:
`∑_{1 ≤ k ≤ log_p ⌊y⌋} log p · ψ(p) ^ k (y / p ^ k - 1)`. -/
theorem rieszSum_ite_dvd_mul_vonMangoldt {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ}
    (hp : p.Prime) (y : ℝ) :
    rieszSum (fun n ↦ if p ∣ n then ψ n * (Λ n : ℂ) else 0) y =
      ∑ k ∈ Icc 1 (Nat.log p ⌊y⌋₊),
        (Real.log p : ℂ) * ψ p ^ k * ((y : ℂ) / (p : ℂ) ^ k - 1) := by
  rw [rieszSum_def, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log
    (fun n _ hn ↦ by simp [vonMangoldt_eq_zero_iff.mpr hn]), sum_eq_single p]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1)
    rw [ite_eq_left (dvd_pow_self p hk0), vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hp]
    simp only [Nat.cast_pow, map_pow]
    ring
  · intro q hq hqp
    refine sum_eq_zero fun k _ ↦ ?_
    have hpq : ¬p ∣ q ^ k := fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primesLE hq)).mp (hp.dvd_of_dvd_pow h)).symm
    simp [hpq]
  · intro hp'
    rw [Nat.log_of_lt (not_le.mp fun h ↦ hp' (Nat.mem_primesLE.mpr ⟨h, hp⟩))]
    simp

/-- For `r = w / p ≠ 1`, minus the Riesz terms `log p · w ^ k (y / p ^ k - 1)`, `1 ≤ k ≤ K`,
plus `y` times the logarithmic derivative at `1` of the Euler factor `1 - w p ^ (-s)`, is
`log p · (∑_{1 ≤ k ≤ K} w ^ k + y r ^ (K + 1) / (1 - r))`. -/
private theorem neg_sum_add_mul_eq {p : ℕ} {w : ℂ} (hr1 : w / p ≠ 1) (y : ℝ) (K : ℕ) :
    -(∑ k ∈ Icc 1 K, (Real.log p : ℂ) * w ^ k * ((y : ℂ) / (p : ℂ) ^ k - 1)) +
      y * (w * (p : ℂ) ^ (-1 : ℂ) * Complex.log p / (1 - w * (p : ℂ) ^ (-1 : ℂ))) =
      (Real.log p : ℂ) * (∑ k ∈ Icc 1 K, w ^ k + y * (w / p) ^ (K + 1) / (1 - w / p)) := by
  have hr1' : 1 - w / p ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hsub : w / p - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hgeom : ∑ k ∈ Icc 1 K, (w / p) ^ k = ((w / p) ^ (K + 1) - w / p) / (w / p - 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico hr1 (by omega), pow_one]
  have hsplit : ∑ k ∈ Icc 1 K, (Real.log p : ℂ) * w ^ k * ((y : ℂ) / (p : ℂ) ^ k - 1) =
      Real.log p * y * ∑ k ∈ Icc 1 K, (w / p) ^ k - Real.log p * ∑ k ∈ Icc 1 K, w ^ k := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [div_pow]
    ring
  rw [hsplit, hgeom, Complex.cpow_neg_one, ← Complex.natCast_log, ← div_eq_mul_inv]
  -- only `r = w / p` remains to be eliminated
  generalize w / (p : ℂ) = r at hr1' hsub ⊢
  field_simp
  ring

/-- The difference of the corrected Riesz sums of a character and its primitive character,
as a finite sum over the deleted Euler factors. At each prime the contribution consists of
a character sum through the cutoff and the tail of a geometric series. -/
theorem rieszSum_add_mul_logDeriv_entireLFunction_sub_primitiveCharacter {N : ℕ}
    [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    (rieszSum (fun n ↦ χ n * (Λ n : ℂ)) y + y * logDeriv χ.entireLFunction 1) -
      (rieszSum (fun n ↦ χ.primitiveCharacter n * (Λ n : ℂ)) y +
        y * logDeriv χ.primitiveCharacter.entireLFunction 1) =
      ∑ p ∈ N.primeFactors, (Real.log p : ℂ) *
        (∑ k ∈ Icc 1 (Nat.log p ⌊y⌋₊), χ.primitiveCharacter p ^ k +
          y * (χ.primitiveCharacter p / p) ^ (Nat.log p ⌊y⌋₊ + 1) /
            (1 - χ.primitiveCharacter p / p)) := by
  set b : ℕ → ℕ → ℂ := fun p n ↦ if p ∣ n then χ.primitiveCharacter n * (Λ n : ℂ) else 0
  have hsum : rieszSum (fun n ↦ χ.primitiveCharacter n * (Λ n : ℂ)) y -
      rieszSum (fun n ↦ χ n * (Λ n : ℂ)) y = ∑ p ∈ N.primeFactors, rieszSum (b p) y := by
    rw [← rieszSum_sub, ← rieszSum_sum]
    congr 1
    funext n
    rw [Pi.sub_apply, Finset.sum_apply]
    exact χ.primitiveCharacter_mul_vonMangoldt_sub_mul_vonMangoldt n
  have hlog := χ.logDeriv_entireLFunction_sub_primitiveCharacter (s := 1)
    (prod_one_sub_mul_prime_cpow_ne_zero _ (by simp))
    (χ.primitiveCharacter.entireLFunction_ne_zero_of_one_le_re (by simp))
  have heq : (rieszSum (fun n ↦ χ n * (Λ n : ℂ)) y + y * logDeriv χ.entireLFunction 1) -
      (rieszSum (fun n ↦ χ.primitiveCharacter n * (Λ n : ℂ)) y +
        y * logDeriv χ.primitiveCharacter.entireLFunction 1) =
      ∑ p ∈ N.primeFactors, (-rieszSum (b p) y +
        y * logDeriv (fun z : ℂ ↦ 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) 1) := by
    rw [sum_add_distrib, sum_neg_distrib, ← hsum, ← mul_sum, ← hlog]
    ring
  rw [heq]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [rieszSum_ite_dvd_mul_vonMangoldt _ (Nat.prime_of_mem_primeFactors hp),
    Complex.logDeriv_one_sub_mul_cpow_neg]
  apply neg_sum_add_mul_eq
  exact fun h ↦ Complex.one_sub_div_natCast_ne_zero (Nat.prime_of_mem_primeFactors hp).two_le
    (χ.primitiveCharacter.norm_le_one p) (by rw [h, sub_self])

/-- At prime modulus the principal character omits precisely the powers of that prime.
Writing `K = ⌊log_p y⌋` for `y ≥ 1`, its Riesz remainder differs from that of the
trivial character of conductor one by `log p · (K + y / (p ^ K · (p - 1)))`. -/
theorem rieszSum_add_mul_logDeriv_entireLFunction_one_sub_of_prime {p : ℕ}
    [hp : Fact p.Prime] (y : ℝ) :
    (rieszSum (fun n ↦ (1 : DirichletCharacter ℂ p) n * (Λ n : ℂ)) y +
        y * logDeriv (1 : DirichletCharacter ℂ p).entireLFunction 1) -
      (rieszSum (fun n ↦ (Λ n : ℂ)) y +
        y * logDeriv (1 : DirichletCharacter ℂ 1).entireLFunction 1) =
      ↑(Real.log p * (Nat.log p ⌊y⌋₊ + y / ((p : ℝ) ^ Nat.log p ⌊y⌋₊ * (p - 1)))) := by
  have h := rieszSum_add_mul_logDeriv_entireLFunction_sub_primitiveCharacter
    (1 : DirichletCharacter ℂ p) y
  have hlevel (M : ℕ) [NeZero M] (hM : M = 1) :
      (1 : DirichletCharacter ℂ M).entireLFunction =
        (1 : DirichletCharacter ℂ 1).entireLFunction := by
    subst M
    rfl
  have htriv (n : ℕ) :
      (1 : DirichletCharacter ℂ (1 : DirichletCharacter ℂ p).conductor) n = 1 := by
    rw [one_natCast, conductor_one]
    simp
  simp only [primitiveCharacter_one, hp.out.primeFactors, sum_singleton, hlevel _ conductor_one,
    htriv, one_mul, one_pow, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one] at h
  rw [h]
  push_cast
  congr 2
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp₁ : (p : ℂ) ≠ 1 := by exact_mod_cast hp.out.ne_one
  rw [one_div, inv_pow, pow_succ]
  field_simp

/-- The real part of the Riesz remainder of the principal character modulo a prime,
minus that of its primitive character, tends to positive infinity with the cutoff. -/
theorem tendsto_re_rieszSum_add_mul_logDeriv_entireLFunction_one_sub_atTop
    {p : ℕ} [hp : Fact p.Prime] :
    Tendsto (fun y : ℝ ↦ ((rieszSum (fun n ↦ (1 : DirichletCharacter ℂ p) n * (Λ n : ℂ)) y +
        y * logDeriv (1 : DirichletCharacter ℂ p).entireLFunction 1) -
      (rieszSum (fun n ↦ (Λ n : ℂ)) y +
        y * logDeriv (1 : DirichletCharacter ℂ 1).entireLFunction 1)).re)
      atTop atTop := by
  have hp₁ : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hK : Tendsto (fun y : ℝ ↦ Nat.log p ⌊y⌋₊) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop ((p ^ k : ℕ) : ℝ)] with y hy
    exact Nat.le_log_of_pow_le hp.out.one_lt (Nat.le_floor hy)
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_natCast_atTop_atTop.comp hK).const_mul_atTop (Real.log_pos hp₁))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  rw [rieszSum_add_mul_logDeriv_entireLFunction_one_sub_of_prime]
  simp only [Complex.ofReal_re, Function.comp_apply]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg hy (by positivity)))
    (Real.log_nonneg hp₁.le)

/-- Bound the finite character sum and its geometric tail at one prime. -/
private theorem norm_sum_add_tail_le (p : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) {y : ℝ} (hy : 1 ≤ y) :
    ‖(Real.log p : ℂ) * (∑ k ∈ Icc 1 (Nat.log p ⌊y⌋₊), w ^ k +
      y * (w / p) ^ (Nat.log p ⌊y⌋₊ + 1) / (1 - w / p))‖ ≤
      2 * (1 + Real.log y) * Real.log p := by
  -- for `p ≤ 1` both logarithms of `p` vanish
  obtain hp | hp := lt_or_ge p 2
  · interval_cases p <;> simp
  set K := Nat.log p ⌊y⌋₊
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hL : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hL2 : 1 ≤ 2 * Real.log p := by
    have h := Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans hp1)
    have hinv : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by exact_mod_cast hp)
    linarith
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  have hy0 : ⌊y⌋₊ ≠ 0 := (Nat.floor_pos.mpr hy).ne'
  -- `p ^ K ≤ y < p ^ (K + 1)`
  have hpK : (p : ℝ) ^ K ≤ y := by
    have h : ((p ^ K : ℕ) : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.pow_log_le_self p hy0
    rw [Nat.cast_pow] at h
    exact h.trans (Nat.floor_le (zero_le_one.trans hy))
  have hyK : y ≤ (p : ℝ) ^ (K + 1) := by
    have h : ⌊y⌋₊ + 1 ≤ p ^ (K + 1) := Nat.lt_pow_succ_log_self hp _
    exact (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast h)
  have hKL : K * Real.log p ≤ Real.log y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpK
  have hhead : ‖∑ k ∈ Icc 1 K, w ^ k‖ ≤ K := calc
    _ ≤ ∑ _k ∈ Icc 1 K, (1 : ℝ) := norm_sum_le_of_le _ fun k _ ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hw
    _ = K := by simp
  have htail := Complex.norm_mul_pow_div_one_sub_le (q := p) (by exact_mod_cast hp) hw
    (zero_le_one.trans hy) hyK
  rw [Complex.ofReal_natCast] at htail
  rw [norm_mul, Complex.norm_of_nonneg hL]
  calc Real.log p * ‖∑ k ∈ Icc 1 K, w ^ k + y * (w / p) ^ (K + 1) / (1 - w / p)‖
      ≤ Real.log p * (K + 2) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hhead htail)) hL
    _ ≤ 2 * (1 + Real.log y) * Real.log p := by
        linarith [mul_nonneg hly (sub_nonneg.mpr hL2)]

/-- **Riesz remainders of a character and of its primitive character.** For a Dirichlet
character `χ` modulo `N` with primitive character `χ°` and `y ≥ 1`, the corrected first Riesz sums
`rieszSum (χ Λ) y + y (E_χ′/E_χ)(1)` and `rieszSum (χ° Λ) y + y (E_{χ°}′/E_{χ°})(1)`, with
`E` the entire L-function (`DirichletCharacter.entireLFunction`), differ by at most
`2 (1 + log y) log N`. -/
theorem norm_rieszSum_add_mul_logDeriv_entireLFunction_sub_primitiveCharacter_le {N : ℕ}
    [NeZero N] (χ : DirichletCharacter ℂ N) {y : ℝ} (hy : 1 ≤ y) :
    ‖(rieszSum (fun n ↦ χ n * (Λ n : ℂ)) y + y * logDeriv χ.entireLFunction 1) -
      (rieszSum (fun n ↦ χ.primitiveCharacter n * (Λ n : ℂ)) y +
        y * logDeriv χ.primitiveCharacter.entireLFunction 1)‖ ≤
      2 * (1 + Real.log y) * Real.log N := by
  have hly : 0 ≤ 1 + Real.log y := by linarith [Real.log_nonneg hy]
  rw [rieszSum_add_mul_logDeriv_entireLFunction_sub_primitiveCharacter]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ N.primeFactors, _ ≤ ∑ p ∈ N.primeFactors, 2 * (1 + Real.log y) * Real.log p :=
        sum_le_sum fun p _ ↦ norm_sum_add_tail_le p (χ.primitiveCharacter.norm_le_one p) hy
    _ = 2 * (1 + Real.log y) * ∑ p ∈ N.primeFactors, Real.log p := (mul_sum ..).symm
    _ ≤ 2 * (1 + Real.log y) * Real.log N :=
        mul_le_mul_of_nonneg_left (Nat.sum_primeFactors_log_le N) (mul_nonneg two_pos.le hly)

end DirichletCharacter
