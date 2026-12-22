/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic.Simproc.Factors
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusDivisibility

/-!
# Oesterlé's ramified-prime weight

For a natural number `d`, let `P(d)` be the set of distinct primes dividing `d` with the largest
one removed (empty when `d` has at most one prime factor). Oesterlé's weight is

`θ(d) = ∏_{p ∈ P(d)} (1 - ⌊2√p⌋ / (p + 1))`.

It is the factor by which ramified primes other than the largest weaken the effective lower bound
for the class number `h` of an imaginary quadratic field of discriminant `-d` obtained by
Goldfeld's method: Oesterlé proves `θ(d) log d ≤ 7000 h`, and `θ(d) log d ≤ 55 h` when `5077 ∤ d`.
The factor `1 - ⌊2√p⌋ / (p + 1)` arises from an Euler factor `1 + a_p / p + 1 / p` of an elliptic
`L`-function, divided by `1 + 1 / p`, via the Hasse bound `|a_p| ≤ ⌊2√p⌋`.

Only the distinct prime divisors enter, not their multiplicities. Every factor at a prime lies in
`[1/4, 1)`; the factors at `2, 3, 5, 7` are `1/3, 1/4, 1/3, 3/8`, so they are not monotone in `p`,
and from `11` on they are at least `1/2`. Hence `0 < θ(d) ≤ 1`, with `θ(d) = 1` exactly when `d` has
at most one prime factor. By genus theory this is the case for the absolute discriminant of an
imaginary quadratic field of odd class number.

## Main definitions

* `Nat.ramifiedWeightFactor p`: the factor `1 - ⌊2√p⌋ / (p + 1)`.
* `Nat.ramifiedWeight d`: the weight `θ(d)`.

## Main results

* `Nat.ramifiedWeightFactor_eq`: `⌊2√p⌋ = Nat.sqrt (4 p)`, and
  `Nat.ramifiedWeightFactor_eq_of_mul_self_le_of_lt`, which reduces concrete values of the factor to
  the bounds `s * s ≤ 4 p < (s + 1) * (s + 1)` and `norm_num`.
* `Nat.one_div_four_le_ramifiedWeightFactor`, `Nat.ramifiedWeightFactor_lt_one`: every factor at a
  prime lies in `[1/4, 1)`.
* `Nat.one_div_two_le_ramifiedWeightFactor`: the factor is at least `1/2` from `p = 11` on.
* `Nat.ramifiedWeight_pos`, `Nat.ramifiedWeight_le_one`: `0 < θ(d) ≤ 1`.
* `Nat.ramifiedWeight_eq_one_iff`: `θ(d) = 1` if and only if `d` has at most one prime factor.
* `Nat.ramifiedWeight_eq_of_primeFactors_eq`: `θ(d)` depends only on the prime factors of `d`.
* `TauCeti.Multiquadratic.ramifiedWeight_natAbs_discr_eq_one_of_odd_classNumber`: `θ(d) = 1` for
  an imaginary quadratic field of odd class number.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1984/85), Astérisque 121–122, Theorem 1, p. 310, and the values of the factors,
  p. 311.
-/

public section

open Finset

namespace Nat

/-- The factor `1 - ⌊2√p⌋ / (p + 1)` that a ramified prime `p` contributes to Oesterlé's weight
`Nat.ramifiedWeight`. At a prime it lies in `[1/4, 1)`. -/
noncomputable def ramifiedWeightFactor (p : ℕ) : ℝ :=
  1 - (⌊2 * √(p : ℝ)⌋₊ : ℝ) / (p + 1)

theorem ramifiedWeightFactor_def (p : ℕ) :
    ramifiedWeightFactor p = 1 - (⌊2 * √(p : ℝ)⌋₊ : ℝ) / (p + 1) :=
  (rfl)

/-- The floor `⌊2√p⌋` in `Nat.ramifiedWeightFactor` is the integer square root of `4 p`. -/
theorem ramifiedWeightFactor_eq (p : ℕ) :
    ramifiedWeightFactor p = 1 - (Nat.sqrt (4 * p) : ℝ) / (p + 1) := by
  have h : 2 * √(p : ℝ) = √((4 * p : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [ramifiedWeightFactor_def, h, Real.nat_floor_real_sqrt_eq_nat_sqrt]

/-- Evaluation of the factor at a concrete `p`: if `s * s ≤ 4 p < (s + 1) * (s + 1)`, so that
`s = ⌊2√p⌋`, then the factor is `1 - s / (p + 1)`. -/
theorem ramifiedWeightFactor_eq_of_mul_self_le_of_lt {p s : ℕ} (h₁ : s * s ≤ 4 * p)
    (h₂ : 4 * p < (s + 1) * (s + 1)) : ramifiedWeightFactor p = 1 - (s : ℝ) / (p + 1) := by
  rw [ramifiedWeightFactor_eq, ← Nat.eq_sqrt.mpr ⟨h₁, h₂⟩]

/-- The factor is at most `1`, as `⌊2√p⌋ ≥ 0`. -/
theorem ramifiedWeightFactor_le_one (p : ℕ) : ramifiedWeightFactor p ≤ 1 := by
  rw [ramifiedWeightFactor_def]
  have : 0 ≤ (⌊2 * √(p : ℝ)⌋₊ : ℝ) / (p + 1) := by positivity
  linarith

/-- The factor is `< 1` at every positive `p`, since then `⌊2√p⌋ ≥ 2`. At `p = 0` it is `1`. -/
theorem ramifiedWeightFactor_lt_one {p : ℕ} (hp : p ≠ 0) : ramifiedWeightFactor p < 1 := by
  rw [ramifiedWeightFactor_eq]
  have : (0 : ℝ) < (Nat.sqrt (4 * p) : ℝ) / (p + 1) := by positivity
  linarith

/-- **The factor at a prime is at least `1/4`**, with equality at `p = 3`. The hypothesis cannot be
weakened to `2 ≤ p`: at `p = 4` the factor is `1 - 4/5 = 1/5`. -/
theorem one_div_four_le_ramifiedWeightFactor {p : ℕ} (hp : p.Prime) :
    1 / 4 ≤ ramifiedWeightFactor p := by
  rw [ramifiedWeightFactor_eq]
  set s := Nat.sqrt (4 * p)
  have hss : s * s ≤ 4 * p := Nat.sqrt_le (4 * p)
  -- `4 s ≤ 3 (p + 1)`: otherwise `9 (p + 1) ^ 2 < 16 s ^ 2 ≤ 64 p`, so `p ≤ 4`.
  have key : 4 * s ≤ 3 * (p + 1) := by
    by_contra! h
    have hp4 : p ≤ 4 := by nlinarith [Nat.mul_self_lt_mul_self h]
    have := hp.two_le
    interval_cases p
    · have : 3 ≤ s := by omega
      nlinarith
    · have : 4 ≤ s := by omega
      nlinarith
    · exact absurd hp (by decide)
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  have : (4 * s : ℝ) ≤ 3 * (p + 1) := by exact_mod_cast key
  linarith

/-- The factor is positive for every `p ≠ 1`, since `⌊2√p⌋ ≤ 2√p < p + 1` there. At `p = 1` it is
`1 - 2/2 = 0`. -/
theorem ramifiedWeightFactor_pos {p : ℕ} (hp : p ≠ 1) : 0 < ramifiedWeightFactor p := by
  rw [ramifiedWeightFactor_eq, sub_pos, div_lt_one (by positivity)]
  have hss : Nat.sqrt (4 * p) * Nat.sqrt (4 * p) ≤ 4 * p := Nat.sqrt_le (4 * p)
  -- `s < p + 1`: otherwise `(p + 1) ^ 2 ≤ s ^ 2 ≤ 4 p`, so `(p - 1) ^ 2 ≤ 0`.
  have key : Nat.sqrt (4 * p) < p + 1 := by
    by_contra! h
    have h2 := Nat.mul_self_le_mul_self h
    have : p ≤ 1 := by nlinarith
    have : p ≠ 0 := by rintro rfl; simp at h
    omega
  exact_mod_cast key

/-- From `p = 11` on the factor is at least `1/2`. At `p = 10` it is `1 - 6/11 < 1/2`. -/
theorem one_div_two_le_ramifiedWeightFactor {p : ℕ} (hp : 11 ≤ p) :
    1 / 2 ≤ ramifiedWeightFactor p := by
  rw [ramifiedWeightFactor_eq]
  set s := Nat.sqrt (4 * p)
  have hss : s * s ≤ 4 * p := Nat.sqrt_le (4 * p)
  -- `2 s ≤ p + 1`: otherwise `(p + 1) ^ 2 < 4 s ^ 2 ≤ 16 p`, so `p ≤ 13`.
  have key : 2 * s ≤ p + 1 := by
    by_contra! h
    have hp13 : p ≤ 13 := by nlinarith [Nat.mul_self_lt_mul_self h]
    interval_cases p <;> (have : 7 ≤ s := by omega) <;> nlinarith
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  have : (2 * s : ℝ) ≤ p + 1 := by exact_mod_cast key
  linarith

/-- **Oesterlé's ramified-prime weight** `θ(d)`: the product of `Nat.ramifiedWeightFactor p` over
the distinct primes `p` dividing `d` other than the largest one. It is `1` when `d` has at most one
prime factor (in particular for `d = 0, 1`), and depends only on the set of prime factors of `d`.
The removed prime is `d.primeFactors.sup id`, the largest prime factor, or `0` if there is none. -/
noncomputable def ramifiedWeight (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.erase (d.primeFactors.sup id), ramifiedWeightFactor p

theorem ramifiedWeight_def (d : ℕ) :
    ramifiedWeight d =
      ∏ p ∈ d.primeFactors.erase (d.primeFactors.sup id), ramifiedWeightFactor p :=
  (rfl)

/-- `θ(d)` depends only on the set of distinct prime factors of `d`, not on multiplicities. -/
theorem ramifiedWeight_eq_of_primeFactors_eq {d e : ℕ} (h : d.primeFactors = e.primeFactors) :
    ramifiedWeight d = ramifiedWeight e := by
  rw [ramifiedWeight_def, ramifiedWeight_def, h]

/-- Every factor of the product defining `θ(d)` is at a prime, hence positive. -/
private theorem ramifiedWeightFactor_pos_of_mem {d p : ℕ}
    (hp : p ∈ d.primeFactors.erase (d.primeFactors.sup id)) : 0 < ramifiedWeightFactor p :=
  ramifiedWeightFactor_pos (prime_of_mem_primeFactors (mem_of_mem_erase hp)).one_lt.ne'

/-- `θ(d) > 0`: every factor at a prime is positive. -/
theorem ramifiedWeight_pos (d : ℕ) : 0 < ramifiedWeight d := by
  rw [ramifiedWeight_def]
  exact prod_pos fun _ hp ↦ ramifiedWeightFactor_pos_of_mem hp

/-- `θ(d) ≤ 1`: every factor at a prime lies in `(0, 1]`. -/
theorem ramifiedWeight_le_one (d : ℕ) : ramifiedWeight d ≤ 1 := by
  rw [ramifiedWeight_def]
  exact prod_le_one₀ (fun _ hp ↦ (ramifiedWeightFactor_pos_of_mem hp).le)
    fun p _ ↦ ramifiedWeightFactor_le_one p

/-- If `d` has at least two prime factors, then `θ(d) < 1`: the product is over a nonempty set of
primes, and every factor at a prime lies in `(0, 1)`. -/
theorem ramifiedWeight_lt_one {d : ℕ} (h : 1 < d.primeFactors.card) : ramifiedWeight d < 1 := by
  have hne : (d.primeFactors.erase (d.primeFactors.sup id)).Nonempty := Finset.card_pos.mp <| by
    have := card_sub_one_le_card_erase (s := d.primeFactors) (a := d.primeFactors.sup id)
    omega
  rw [ramifiedWeight_def]
  calc _ < ∏ _p ∈ d.primeFactors.erase (d.primeFactors.sup id), (1 : ℝ) :=
        prod_lt_prod_of_nonempty₀ (fun _ hp ↦ ramifiedWeightFactor_pos_of_mem hp)
          (fun _ hp ↦ ramifiedWeightFactor_lt_one (pos_of_mem_primeFactors
            (mem_of_mem_erase hp)).ne') hne
    _ = 1 := prod_const_one

/-- **`θ(d) = 1` exactly when `d` has at most one prime factor.** -/
theorem ramifiedWeight_eq_one_iff {d : ℕ} : ramifiedWeight d = 1 ↔ d.primeFactors.card ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hcard
    exact (ramifiedWeight_lt_one hcard).ne h
  · obtain ⟨q, hq⟩ := card_le_one_iff_subset_singleton.mp h
    rcases subset_singleton_iff.mp hq with h0 | h1
    · simp [ramifiedWeight_def, h0]
    · simp [ramifiedWeight_def, h1]

@[simp] theorem ramifiedWeight_zero : ramifiedWeight 0 = 1 :=
  ramifiedWeight_eq_one_iff.mpr (by simp)

@[simp] theorem ramifiedWeight_one : ramifiedWeight 1 = 1 :=
  ramifiedWeight_eq_one_iff.mpr (by simp)

/-- `θ(p ^ k) = 1` for a prime `p`: a prime power has at most one prime factor. -/
@[simp] theorem ramifiedWeight_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ramifiedWeight (p ^ k) = 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact ramifiedWeight_eq_one_iff.mpr (by simp [primeFactors_prime_pow hk hp])

@[simp] theorem ramifiedWeight_prime {p : ℕ} (hp : p.Prime) : ramifiedWeight p = 1 := by
  simpa using ramifiedWeight_prime_pow hp 1

end Nat

open NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K]

/-- **The weight is trivial for odd class number.** If `K` has degree two over `ℚ`, negative
discriminant and odd class number, then `θ(|disc K|) = 1`: by genus theory only one prime divides
`disc K` (`card_primeFactors_discr_eq_one_of_odd_classNumber`). -/
theorem ramifiedWeight_natAbs_discr_eq_one_of_odd_classNumber (hK : Module.finrank ℚ K = 2)
    (hD : discr K < 0) (hh : Odd (classNumber K)) : (discr K).natAbs.ramifiedWeight = 1 :=
  Nat.ramifiedWeight_eq_one_iff.mpr
    (card_primeFactors_discr_eq_one_of_odd_classNumber hK hD hh).le

end TauCeti.Multiquadratic

/-! ### Values

The factors at `2, 3, 5, 7` are `1/3, 1/4, 1/3, 3/8`, and the largest prime factor, not the
smallest, is removed: `θ(15) = 1/4`, `θ(20) = 1/3`, `θ(84) = 1/12`.
-/

example : Nat.ramifiedWeightFactor 2 = 1 / 3 := by
  rw [Nat.ramifiedWeightFactor_eq_of_mul_self_le_of_lt (s := 2) (by norm_num) (by norm_num)]
  norm_num

example : Nat.ramifiedWeightFactor 3 = 1 / 4 := by
  rw [Nat.ramifiedWeightFactor_eq_of_mul_self_le_of_lt (s := 3) (by norm_num) (by norm_num)]
  norm_num

example : Nat.ramifiedWeightFactor 5 = 1 / 3 := by
  rw [Nat.ramifiedWeightFactor_eq_of_mul_self_le_of_lt (s := 4) (by norm_num) (by norm_num)]
  norm_num

example : Nat.ramifiedWeightFactor 7 = 3 / 8 := by
  rw [Nat.ramifiedWeightFactor_eq_of_mul_self_le_of_lt (s := 5) (by norm_num) (by norm_num)]
  norm_num

example : Nat.ramifiedWeight 15 = 1 / 4 := by
  have h : (Nat.primeFactors 15).erase ((Nat.primeFactors 15).sup id) = {3} := by
    rw [← Nat.toFinset_factors]
    simp only [Nat.primeFactorsList_ofNat]
    decide
  rw [Nat.ramifiedWeight_def, h, Finset.prod_singleton,
    Nat.ramifiedWeightFactor_eq_of_mul_self_le_of_lt (s := 3) (by norm_num) (by norm_num)]
  norm_num

example : Nat.ramifiedWeight 20 = 1 / 3 := by
  have h : (Nat.primeFactors 20).erase ((Nat.primeFactors 20).sup id) = {2} := by
    rw [← Nat.toFinset_factors]
    simp only [Nat.primeFactorsList_ofNat]
    decide
  rw [Nat.ramifiedWeight_def, h, Finset.prod_singleton,
    Nat.ramifiedWeightFactor_eq_of_mul_self_le_of_lt (s := 2) (by norm_num) (by norm_num)]
  norm_num

example : Nat.ramifiedWeight 84 = 1 / 12 := by
  have h : (Nat.primeFactors 84).erase ((Nat.primeFactors 84).sup id) = {2, 3} := by
    rw [← Nat.toFinset_factors]
    simp only [Nat.primeFactorsList_ofNat]
    decide
  rw [Nat.ramifiedWeight_def, h, Finset.prod_pair (by norm_num),
    Nat.ramifiedWeightFactor_eq_of_mul_self_le_of_lt (p := 2) (s := 2) (by norm_num) (by norm_num),
    Nat.ramifiedWeightFactor_eq_of_mul_self_le_of_lt (p := 3) (s := 3) (by norm_num) (by norm_num)]
  norm_num
