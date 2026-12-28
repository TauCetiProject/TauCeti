/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp

/-!
# Ramanujan sums

For `q : ℕ` and `n : ℤ`, the Ramanujan sum is the sum of `e(bn/q) = exp(2πibn/q)` over the
residues `0 ≤ b < q` coprime to `q`:
`c_q(n) = ∑_{0 ≤ b < q, gcd(b, q) = 1} e(bn/q)`.

It is the value at `n` of the sum of the primitive `q`-th roots of unity, and the arithmetic
factor of the major-arc contribution in the circle method: the singular series of the
three-primes problem is `∑_q μ(q) c_q(N) / φ(q)³`.

## Main results

* `TauCeti.sum_divisors_ramanujanSum`: grouping `0 ≤ b < q` by `gcd(b, q)`,
  `∑_{d ∣ q} c_d(n) = q · 1_{q ∣ n}`.
* `TauCeti.ramanujanSum_eq_sum_divisors`: Möbius inversion of the previous identity,
  `c_q(n) = ∑_{d ∣ q, d ∣ n} d μ(q/d)`; in particular `c_q(n)` is an integer
  (`TauCeti.ramanujanSum_eq_intCast_sum_divisors`), so its imaginary part vanishes
  (`TauCeti.ramanujanSum_im`).
* `TauCeti.ramanujanSum_congr`: `c_q(n)` depends only on `n` modulo `q`
  (`TauCeti.ramanujanSum_emod`, `TauCeti.ramanujanSum_add_natCast_mul`).
* `TauCeti.ramanujanSum_mul`: `c_q(n)` is multiplicative in `q`.
* `TauCeti.ramanujanSum_eq_sum_isUnit`: for `q ≠ 0`, the same sum over the units of `ZMod q`, with
  the additive character `ZMod.toCircle`.
* `TauCeti.ramanujanSum_eq_sum_Icc`: the same sum over the numerators `1 ≤ a ≤ q` coprime to `q`,
  which index the major arcs of denominator `q`.
* `TauCeti.ramanujanSum_zero_right`, `TauCeti.ramanujanSum_of_gcd_eq_one`: `c_q(0) = φ(q)`, and
  `c_q(n) = μ(q)` when `gcd(n, q) = 1`.
* `TauCeti.ramanujanSum_of_squarefree`, `TauCeti.norm_ramanujanSum_of_squarefree`: for squarefree
  `q` and `d = gcd(n, q)`, the sum is `μ(q/d) φ(d)` and its absolute value is `φ(d)`.
* `TauCeti.ramanujanSum_prime_pow_succ`, `TauCeti.ramanujanSum_prime`,
  `TauCeti.ramanujanSum_prime_pow_eq_zero`: the values at prime powers; `c_p(n)` is `p - 1` or
  `-1` according as `p ∣ n`, and `c_{p^k}(n) = 0` for `k ≥ 2` and `p ∤ n`.
* `TauCeti.norm_ramanujanSum_le`, `TauCeti.norm_ramanujanSum_le_totient`: `|c_q(n)| ≤ gcd(n, q)`
  and `|c_q(n)| ≤ φ(q)`.

The sum is over `Finset.range q`, so `c_0(n) = 0`. Both norm bounds include this case.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 26.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, §16.6.
-/

public section

noncomputable section

open Complex Finset
open scoped Real ArithmeticFunction.Moebius

namespace TauCeti

/-! ### Ramanujan sums -/

/-- The Ramanujan sum `c_q(n) = ∑_{0 ≤ b < q, gcd(b, q) = 1} e(bn/q)`, where
`e(α) = exp(2πiα)`. It vanishes for `q = 0`. -/
def ramanujanSum (q : ℕ) (n : ℤ) : ℂ :=
  ∑ b ∈ range q with q.Coprime b, Complex.exp (2 * π * I * ((b * n / q : ℝ) : ℂ))

/-- Unfolding `ramanujanSum`. -/
theorem ramanujanSum_def (q : ℕ) (n : ℤ) :
    ramanujanSum q n =
      ∑ b ∈ range q with q.Coprime b, Complex.exp (2 * π * I * ((b * n / q : ℝ) : ℂ)) :=
  (rfl)

/-- `c_0(n) = 0`: the range `0 ≤ b < 0` is empty. -/
@[simp]
theorem ramanujanSum_zero_left (n : ℤ) : ramanujanSum 0 n = 0 := by
  simp [ramanujanSum_def]

/-- `c_q(0) = φ(q)`. -/
@[simp]
theorem ramanujanSum_zero_right (q : ℕ) : ramanujanSum q 0 = q.totient := by
  simp [ramanujanSum_def, Nat.totient]

/-- For `q ≠ 0`, the Ramanujan sum is the sum over the units `b` of `ZMod q` of the standard
additive character `ZMod.toCircle` at `nb`: `c_q(n) = ∑_{b ∈ (ℤ/qℤ)ˣ} e(nb/q)`. -/
theorem ramanujanSum_eq_sum_isUnit (q : ℕ) [NeZero q] (n : ℤ) :
    ramanujanSum q n = ∑ b : ZMod q with IsUnit b, (ZMod.toCircle ((n : ZMod q) * b) : ℂ) := by
  rw [ramanujanSum_def, sum_filter, sum_filter, ← ZMod.sum_val_eq_sum_range fun b ↦
    if q.Coprime b then Complex.exp (2 * π * I * ((b * n / q : ℝ) : ℂ)) else 0]
  refine sum_congr rfl fun b _ ↦ if_congr ?_ ?_ rfl
  · rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  · conv_rhs => rw [← ZMod.natCast_zmod_val b, ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.toCircle_intCast]
    push_cast
    ring_nf

/-- The Ramanujan sum over the residues `1 ≤ a ≤ q` coprime to `q`:
`c_q(n) = ∑_{1 ≤ a ≤ q, gcd(a, q) = 1} e(an/q)`. -/
theorem ramanujanSum_eq_sum_Icc (q : ℕ) (n : ℤ) :
    ramanujanSum q n = ∑ a ∈ Icc (1 : ℤ) q with Int.gcd a q = 1, expTwoPiI (a * n / q) := by
  -- Shifting `0 ≤ b < q` to `1 ≤ b ≤ q` trades the term at `0` for the equal term at `q`.
  let f : ℕ → ℂ := fun b ↦ if q.Coprime b then expTwoPiI (b * n / q) else 0
  have hf : f q = f 0 := by
    rcases eq_or_ne q 0 with rfl | hq
    · rfl
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    simp [f, mul_div_cancel_left₀ _ hq']
  have hshift : ∑ b ∈ range q, f b = ∑ b ∈ Icc 1 q, f b := by
    rw [sum_Icc_one_eq_sum_range]
    refine add_right_cancel (b := f q) ?_
    rw [← sum_range_succ, sum_range_succ', hf]
  rw [ramanujanSum_def, sum_filter]
  simp_rw [← expTwoPiI_def]
  rw [hshift, sum_filter]
  refine sum_nbij' (fun b ↦ (b : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Icc]
    omega
  · simp only [mem_Icc]
    omega
  · simp
  · simp only [mem_Icc]
    omega
  · intro b _
    simp only [f, Int.gcd_natCast_natCast, Nat.coprime_comm (m := q), Nat.coprime_iff_gcd_eq_one,
      Int.cast_natCast]

/-- The terms `0 ≤ b < q` with `gcd(q, b) = d` contribute the Ramanujan sum `c_{q/d}(n)`. -/
private theorem ramanujanSum_div_eq_sum_filter_gcd {q d : ℕ} (hd : d ∣ q) (hq : q ≠ 0) (n : ℤ) :
    ramanujanSum (q / d) n =
      ∑ b ∈ range q with q.gcd b = d, Complex.exp (2 * π * I * ((b * n / q : ℝ) : ℂ)) := by
  obtain ⟨m, rfl⟩ := hd
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hq
  rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd0), ramanujanSum_def]
  refine Finset.sum_nbij' (d * ·) (· / d) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_range] at hb ⊢
    refine ⟨(Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hd0)).2 hb.1, ?_⟩
    rw [Nat.gcd_mul_left, hb.2, mul_one]
  · intro b hb
    simp only [mem_filter, mem_range] at hb ⊢
    obtain ⟨c, rfl⟩ : d ∣ b := hb.2 ▸ Nat.gcd_dvd_right _ _
    rw [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hd0)]
    refine ⟨(Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hd0)).1 hb.1, ?_⟩
    rw [Nat.gcd_mul_left] at hb
    exact (mul_eq_left₀ hd0).1 hb.2
  · intro b _
    simp [hd0]
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    exact Nat.mul_div_cancel' (hb.2 ▸ Nat.gcd_dvd_right _ _)
  · intro b _
    congr 2
    push_cast
    field_simp

/-- Grouping `0 ≤ b < q` according to `gcd(b, q)`: `∑_{d ∣ q} c_d(n) = q · 1_{q ∣ n}`. -/
theorem sum_divisors_ramanujanSum (q : ℕ) (n : ℤ) :
    ∑ d ∈ q.divisors, ramanujanSum d n = if (q : ℤ) ∣ n then (q : ℂ) else 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [← sum_range_exp_two_pi_I_mul_div, ← Nat.sum_div_divisors,
    ← Finset.sum_fiberwise_of_maps_to (s := range q) (t := q.divisors) (g := q.gcd)
      fun b _ => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left _ _, hq⟩]
  exact Finset.sum_congr rfl fun d hd =>
    ramanujanSum_div_eq_sum_filter_gcd (Nat.dvd_of_mem_divisors hd) hq n

/-- The arithmetic function `d ↦ d · 1_{d ∣ n}`, whose Dirichlet convolution with `μ` is
`q ↦ c_q(n)`. -/
private def dvdWeight (n : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun d => if (d : ℤ) ∣ n then (d : ℂ) else 0, by simp⟩

private theorem dvdWeight_apply (n : ℤ) (d : ℕ) :
    dvdWeight n d = if (d : ℤ) ∣ n then (d : ℂ) else 0 :=
  (rfl)

private theorem isMultiplicative_dvdWeight (n : ℤ) : (dvdWeight n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [dvdWeight_apply], fun {a b} _ _ hab => ?_⟩
  have key : ((a * b : ℕ) : ℤ) ∣ n ↔ (a : ℤ) ∣ n ∧ (b : ℤ) ∣ n := by
    simp only [Int.natCast_dvd]
    exact ⟨fun h => ⟨(Dvd.intro _ rfl).trans h, (Dvd.intro_left _ rfl).trans h⟩,
      fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [dvdWeight_apply, key]
  by_cases ha : (a : ℤ) ∣ n <;> by_cases hb : (b : ℤ) ∣ n <;> simp [ha, hb]

/-- `q ↦ c_q(n)` is the Dirichlet convolution of `μ` with `d ↦ d · 1_{d ∣ n}`. -/
private theorem ramanujanSum_eq_moebius_mul (q : ℕ) (n : ℤ) :
    ramanujanSum q n = ((μ : ArithmeticFunction ℂ) * dvdWeight n) q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [ArithmeticFunction.mul_apply]
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.1
    (fun q _ => sum_divisors_ramanujanSum q n) q hq).symm.trans ?_
  simp [dvdWeight_apply]

/-- The convolution `μ * dvdWeight n` at `q`, written as a sum over the divisors of `q`. -/
private theorem ramanujanSum_eq_sum_divisors_dvdWeight (q : ℕ) (n : ℤ) :
    ramanujanSum q n = ∑ d ∈ q.divisors, (μ (q / d) : ℂ) * dvdWeight n d := by
  rw [ramanujanSum_eq_moebius_mul, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ : ArithmeticFunction ℂ) a * dvdWeight n b)]
  simp only [ArithmeticFunction.intCoe_apply]

/-- The divisor formula `c_q(n) = ∑_{d ∣ q, d ∣ n} d μ(q/d)`. -/
theorem ramanujanSum_eq_sum_divisors (q : ℕ) (n : ℤ) :
    ramanujanSum q n = ∑ d ∈ q.divisors with ((d : ℕ) : ℤ) ∣ n, (d : ℂ) * μ (q / d) := by
  rw [ramanujanSum_eq_sum_divisors_dvdWeight, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [dvdWeight_apply]
  split_ifs <;> ring

/-- `c_q(n)` is an integer. -/
theorem ramanujanSum_eq_intCast_sum_divisors (q : ℕ) (n : ℤ) :
    ramanujanSum q n =
      ((∑ d ∈ q.divisors with ((d : ℕ) : ℤ) ∣ n, (d : ℤ) * μ (q / d) : ℤ) : ℂ) := by
  exact_mod_cast ramanujanSum_eq_sum_divisors q n

/-- `c_q(n)` is real. -/
@[simp]
theorem ramanujanSum_im (q : ℕ) (n : ℤ) : (ramanujanSum q n).im = 0 := by
  rw [ramanujanSum_eq_intCast_sum_divisors, Complex.intCast_im]

/-- `c_q(-n) = c_q(n)`. -/
@[simp]
theorem ramanujanSum_neg (q : ℕ) (n : ℤ) : ramanujanSum q (-n) = ramanujanSum q n := by
  simp only [ramanujanSum_eq_sum_divisors, Int.dvd_neg]

/-- The Ramanujan sum depends only on the integer argument modulo `q`
(Davenport, Chapter 26). -/
theorem ramanujanSum_congr {q : ℕ} {n m : ℤ} (h : n ≡ m [ZMOD q]) :
    ramanujanSum q n = ramanujanSum q m := by
  have hfilter : (q.divisors.filter fun d : ℕ ↦ (d : ℤ) ∣ n) =
      (q.divisors.filter fun d : ℕ ↦ (d : ℤ) ∣ m) := by
    refine Finset.filter_congr fun d hd ↦ ?_
    have hdq : (d : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_divisors hd)
    exact (h.of_dvd hdq).dvd_iff
  rw [ramanujanSum_eq_sum_divisors, ramanujanSum_eq_sum_divisors, hfilter]

/-- `c_q(n)` is unchanged when its integer argument is shifted by a multiple of `q`. -/
@[simp]
theorem ramanujanSum_add_natCast_mul (q : ℕ) (n k : ℤ) :
    ramanujanSum q (n + (q : ℤ) * k) = ramanujanSum q n := by
  exact ramanujanSum_congr (Int.add_modulus_mul_modEq_iff.mpr (Int.ModEq.refl n))

/-- The Ramanujan sum is unchanged when its argument is reduced modulo `q`. -/
@[simp]
theorem ramanujanSum_emod (q : ℕ) (n : ℤ) : ramanujanSum q (n % (q : ℤ)) = ramanujanSum q n :=
  ramanujanSum_congr (Int.mod_modEq n (q : ℤ))

/-- The Ramanujan sum is multiplicative in the modulus. -/
theorem ramanujanSum_mul {q r : ℕ} (h : q.Coprime r) (n : ℤ) :
    ramanujanSum (q * r) n = ramanujanSum q n * ramanujanSum r n := by
  simp only [ramanujanSum_eq_moebius_mul]
  exact (ArithmeticFunction.isMultiplicative_moebius.intCast.mul
    (isMultiplicative_dvdWeight n)).map_mul_of_coprime h

/-- `c_q(n) = μ(q)` when `gcd(n, q) = 1`. -/
theorem ramanujanSum_of_gcd_eq_one {q : ℕ} {n : ℤ} (h : Int.gcd n q = 1) :
    ramanujanSum q n = μ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [ramanujanSum_eq_sum_divisors, Finset.sum_eq_single 1]
  · simp
  · intro d hd hd1
    simp only [mem_filter, Nat.mem_divisors] at hd
    refine absurd ?_ hd1
    have : (d : ℤ) ∣ Int.gcd n q := Int.dvd_coe_gcd hd.2 (Int.natCast_dvd_natCast.2 hd.1.1)
    rw [h] at this
    exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg d) this
  · intro h1
    simp [hq] at h1

/-- `c_q(1) = μ(q)`. -/
@[simp]
theorem ramanujanSum_one_right (q : ℕ) : ramanujanSum q 1 = μ q :=
  ramanujanSum_of_gcd_eq_one (by simp)

/-- `c_1(n) = 1`. -/
@[simp]
theorem ramanujanSum_one_left (n : ℤ) : ramanujanSum 1 n = 1 := by
  simp [ramanujanSum_of_gcd_eq_one (Int.gcd_one_right n)]

/-! ### Squarefree moduli

For squarefree `q`, the two factors `gcd(n, q)` and `q / gcd(n, q)` separate the primes
dividing `n` from those coprime to it. This is the case relevant to a series weighted
by `μ(q)`, since every other modulus has zero weight. The formula includes `q = 1`
and allows negative arguments and zero.
-/

/-- For a squarefree modulus `q`, the part of `q` dividing `n` contributes its totient and
the coprime part contributes its Möbius value. -/
theorem ramanujanSum_of_squarefree {q : ℕ} (hq : Squarefree q) (n : ℤ) :
    ramanujanSum q n = (μ (q / Int.gcd n q) : ℂ) * (Int.gcd n q).totient := by
  have hd : Int.gcd n q ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n q)
  have hc : (q / Int.gcd n q).Coprime n.natAbs := by
    rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
    exact Nat.coprime_div_gcd_of_squarefree hq
  have hg : Int.gcd n (q / Int.gcd n q : ℕ) = 1 := by
    rw [Int.gcd_def, Int.natAbs_natCast]
    exact hc.symm.gcd_eq_one
  have hcop := hc.of_dvd_right (Int.gcd_dvd_natAbs_left n q)
  calc
    ramanujanSum q n = ramanujanSum ((q / Int.gcd n q) * Int.gcd n q) n :=
      congrArg (ramanujanSum · n) (Nat.div_mul_cancel hd).symm
    _ = _ := by
      rw [ramanujanSum_mul hcop, ramanujanSum_of_gcd_eq_one hg,
        ramanujanSum_congr (Int.modEq_zero_iff_dvd.mpr (Int.gcd_dvd_left n q)),
        ramanujanSum_zero_right]

/-- For squarefree `q`, the absolute value of `c_q(n)` is exactly `φ(gcd(n, q))`. -/
theorem norm_ramanujanSum_of_squarefree {q : ℕ} (hq : Squarefree q) (n : ℤ) :
    ‖ramanujanSum q n‖ = (Int.gcd n q).totient := by
  have hs := hq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n.natAbs q))
  rw [ramanujanSum_of_squarefree hq, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
  simp only [Int.gcd_def, Int.natAbs_natCast, ← Int.cast_abs,
    ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs, Int.cast_one, one_mul]

/-! ### Prime powers -/

/-- `c_{p^{k+1}}(n) = p^{k+1} · 1_{p^{k+1} ∣ n} - p^k · 1_{p^k ∣ n}`. -/
theorem ramanujanSum_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) (n : ℤ) :
    ramanujanSum (p ^ (k + 1)) n =
      (if (p : ℤ) ^ (k + 1) ∣ n then (p : ℂ) ^ (k + 1) else 0) -
        if (p : ℤ) ^ k ∣ n then (p : ℂ) ^ k else 0 := by
  -- Only the divisors `p ^ (k + 1)` and `p ^ k` contribute: `μ (p ^ j) = 0` for `j ≥ 2`.
  have hvanish : ∀ i < k, μ (p ^ (k + 1) / p ^ i) = 0 := fun i hi => by
    rw [Nat.pow_div (by omega) hp.pos, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [show k + 1 - i ≠ 1 by omega]
  have htop : μ (p ^ (k + 1) / p ^ (k + 1)) = 1 := by
    rw [Nat.div_self (pow_pos hp.pos _), ArithmeticFunction.moebius_apply_one]
  have hnext : μ (p ^ (k + 1) / p ^ k) = -1 := by
    rw [Nat.pow_div k.le_succ hp.pos, show k + 1 - k = 1 by omega, pow_one,
      ArithmeticFunction.moebius_apply_prime hp]
  rw [ramanujanSum_eq_sum_divisors_dvdWeight, Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero fun i hi => by rw [hvanish i (mem_range.1 hi), Int.cast_zero, zero_mul],
    htop, hnext, dvdWeight_apply, dvdWeight_apply]
  push_cast
  ring

/-- `c_p(n)` is `p - 1` if `p ∣ n` and `-1` otherwise. -/
theorem ramanujanSum_prime {p : ℕ} (hp : p.Prime) (n : ℤ) :
    ramanujanSum p n = if (p : ℤ) ∣ n then (p : ℂ) - 1 else -1 := by
  simpa [apply_ite (· - (1 : ℂ))] using ramanujanSum_prime_pow_succ hp 0 n

/-- `c_{p^k}(n) = 0` for `k ≥ 2` and `p ∤ n`. -/
theorem ramanujanSum_prime_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) {n : ℤ}
    (hn : ¬(p : ℤ) ∣ n) : ramanujanSum (p ^ k) n = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : ¬(p : ℤ) ^ j ∣ n := fun h => hn ((dvd_pow_self _ (by omega)).trans h)
  have hj1 : ¬(p : ℤ) ^ (j + 1) ∣ n := fun h => hj ((pow_dvd_pow _ j.le_succ).trans h)
  simp [ramanujanSum_prime_pow_succ hp, hj, hj1]

/-! ### The bound `|c_q(n)| ≤ gcd(n, q)` -/

private theorem norm_ramanujanSum_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) (n : ℤ) :
    ‖ramanujanSum (p ^ k) n‖ ≤ Int.gcd n (p ^ k : ℕ) := by
  rcases k with _ | k
  · simp
  have hgcd_pos : 0 < Int.gcd n (p ^ (k + 1) : ℕ) :=
    Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (pow_pos hp.pos _).ne')
  have hle {m : ℕ} (hm : (m : ℤ) ∣ n) (hmq : m ∣ p ^ (k + 1)) :
      (m : ℝ) ≤ Int.gcd n (p ^ (k + 1) : ℕ) := by
    exact_mod_cast Nat.le_of_dvd hgcd_pos
      (Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd hm (Int.natCast_dvd_natCast.2 hmq)))
  rw [ramanujanSum_prime_pow_succ hp]
  split_ifs with h1 h2 h2
  · have hpow : (p : ℝ) ^ k ≤ (p : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) k.le_succ
    have hreal :
        (p : ℂ) ^ (k + 1) - (p : ℂ) ^ k = (((p : ℝ) ^ (k + 1) - (p : ℝ) ^ k : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hpow)]
    exact (sub_le_self _ (by positivity)).trans (by simpa using hle (by exact_mod_cast h1) dvd_rfl)
  · simpa using hle (by exact_mod_cast h1) dvd_rfl
  · simpa using hle (by exact_mod_cast h2) (pow_dvd_pow _ k.le_succ)
  · simp

/-- `|c_q(n)| ≤ gcd(n, q)`. -/
theorem norm_ramanujanSum_le (q : ℕ) (n : ℤ) : ‖ramanujanSum q n‖ ≤ Int.gcd n q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp => exact norm_ramanujanSum_prime_pow_le hp k n
  | coprime a b _ _ hab ha hb =>
    have hgcd : Int.gcd n (a * b : ℕ) = Int.gcd n a * Int.gcd n b := by
      simpa only [Int.gcd_def, Int.natAbs_natCast] using Nat.Coprime.gcd_mul _ hab
    rw [ramanujanSum_mul hab, norm_mul, hgcd, Nat.cast_mul]
    exact mul_le_mul ha hb (norm_nonneg _) (Nat.cast_nonneg _)

/-- `|c_q(n)| ≤ φ(q)`: `c_q(n)` is a sum of `φ(q)` complex numbers of absolute value `1`. -/
theorem norm_ramanujanSum_le_totient (q : ℕ) (n : ℤ) : ‖ramanujanSum q n‖ ≤ q.totient := by
  rw [ramanujanSum_def, Nat.totient_eq_card_coprime]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun b _ => ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show 2 * π * I * ((b * n / q : ℝ) : ℂ) = ((2 * π * (b * n / q) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-! ### Examples -/

example : ramanujanSum 2 1 = -1 := by
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two]

example : ramanujanSum 6 0 = 2 := by
  rw [ramanujanSum_zero_right, show Nat.totient 6 = 2 by decide]
  norm_num

-- For squarefree q the exact norm gives the first step in the chain of totient bounds.
example {q : ℕ} (hq : Squarefree q) (n : ℤ) :
    ‖ramanujanSum q n‖ = (Int.gcd n q).totient ∧ (Int.gcd n q).totient ≤ q.totient := by
  have h := norm_ramanujanSum_of_squarefree hq n
  refine ⟨h, ?_⟩
  exact_mod_cast h.ge.trans (norm_ramanujanSum_le_totient q n)

-- At modulus 6 the factor at 2 contributes -1 and the factor at 3 contributes 2.
example : ramanujanSum 6 3 = -2 := by
  have h6 : Squarefree 6 := (Nat.squarefree_mul_iff (m := 2) (n := 3)).mpr
    ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  rw [ramanujanSum_of_squarefree h6]
  norm_num [Int.gcd_def, Nat.totient_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]

example : ramanujanSum 4 2 = -2 := by
  rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num, ramanujanSum_prime_pow_succ Nat.prime_two]
  norm_num

example : ramanujanSum 12 6 = -4 := by
  rw [show (12 : ℕ) = 2 ^ (1 + 1) * 3 by norm_num, ramanujanSum_mul (by decide),
    ramanujanSum_prime_pow_succ Nat.prime_two, ramanujanSum_prime Nat.prime_three]
  norm_num

end TauCeti
