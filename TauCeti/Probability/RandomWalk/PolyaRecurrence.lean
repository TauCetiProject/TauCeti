/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Lattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Probability.RandomWalk.Return
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Probability.Independence.InfinitePi

/-!
# Pólya's recurrence theorem on `ℤ²` and `ℤ`

The simple symmetric random walk on the two-dimensional integer lattice `ℤ²` returns to the origin
almost surely and visits the origin infinitely often almost surely.

From the general closed-path count in `TauCeti.Probability.RandomWalk.Lattice` and Vandermonde's
identity `∑_{k ≤ n} C(n, k)² = C(2n, n)`, the number of closed paths of length `2n` in `ℤ²` is
`C(2n, n)²` (`TauCeti.Probability.card_filter_sum_single_eq_zero_two_mul_two`), so the return
probability at time `2n` is the square of the one-dimensional value:

```text
P(S₂ₙ = 0) = (C(2n, n) / 4ⁿ)².
```

Via the Wallis sine-power integrals `Iₖ = ∫ x in 0..π, sin x ^ k`, which satisfy
`I₂ₙ = π · C(2n, n) / 4ⁿ` and `(k + 1) I_{k+1} Iₖ = 2 π`, monotonicity `I_{k+1} ≤ Iₖ` yields the
exact two-sided bound `2n / (2n + 1) ≤ π n P(S₂ₙ = 0) ≤ 1` for every `n : ℕ`. In particular,
`π n P(S₂ₙ = 0) → 1`
(`TauCeti.Probability.IsLatticeWalk.tendsto_pi_mul_measureReal_partialSum_two_mul_eq_zero_two`),
and comparison with the harmonic series shows that the Green sum `∑ₙ P(Sₙ = 0)` diverges
(`TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_eq_top_two`). The general
random-walk return criterion in `TauCeti.Probability.RandomWalk.Return` then yields almost sure
return (`TauCeti.Probability.IsLatticeWalk.measure_exists_partialSum_eq_zero_eq_one_two`) and
infinitely many visits to the origin almost surely
(`TauCeti.Probability.IsLatticeWalk.ae_infinite_setOf_partialSum_eq_zero_two` and
`TauCeti.Probability.IsLatticeWalk.ae_frequently_partialSum_eq_zero_two`).

Because `IsLatticeWalk 0 P ξ` is vacuous (independence forces `P` to be a probability measure,
whereas `latticeStepLaw 0 = 0`) and in dimension one `P(S₂ₙ = 0) = C(2n, n) / 4ⁿ` dominates
`(C(2n, n) / 4ⁿ)²`, the same recurrence conclusions hold for every lattice walk of dimension
`d ≤ 2`.

## Main results

* `TauCeti.Probability.card_filter_sum_single_eq_zero_two_mul_two`: there are `C(2n, n)²` closed
  paths of length `2n` in `ℤ²`.
* `TauCeti.Probability.IsLatticeWalk.measure_partialSum_two_mul_eq_zero_two`: for `IsLatticeWalk 2`,
  `P(S₂ₙ = 0) = (C(2n, n) / 4ⁿ)²`.
* `TauCeti.Probability.IsLatticeWalk.tendsto_pi_mul_measureReal_partialSum_two_mul_eq_zero_two`:
  `π n P(S₂ₙ = 0) → 1`.
* `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_eq_top_two`:
  `∑ₙ P(Sₙ = 0) = ∞` for `IsLatticeWalk 2`.
* `TauCeti.Probability.IsLatticeWalk.measure_exists_partialSum_eq_zero_eq_one_two`:
  `P(∃ n ≥ 1, Sₙ = 0) = 1` for `IsLatticeWalk 2`.
* `TauCeti.Probability.IsLatticeWalk.ae_infinite_setOf_partialSum_eq_zero_two` and
  `TauCeti.Probability.IsLatticeWalk.ae_frequently_partialSum_eq_zero_two`: Pólya's recurrence
  theorem on `ℤ²`.
* `TauCeti.Probability.IsLatticeWalk.ae_frequently_partialSum_eq_zero_of_le_two`: unified lattice
  recurrence for every `d ≤ 2`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  Section 5.4, Theorem 5.4.4, p. 289.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5, Pólya's Theorem (first part), p. 38.
* G. Pólya, Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im
  Straßennetz, *Mathematische Annalen* 84 (1921), 149–160.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti.Probability

section ReturnProbabilities

/-- In dimension two, the sum of squared multinomial coefficients over `m 0 + m 1 = n` is
`C(2n, n)` by Vandermonde's identity `∑_{k ≤ n} C(n, k)² = C(2n, n)`. -/
private theorem sum_piAntidiag_fin_two_multinomial_sq (n : ℕ) :
    ∑ m ∈ (univ : Finset (Fin 2)).piAntidiag n, Nat.multinomial univ m ^ 2 = n.centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.sum_range_choose_sq]
  refine (Finset.sum_bij (fun k _ (j : Fin 2) ↦ if j = 0 then k else n - k) ?_ ?_ ?_ ?_).symm
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp [mem_piAntidiag, Fin.sum_univ_two, Nat.add_sub_cancel' hkn]
  · intro k₁ _ k₂ _ heq
    simpa using congrFun heq 0
  · intro m hm
    have hsum : m 0 + m 1 = n := by simpa [Fin.sum_univ_two] using (mem_piAntidiag.mp hm).left
    refine ⟨m 0, mem_range.mpr (by omega), funext fun j ↦ ?_⟩
    fin_cases j <;> simp [show n - m 0 = m 1 by omega]
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Nat.binomial_eq_choose (by decide : (0 : Fin 2) ≠ 1)]
    simp [Nat.add_sub_cancel' hkn]

/-- In dimension one, there is a unique count vector `m 0 = n`, with multinomial coefficient `1`. -/
private theorem sum_piAntidiag_fin_one_multinomial_sq (n : ℕ) :
    ∑ m ∈ (univ : Finset (Fin 1)).piAntidiag n, Nat.multinomial univ m ^ 2 = 1 := by
  have hpi : (univ : Finset (Fin 1)).piAntidiag n = {fun _ ↦ n} := by
    ext m
    simp [mem_piAntidiag, funext_iff, Fin.forall_fin_one]
  have huniv : (univ : Finset (Fin 1)) = {0} := by decide
  rw [hpi, sum_singleton, huniv, Nat.multinomial_singleton, one_pow]

/-- **Closed paths in `ℤ²`.** There are `C(2n, n)²` closed paths of length `2n` on the planar
integer lattice `ℤ²`, encoded as sequences of direction–sign pairs. -/
theorem card_filter_sum_single_eq_zero_two_mul_two (n : ℕ) :
    #{w : Fin (2 * n) → Fin 2 × ℤˣ |
      ∑ i, (Pi.single (w i).fst ((w i).snd : ℤ) : Fin 2 → ℤ) = 0} = n.centralBinom ^ 2 := by
  rw [card_filter_sum_single_eq_zero_two_mul_eq_centralBinom_mul_sum,
    sum_piAntidiag_fin_two_multinomial_sq, sq]

namespace IsLatticeWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Even-time return probability on `ℤ²`.** For the simple random walk on `ℤ²`, the return
probability at time `2n` is `(C(2n, n) / 4ⁿ)²`, the square of the one-dimensional value. -/
theorem measure_partialSum_two_mul_eq_zero_two {ξ : ℕ → Ω → Fin 2 → ℤ}
    (h : IsLatticeWalk 2 P ξ) (n : ℕ) :
    P {ω | partialSum ξ (2 * n) ω = 0} = ((n.centralBinom : ℝ≥0∞) / 4 ^ n) ^ 2 := by
  rw [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div,
    sum_piAntidiag_fin_two_multinomial_sq, ← sq, Nat.cast_pow,
    show (2 * (2 : ℕ) : ℝ≥0∞) ^ (2 * n) = ((4 : ℝ≥0∞) ^ n) ^ 2 by
      rw [mul_comm 2 n, pow_mul]; norm_num]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- Real-valued form of `IsLatticeWalk.measure_partialSum_two_mul_eq_zero_two`. -/
theorem measureReal_partialSum_two_mul_eq_zero_two {ξ : ℕ → Ω → Fin 2 → ℤ}
    (h : IsLatticeWalk 2 P ξ) (n : ℕ) :
    P.real {ω | partialSum ξ (2 * n) ω = 0} = ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 := by
  rw [measureReal_def, h.measure_partialSum_two_mul_eq_zero_two, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- **Even-time return probability on `ℤ¹`.** For the simple lattice walk on `Fin 1 → ℤ`, the
return probability at time `2n` is `C(2n, n) / 4ⁿ`. -/
theorem measure_partialSum_two_mul_eq_zero_one {ξ : ℕ → Ω → Fin 1 → ℤ}
    (h : IsLatticeWalk 1 P ξ) (n : ℕ) :
    P {ω | partialSum ξ (2 * n) ω = 0} = (n.centralBinom : ℝ≥0∞) / 4 ^ n := by
  rw [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div,
    sum_piAntidiag_fin_one_multinomial_sq, mul_one]
  congr 1
  rw [pow_mul]
  norm_num

end IsLatticeWalk

end ReturnProbabilities

section WallisAndGreenSum

/-- The Wallis even-power sine integral `∫ x in 0..π, sin x ^ (2 n)` equals
`π · C(2n, n) / 4ⁿ`. -/
private theorem integral_sin_pow_two_mul_eq_pi_mul_centralBinom (n : ℕ) :
    (∫ x in 0..Real.pi, Real.sin x ^ (2 * n)) = Real.pi * ((n.centralBinom : ℝ) / 4 ^ n) := by
  rw [integral_sin_pow_even]
  congr 1
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, pow_succ]
    have hrec : ((k + 1 : ℕ) : ℝ) * (k + 1).centralBinom =
        2 * (2 * k + 1) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    push_cast at hrec ⊢
    field_simp
    linarith [hrec]

/-- Consecutive Wallis sine-power integrals satisfy `(k + 1) I_{k + 1} Iₖ = 2 π` for all `k`. -/
private theorem mul_integral_sin_pow_succ_mul (k : ℕ) :
    ((k : ℝ) + 1) * (∫ x in 0..Real.pi, Real.sin x ^ (k + 1)) *
      (∫ x in 0..Real.pi, Real.sin x ^ k) = 2 * Real.pi := by
  induction k with
  | zero => simp; norm_num
  | succ k ih =>
    have hstep : (∫ x in 0..Real.pi, Real.sin x ^ (k + 2)) =
        ((k : ℝ) + 1) / ((k : ℝ) + 2) * ∫ x in 0..Real.pi, Real.sin x ^ k := by
      simpa [Real.sin_zero, Real.sin_pi] using
        integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) (n := k)
    push_cast
    rw [hstep]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    calc
      ((k : ℝ) + 1 + 1) * (((k : ℝ) + 1) / ((k : ℝ) + 2) * ∫ x in 0..Real.pi, Real.sin x ^ k) *
          ∫ x in 0..Real.pi, Real.sin x ^ (k + 1)
        = ((k : ℝ) + 1) * (∫ x in 0..Real.pi, Real.sin x ^ (k + 1)) *
            (∫ x in 0..Real.pi, Real.sin x ^ k) := by
          field_simp [hk2]
          ring
      _ = 2 * Real.pi := ih

/-- Non-asymptotic Wallis lower bound: `2 / (π (2n + 1)) ≤ (C(2n, n) / 4ⁿ)²` for all `n`. -/
private theorem two_div_pi_mul_le_centralBinom_div_four_pow_sq (n : ℕ) :
    2 / (Real.pi * (2 * (n : ℝ) + 1)) ≤ ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < ∫ x in 0..Real.pi, Real.sin x ^ (2 * n) := integral_sin_pow_pos (2 * n)
  have hle : (∫ x in 0..Real.pi, Real.sin x ^ (2 * n + 1)) ≤
      ∫ x in 0..Real.pi, Real.sin x ^ (2 * n) := integral_sin_pow_succ_le (2 * n)
  have hprod := mul_integral_sin_pow_succ_mul (2 * n)
  push_cast at hprod
  have hmul : (∫ x in 0..Real.pi, Real.sin x ^ (2 * n + 1)) *
      (∫ x in 0..Real.pi, Real.sin x ^ (2 * n)) ≤
      (∫ x in 0..Real.pi, Real.sin x ^ (2 * n)) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle hpos.le
  have hsq : 2 * Real.pi ≤ (2 * (n : ℝ) + 1) * (∫ x in 0..Real.pi, Real.sin x ^ (2 * n)) ^ 2 := by
    rw [← hprod, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  rw [integral_sin_pow_two_mul_eq_pi_mul_centralBinom, mul_pow] at hsq
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Non-asymptotic Wallis upper bound: `π n (C(2n, n) / 4ⁿ)² ≤ 1` for all `n`. -/
private theorem pi_mul_centralBinom_div_four_pow_sq_le_one (n : ℕ) :
    Real.pi * n * ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ 1 := by
  rcases n with _ | m
  · simp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < ∫ x in 0..Real.pi, Real.sin x ^ (2 * (m + 1)) :=
    integral_sin_pow_pos (2 * (m + 1))
  have hle : (∫ x in 0..Real.pi, Real.sin x ^ (2 * (m + 1))) ≤
      ∫ x in 0..Real.pi, Real.sin x ^ (2 * m + 1) := by
    simpa [Nat.mul_succ] using integral_sin_pow_succ_le (n := 2 * m + 1)
  have hprod := mul_integral_sin_pow_succ_mul (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at hprod
  have hsq : (2 * (m : ℝ) + 2) * (∫ x in 0..Real.pi, Real.sin x ^ (2 * (m + 1))) ^ 2 ≤
      2 * Real.pi := by
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    rw [← sq] at hmul
    have h2 : (2 * (m : ℝ) + 2) * (∫ x in 0..Real.pi, Real.sin x ^ (2 * (m + 1))) *
        (∫ x in 0..Real.pi, Real.sin x ^ (2 * m + 1)) = 2 * Real.pi := by
      push_cast at hprod
      linarith
    nlinarith
  rw [integral_sin_pow_two_mul_eq_pi_mul_centralBinom, mul_pow] at hsq
  push_cast
  nlinarith

/-- Exact asymptotic via Wallis's sandwich: `π n (C(2n, n) / 4ⁿ)² → 1`. -/
private theorem tendsto_pi_mul_centralBinom_div_four_pow_sq :
    Tendsto (fun n : ℕ ↦ Real.pi * n * ((n.centralBinom : ℝ) / 4 ^ n) ^ 2) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) / (2 * n + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (2 * (n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    refine hsub.congr fun n ↦ ?_
    have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_)
    pi_mul_centralBinom_div_four_pow_sq_le_one
  have hbd := two_div_pi_mul_le_centralBinom_div_four_pow_sq n
  rw [div_le_iff₀ (by positivity)] at hbd ⊢
  nlinarith [Real.pi_pos]

/-- The squared normalized central-binomial series `∑ₙ (C(2n, n) / 4ⁿ)²` is not summable in `ℝ`,
by comparison with the harmonic series via the Wallis lower bound. -/
private theorem not_summable_centralBinom_div_four_pow_sq :
    ¬ Summable (fun n : ℕ ↦ ((n.centralBinom : ℝ) / 4 ^ n) ^ 2) := by
  intro hs
  have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
    refine (hs.mul_left Real.pi).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hbd := two_div_pi_mul_le_centralBinom_div_four_pow_sq n
    rw [div_le_iff₀ (by positivity)] at hbd
    rw [inv_le_iff_one_le_mul₀' (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    push_cast
    nlinarith [Real.pi_pos]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hshift)

/-- In `ℝ≥0∞`, the squared normalized central-binomial series diverges:
`∑ₙ (C(2n, n) / 4ⁿ)² = ∞`. -/
private theorem tsum_centralBinom_div_four_pow_sq_eq_top :
    (∑' n : ℕ, ((n.centralBinom : ℝ≥0∞) / 4 ^ n) ^ 2) = ∞ := by
  by_contra hne
  have hs := ENNReal.summable_toReal hne
  apply not_summable_centralBinom_div_four_pow_sq
  refine hs.congr fun n ↦ ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]

end WallisAndGreenSum

namespace IsLatticeWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Asymptotic for planar return probabilities.** For the simple random walk on `ℤ²`,
`π n P(S₂ₙ = 0) → 1`. -/
theorem tendsto_pi_mul_measureReal_partialSum_two_mul_eq_zero_two {ξ : ℕ → Ω → Fin 2 → ℤ}
    (h : IsLatticeWalk 2 P ξ) :
    Tendsto (fun n : ℕ ↦ Real.pi * n * P.real {ω | partialSum ξ (2 * n) ω = 0}) atTop (𝓝 1) := by
  simpa only [h.measureReal_partialSum_two_mul_eq_zero_two] using
    tendsto_pi_mul_centralBinom_div_four_pow_sq

/-- **Divergence of the Green sum on `ℤ²`.** For the simple random walk on `ℤ²`, the mean number
of visits to the origin is infinite: `∑ₙ P(Sₙ = 0) = ∞`. -/
theorem tsum_measure_partialSum_eq_zero_eq_top_two {ξ : ℕ → Ω → Fin 2 → ℤ}
    (h : IsLatticeWalk 2 P ξ) :
    ∑' n, P {ω | partialSum ξ n ω = 0} = ∞ := by
  refine top_le_iff.mp ?_
  calc
    ∞ = ∑' n : ℕ, ((n.centralBinom : ℝ≥0∞) / 4 ^ n) ^ 2 :=
      tsum_centralBinom_div_four_pow_sq_eq_top.symm
    _ = ∑' n : ℕ, P {ω | partialSum ξ (2 * n) ω = 0} :=
      tsum_congr fun n ↦ (h.measure_partialSum_two_mul_eq_zero_two n).symm
    _ ≤ ∑' n : ℕ, P {ω | partialSum ξ n ω = 0} :=
      tsum_comp_le_tsum_of_injective (f := fun n ↦ 2 * n)
        (fun _ _ hxy ↦ by dsimp only at hxy; omega)
        (fun n ↦ P {ω | partialSum ξ n ω = 0})

/-- **Almost sure return on `ℤ²`.** The simple random walk on `ℤ²` returns to the origin at some
positive time with probability one. -/
theorem measure_exists_partialSum_eq_zero_eq_one_two {ξ : ℕ → Ω → Fin 2 → ℤ}
    (h : IsLatticeWalk 2 P ξ) :
    P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 1 :=
  (measure_exists_partialSum_eq_zero_eq_one_iff h.indep h.hasLaw).mpr
    h.tsum_measure_partialSum_eq_zero_eq_top_two

/-- **Pólya's recurrence theorem on `ℤ²` (infinite visit set).** Almost surely, the simple random
walk on `ℤ²` is at the origin at infinitely many times. -/
theorem ae_infinite_setOf_partialSum_eq_zero_two {ξ : ℕ → Ω → Fin 2 → ℤ}
    (h : IsLatticeWalk 2 P ξ) :
    ∀ᵐ ω ∂P, {n | partialSum ξ n ω = 0}.Infinite :=
  (ae_infinite_setOf_partialSum_eq_zero_iff h.indep h.hasLaw).mpr
    h.tsum_measure_partialSum_eq_zero_eq_top_two

/-- **Pólya's recurrence theorem on `ℤ²` (frequently at zero).** Almost surely, the simple random
walk on `ℤ²` visits the origin at arbitrarily large times. -/
theorem ae_frequently_partialSum_eq_zero_two {ξ : ℕ → Ω → Fin 2 → ℤ}
    (h : IsLatticeWalk 2 P ξ) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, partialSum ξ n ω = 0 :=
  h.ae_infinite_setOf_partialSum_eq_zero_two.mono fun _ ↦ Nat.frequently_atTop_iff_infinite.mpr

/-- A lattice walk exists only in positive dimension: `latticeStepLaw 0 = 0`, whereas independence
requires `P` to be a probability measure. -/
private theorem ne_zero_of_isLatticeWalk {d : ℕ} {ξ : ℕ → Ω → Fin d → ℤ}
    (h : IsLatticeWalk d P ξ) : d ≠ 0 := by
  rintro rfl
  have hP : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  have h0 := ((h.hasLaw 0).isProbabilityMeasure_iff.mp hP).measure_univ
  simp at h0

/-- **Divergence of the Green sum in dimension `d ≤ 2`.** For every simple lattice walk in
dimension at most two, `∑ₙ P(Sₙ = 0) = ∞`. No lower bound `1 ≤ d` is needed because
`IsLatticeWalk 0 P ξ` is uninhabited. -/
theorem tsum_measure_partialSum_eq_zero_eq_top_of_le_two {d : ℕ} (hd : d ≤ 2)
    {ξ : ℕ → Ω → Fin d → ℤ} (h : IsLatticeWalk d P ξ) :
    ∑' n, P {ω | partialSum ξ n ω = 0} = ∞ := by
  match d, hd, ξ, h with
  | 0, _, _, h => exact (ne_zero_of_isLatticeWalk h rfl).elim
  | 1, _, ξ, h =>
    refine top_le_iff.mp ?_
    have hsq (n : ℕ) : ((n.centralBinom : ℝ≥0∞) / 4 ^ n) ^ 2 ≤
        (n.centralBinom : ℝ≥0∞) / 4 ^ n := by
      have hle : (n.centralBinom : ℝ≥0∞) / 4 ^ n ≤ 1 := by
        refine ENNReal.div_le_of_le_mul ?_
        rw [one_mul]
        exact_mod_cast Nat.centralBinom_le_four_pow n
      rw [sq]
      calc
        ((n.centralBinom : ℝ≥0∞) / 4 ^ n) * ((n.centralBinom : ℝ≥0∞) / 4 ^ n)
          ≤ ((n.centralBinom : ℝ≥0∞) / 4 ^ n) * 1 := by gcongr
        _ = (n.centralBinom : ℝ≥0∞) / 4 ^ n := mul_one _
    calc
      ∞ = ∑' n : ℕ, ((n.centralBinom : ℝ≥0∞) / 4 ^ n) ^ 2 :=
        tsum_centralBinom_div_four_pow_sq_eq_top.symm
      _ ≤ ∑' n : ℕ, (n.centralBinom : ℝ≥0∞) / 4 ^ n := tsum_le_tsum hsq
      _ = ∑' n : ℕ, P {ω | partialSum ξ (2 * n) ω = 0} :=
        tsum_congr fun n ↦ (h.measure_partialSum_two_mul_eq_zero_one n).symm
      _ ≤ ∑' n : ℕ, P {ω | partialSum ξ n ω = 0} :=
        tsum_comp_le_tsum_of_injective (f := fun n ↦ 2 * n)
          (fun _ _ hxy ↦ by dsimp only at hxy; omega)
          (fun n ↦ P {ω | partialSum ξ n ω = 0})
  | 2, _, _, h => exact h.tsum_measure_partialSum_eq_zero_eq_top_two
  | d + 3, hd, _, _ => omega

/-- **Almost sure return in dimension `d ≤ 2`.** Every simple lattice walk on `ℤ^d` with `d ≤ 2`
returns to the origin at some positive time with probability one. -/
theorem measure_exists_partialSum_eq_zero_eq_one_of_le_two {d : ℕ} (hd : d ≤ 2)
    {ξ : ℕ → Ω → Fin d → ℤ} (h : IsLatticeWalk d P ξ) :
    P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 1 :=
  (measure_exists_partialSum_eq_zero_eq_one_iff h.indep h.hasLaw).mpr
    (h.tsum_measure_partialSum_eq_zero_eq_top_of_le_two hd)

/-- **Pólya's recurrence theorem for `d ≤ 2` (infinite visit set).** Almost surely, every simple
lattice walk on `ℤ^d` with `d ≤ 2` is at the origin at infinitely many times. -/
theorem ae_infinite_setOf_partialSum_eq_zero_of_le_two {d : ℕ} (hd : d ≤ 2)
    {ξ : ℕ → Ω → Fin d → ℤ} (h : IsLatticeWalk d P ξ) :
    ∀ᵐ ω ∂P, {n | partialSum ξ n ω = 0}.Infinite :=
  (ae_infinite_setOf_partialSum_eq_zero_iff h.indep h.hasLaw).mpr
    (h.tsum_measure_partialSum_eq_zero_eq_top_of_le_two hd)

/-- **Pólya's recurrence theorem for `d ≤ 2` (frequently at zero).** Almost surely, every simple
lattice walk on `ℤ^d` with `d ≤ 2` visits the origin at arbitrarily large times. -/
theorem ae_frequently_partialSum_eq_zero_of_le_two {d : ℕ} (hd : d ≤ 2)
    {ξ : ℕ → Ω → Fin d → ℤ} (h : IsLatticeWalk d P ξ) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, partialSum ξ n ω = 0 :=
  (h.ae_infinite_setOf_partialSum_eq_zero_of_le_two hd).mono fun _ ↦
    Nat.frequently_atTop_iff_infinite.mpr

end IsLatticeWalk

section Examples

/-! ### Explicit checks and hypothesis sharpness -/

/-- Check: in `ℤ²`, `P(S₂ = 0) = 1 / 4`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → Fin 2 → ℤ}
    (h : IsLatticeWalk 2 P ξ) :
    P {ω | partialSum ξ 2 ω = 0} = 1 / 4 := by
  have h2 := h.measure_partialSum_two_mul_eq_zero_two 1
  rw [show 2 * 1 = 2 by rfl] at h2
  rw [h2, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [Nat.centralBinom, Nat.choose]

/-- Check: in `ℤ²`, `P(S₄ = 0) = 9 / 64`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → Fin 2 → ℤ}
    (h : IsLatticeWalk 2 P ξ) :
    P {ω | partialSum ξ 4 ω = 0} = 9 / 64 := by
  have h4 := h.measure_partialSum_two_mul_eq_zero_two 2
  rw [show 2 * 2 = 4 by rfl] at h4
  rw [h4, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [Nat.centralBinom, Nat.choose]

/-- Sharpness of independence: if every step equals the same `latticeStepLaw 2`-distributed step
`ω`, then every `ξ i` has law `latticeStepLaw 2`, yet the walk never returns to `0` at any positive
time almost surely, and the return probability is `0` rather than `1`. -/
example :
    let P : Measure (Fin 2 → ℤ) := latticeStepLaw 2
    let ξ : ℕ → (Fin 2 → ℤ) → Fin 2 → ℤ := fun _ ω ↦ ω
    (∀ i, HasLaw (ξ i) (latticeStepLaw 2) P) ∧
      P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 0 ∧
      ¬ (∀ᵐ ω ∂P, ∃ᶠ n in atTop, partialSum ξ n ω = 0) := by
  intro P ξ
  have hlaw : ∀ i, HasLaw (ξ i) (latticeStepLaw 2) P := fun _ ↦ HasLaw.id
  have h0 : P {0} = 0 := by
    rw [show P = latticeStepLaw 2 from rfl, latticeStepLaw_singleton, ite_eq_right_iff.mpr]
    rintro ⟨j, h | h⟩
    · have := congrFun h j; simp at this
    · have := congrFun h j; simp at this
  have hsub : {ω : Fin 2 → ℤ | ∃ n ≥ 1, partialSum ξ n ω = 0} ⊆ {0} := by
    rintro ω ⟨n, hn, hsum⟩
    rw [Set.mem_singleton_iff]
    ext j
    have hj : (n : ℤ) * ω j = 0 := by
      simpa [ξ, partialSum_apply, sum_const, nsmul_eq_mul] using congrFun hsum j
    exact (mul_eq_zero.mp hj).resolve_left (by omega)
  have hret : P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 0 :=
    measure_mono_null hsub h0
  refine ⟨hlaw, hret, fun hfreq ↦ ?_⟩
  have hae : ∀ᵐ ω ∂P, ω ≠ 0 := by
    rwa [ae_iff, show {ω : Fin 2 → ℤ | ¬ ω ≠ 0} = {0} by ext; simp]
  obtain ⟨ω, hωf, hω0⟩ := (hfreq.and hae).exists
  obtain ⟨n, hn, hsum⟩ := Filter.frequently_atTop.mp hωf 1
  exact hω0 (Set.mem_singleton_iff.mp (hsub ⟨n, hn, hsum⟩))

/-- Sharpness of the symmetric step law: deterministic unit steps `+e₀` on `ℤ²` are mutually
independent, yet the walk never returns to `0` at any positive time. -/
example :
    let P : Measure Unit := Measure.dirac ()
    let ξ : ℕ → Unit → Fin 2 → ℤ := fun _ _ ↦ Pi.single 0 1
    iIndepFun ξ P ∧
      P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 0 ∧
      ¬ (∀ᵐ ω ∂P, ∃ᶠ n in atTop, partialSum ξ n ω = 0) := by
  intro P ξ
  have hindep : iIndepFun ξ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases hmem : ∀ i ∈ s, (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) ∈ sets i
    · have h1 : () ∈ ⋂ i ∈ s, ξ i ⁻¹' sets i := by simpa [ξ] using hmem
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem h1]
      symm
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_mem (show () ∈ ξ i ⁻¹' sets i from hmem i hi)]
      rfl
    · push Not at hmem
      obtain ⟨i, his, hi⟩ := hmem
      have h0 : () ∉ ⋂ j ∈ s, ξ j ⁻¹' sets j := fun hm ↦
        hi ((Set.mem_iInter₂.mp hm) i his)
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem h0]
      symm
      refine Finset.prod_eq_zero his ?_
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (show () ∉ ξ i ⁻¹' sets i from hi)]
  have hne : ∀ n ≥ 1, partialSum ξ n () ≠ 0 := fun n hn hsum ↦ by
    have := congrFun hsum 0
    simp [ξ, partialSum_apply] at this
    omega
  refine ⟨hindep, ?_, fun hfreq ↦ ?_⟩
  · have hemp : {ω : Unit | ∃ n ≥ 1, partialSum ξ n ω = 0} = ∅ := by
      ext ⟨⟩; simpa using hne
    rw [hemp, measure_empty]
  · obtain ⟨⟨⟩, hω⟩ := hfreq.exists
    obtain ⟨n, hn, hsum⟩ := Filter.frequently_atTop.mp hω 1
    exact hne n hn hsum

/-- Sharpness of `d = 2` in the squared-central-binomial formula: on the canonical product space
for `ℤ¹`, the walk satisfies `IsLatticeWalk 1` and has `P(S₂ = 0) = 1 / 2 ≠ (C(2, 1) / 4)²`. -/
example :
    let P : Measure (ℕ → Fin 1 → ℤ) := Measure.infinitePi fun _ ↦ latticeStepLaw 1
    let ξ : ℕ → (ℕ → Fin 1 → ℤ) → Fin 1 → ℤ := fun i ω ↦ ω i
    IsLatticeWalk 1 P ξ ∧
      P {ω | partialSum ξ 2 ω = 0} ≠ ((Nat.centralBinom 1 : ℝ≥0∞) / 4 ^ 1) ^ 2 := by
  intro P ξ
  have hw : IsLatticeWalk 1 P ξ :=
    ⟨fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        Measure.infinitePi_map_eval (fun _ ↦ latticeStepLaw 1) i⟩,
      iIndepFun_infinitePi fun _ ↦ measurable_id⟩
  refine ⟨hw, ?_⟩
  have h2 := hw.measure_partialSum_two_mul_eq_zero_one 1
  rw [show 2 * 1 = 2 by rfl] at h2
  rw [h2]
  intro heq
  have hreal := congrArg ENNReal.toReal heq
  norm_num [Nat.centralBinom, Nat.choose] at hreal

/-- Sharpness of `d = 2` from above: on the canonical product space for `ℤ³`, the walk satisfies
`IsLatticeWalk 3` and has `P(S₂ = 0) = 1 / 6 ≠ (C(2, 1) / 4)²`. -/
example :
    let P : Measure (ℕ → Fin 3 → ℤ) := Measure.infinitePi fun _ ↦ latticeStepLaw 3
    let ξ : ℕ → (ℕ → Fin 3 → ℤ) → Fin 3 → ℤ := fun i ω ↦ ω i
    IsLatticeWalk 3 P ξ ∧
      P {ω | partialSum ξ 2 ω = 0} = 1 / 6 ∧
      P {ω | partialSum ξ 2 ω = 0} ≠ ((Nat.centralBinom 1 : ℝ≥0∞) / 4 ^ 1) ^ 2 := by
  intro P ξ
  have hw : IsLatticeWalk 3 P ξ :=
    ⟨fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        Measure.infinitePi_map_eval (fun _ ↦ latticeStepLaw 3) i⟩,
      iIndepFun_infinitePi fun _ ↦ measurable_id⟩
  have hpi : ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag 1, Nat.multinomial univ m ^ 2 = 3 := by
    have hbij : ∑ _j : Fin 3, (1 : ℕ) =
        ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag 1, Nat.multinomial univ m ^ 2 := by
      refine Finset.sum_bij (fun j _ ↦ Pi.single j 1) ?_ ?_ ?_ ?_
      · intro j _; simp [mem_piAntidiag]
      · intro j₁ _ j₂ _ h
        simpa [Pi.single_eq_single_iff] using h
      · intro m hm
        have hsum : m 0 + m 1 + m 2 = 1 := by
          simpa [Fin.sum_univ_three] using (mem_piAntidiag.mp hm).left
        have hcases : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
            (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) := by omega
        rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · exact ⟨0, mem_univ _, funext fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
        · exact ⟨1, mem_univ _, funext fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
        · exact ⟨2, mem_univ _, funext fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
      · intro j _
        rw [Nat.multinomial_single, one_pow]
    simpa using hbij.symm
  have h2 : P {ω | partialSum ξ 2 ω = 0} = 1 / 6 := by
    have h := hw.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div 1
    rw [show 2 * 1 = 2 by rfl, hpi] at h
    rw [h, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [Nat.centralBinom, Nat.choose]
  refine ⟨hw, h2, ?_⟩
  rw [h2]
  intro heq
  have hreal := congrArg ENNReal.toReal heq
  norm_num [Nat.centralBinom, Nat.choose] at hreal

end Examples

end TauCeti.Probability
