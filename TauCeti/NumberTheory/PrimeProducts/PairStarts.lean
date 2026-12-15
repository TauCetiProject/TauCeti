/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Data.Nat.Prime.Finset

/-!
# The starts at which a pair of factors occupies two moving windows

Fix reals `x`, `u` and a band `[a, b]` of starts `t`. A pair of positive reals `(p, q)` occupies
the two moving windows `(t, u * t]` and `(x / t, u * x / t]` when `t < p ≤ u * t` and
`x / t < q ≤ u * x / t`. For `0 < u`, `0 < q` and `0 < t`, clearing the denominators shows that the
set of such starts in `[a, b]` is

  `[a, b] ∩ [p / u, p) ∩ (x / q, u * x / q]`.

For `u = 1 + d` with `0 ≤ d`, a nonempty set of this form has `p / (1 + d) ≤ b`, so its length is
at most `p - p / (1 + d) = d * (p / (1 + d)) ≤ d * b`. Summing the indicators over a finite family
of pairs and integrating gives at most `d * b` times the number of pairs.

## Main definitions

* `TauCeti.pairStarts x a b u p q`: the set `[a, b] ∩ [p / u, p) ∩ (x / q, u * x / q]`.

## Main statements

* `TauCeti.mem_pairStarts`: for `0 < u`, `0 < q` and `0 < t`, `t ∈ pairStarts x a b u p q` if
  and only if `t ∈ [a, b]`, `t < p ≤ u * t` and `x / t < q ≤ u * x / t`.
* `TauCeti.volume_pairStarts_le`: for `0 ≤ d`, the set `pairStarts x a b (1 + d) p q` has
  Lebesgue measure at most `d * b`.
* `TauCeti.lintegral_sum_indicator_pairStarts_le`: for `0 ≤ d`, the integral of the sum of the
  indicators of `pairStarts x a b (1 + d) (p i) (q i)` over `i ∈ s` is at most `#s * (d * b)`.

## References

* A. Henriksson, *Balanced semiprimes in short intervals under the Riemann hypothesis*,
  Theorem 1.1 and §2, equations (1)-(4). The set of starts of a fixed pair and its length bound
  appear in §2. [DOI 10.5281/zenodo.24416597](https://doi.org/10.5281/zenodo.24416597)
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The starts `t ∈ [a, b]` at which `p` and `q` occupy the two moving windows `(t, u * t]` and
`(x / t, u * x / t]`, written as `[a, b] ∩ [p / u, p) ∩ (x / q, u * x / q]`. -/
noncomputable def pairStarts (x a b u p q : ℝ) : Set ℝ :=
  Icc a b ∩ Ico (p / u) p ∩ Ioc (x / q) (u * x / q)

/-- `pairStarts x a b u p q` is `[a, b] ∩ [p / u, p) ∩ (x / q, u * x / q]`. -/
theorem pairStarts_def (x a b u p q : ℝ) :
    pairStarts x a b u p q = Icc a b ∩ Ico (p / u) p ∩ Ioc (x / q) (u * x / q) := (rfl)

/-- For `0 < u`, `0 < q` and `0 < t`, the start `t` lies in `pairStarts x a b u p q` if and only
if `t ∈ [a, b]`, `t < p ≤ u * t` and `x / t < q ≤ u * x / t`. -/
theorem mem_pairStarts {x a b u p q t : ℝ} (hu : 0 < u) (hq : 0 < q) (ht : 0 < t) :
    t ∈ pairStarts x a b u p q ↔
      t ∈ Icc a b ∧ t < p ∧ p ≤ u * t ∧ x / t < q ∧ q ≤ u * x / t := by
  simp only [pairStarts_def, mem_inter_iff, mem_Ico, mem_Ioc, div_le_iff₀ hu, div_lt_iff₀ hq,
    le_div_iff₀ hq, div_lt_iff₀ ht, le_div_iff₀ ht, mul_comm q t, mul_comm u t]
  tauto

/-- `pairStarts x a b u p q` is a measurable set. -/
theorem measurableSet_pairStarts (x a b u p q : ℝ) : MeasurableSet (pairStarts x a b u p q) :=
  (measurableSet_Icc.inter measurableSet_Ico).inter measurableSet_Ioc

/-- For `0 ≤ d`, the set `pairStarts x a b (1 + d) p q` has Lebesgue measure at most `d * b`. -/
theorem volume_pairStarts_le (x a b d p q : ℝ) (hd : 0 ≤ d) :
    volume (pairStarts x a b (1 + d) p q) ≤ ENNReal.ofReal (d * b) := by
  rcases (pairStarts x a b (1 + d) p q).eq_empty_or_nonempty with h |
    ⟨t, ⟨⟨-, htb⟩, hpt, -⟩, -⟩
  · rw [h, measure_empty]
    exact bot_le
  have hu : 1 + d ≠ 0 := by linarith
  have hlen : p - p / (1 + d) = d * (p / (1 + d)) := by
    field_simp
    ring
  calc volume (pairStarts x a b (1 + d) p q) ≤ volume (Ico (p / (1 + d)) p) :=
        measure_mono (inter_subset_left.trans inter_subset_right)
    _ = ENNReal.ofReal (d * (p / (1 + d))) := by rw [Real.volume_Ico, hlen]
    _ ≤ ENNReal.ofReal (d * b) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpt.trans htb) hd)

/-- For `0 ≤ d` and a finite family of pairs `(p i, q i)`, `i ∈ s`, the integral over the starts
of the sum of the indicators of `pairStarts x a b (1 + d) (p i) (q i)` is at most
`#s * (d * b)`. -/
theorem lintegral_sum_indicator_pairStarts_le (x a b d : ℝ) {ι : Type*} (s : Finset ι)
    (p q : ι → ℝ) (hd : 0 ≤ d) :
    ∫⁻ t, ∑ i ∈ s, (pairStarts x a b (1 + d) (p i) (q i)).indicator 1 t ≤
      s.card * ENNReal.ofReal (d * b) := by
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_one.indicator (measurableSet_pairStarts ..)]
  calc ∑ i ∈ s, ∫⁻ t, (pairStarts x a b (1 + d) (p i) (q i)).indicator 1 t
      ≤ ∑ _i ∈ s, ENNReal.ofReal (d * b) := Finset.sum_le_sum fun i _ ↦
        (lintegral_indicator_one (measurableSet_pairStarts ..)).trans_le
          (volume_pairStarts_le x a b d _ _ hd)
    _ = s.card * ENNReal.ofReal (d * b) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### The endpoint check at `x = 35`, `u = 2`, `p = 7` and `[a, b] = [3, 8]` -/

/-- For `q = 5` the first window needs `t < 7` and the second needs `7 < t`. -/
example : pairStarts 35 3 8 2 7 5 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
  simp only [pairStarts_def, mem_inter_iff, mem_Icc, mem_Ico, mem_Ioc] at ht
  linarith [ht.1.2.2, ht.2.1]

/-- For `q = 11` the set of starts is `[7 / 2, 70 / 11]`. -/
example : pairStarts 35 3 8 2 7 11 = Icc (7 / 2) (70 / 11) := by
  ext t
  simp only [pairStarts_def, mem_inter_iff, mem_Icc, mem_Ico, mem_Ioc]
  constructor
  · rintro ⟨⟨-, h, -⟩, -, h'⟩
    exact ⟨h, by linarith⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### Injectivity of the product on pairs of primes that a real number separates -/

/-- For primes `q < N < p`, the product `p * q` determines `(p, q)`. -/
example {N : ℝ} : Set.InjOn (fun pq : ℕ × ℕ ↦ pq.1 * pq.2)
    {pq | pq.1.Prime ∧ pq.2.Prime ∧ (pq.2 : ℝ) < N ∧ N < pq.1} := by
  refine Nat.injOn_mul_of_prime_of_le.mono ?_
  rintro pq ⟨hp, hq, h1, h2⟩
  exact ⟨hp, hq.pos, by exact_mod_cast (h1.trans h2).le⟩

end TauCeti
