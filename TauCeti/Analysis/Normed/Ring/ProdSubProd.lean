/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Comparing products and powers in seminormed rings

For families taking values in the closed unit ball of a seminormed commutative ring, the difference
of the products is controlled by the sum of the pointwise differences:

```text
‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖
```

Only `‖a i‖ ≤ 1` and `‖b i‖ ≤ 1` are assumed: the bound `norm_prod_sub_prod_le_sum_norm_sub` holds
in any seminormed commutative ring, `ℝ` and `ℂ` included, without assuming `‖1‖ = 1`. For an empty
`s` both sides are `0`.

The bounds on a single product, `TauCeti.norm_prod_le_prod_norm`, `TauCeti.norm_prod_le_one` and
its nonempty form `TauCeti.norm_prod_le_one_of_nonempty` (which needs no `‖1‖ = 1`), are in
`TauCeti.Analysis.Normed.Ring.Basic`. The real-valued corollary
`abs_prod_sub_prod_le_sum_abs_sub` is phrased with `|·|`.

This is the elementary step that turns coordinatewise convergence of finitely many bounded
observables into convergence of their product, without Hölder or dominated-convergence machinery.

A second comparison measures how far a product of translates `∏ i ∈ s, (z + a i)` is from the
power `z ^ #s`, without any bound on `z`: in a seminormed commutative ring with `‖1‖ = 1`,

```text
‖∏ i ∈ s, (z + a i) - z ^ #s‖ ≤ ∏ i ∈ s, (‖z‖ + ‖a i‖) - ‖z‖ ^ #s
```

(`TauCeti.norm_prod_add_sub_pow_card_le`), and so at most `(‖z‖ + A) ^ #s - ‖z‖ ^ #s` when every
`‖a i‖ ≤ A` (`TauCeti.norm_prod_add_sub_pow_card_le_of_norm_le`). Expanding the product, the
difference is the sum over the nonempty subsets `t ⊆ s` of `z ^ (#s - #t) * ∏ i ∈ t, a i`, and the
right side is the same sum for the norms. This controls a polynomial whose roots are moved by the
`a i` away from a multiple root at `0`.

Finally, in any seminormed ring, commutative or not and without assuming `‖1‖ ≤ 1`, the
telescoping identity `aⁿ⁺¹ - bⁿ⁺¹ = a (aⁿ - bⁿ) + (a - b) bⁿ` bounds a difference of powers by the
difference of the bases (`TauCeti.norm_pow_sub_pow_le`):

```text
‖aⁿ - bⁿ‖ ≤ ‖a - b‖ n max(‖a‖, ‖b‖)ⁿ⁻¹
```

This is the normed counterpart of `abs_pow_sub_pow_le` for linearly ordered rings. It compares `zⁿ`
with `(z')ⁿ` when `z` and `z'` are close relative to their size, for instance a point of a vertical
strip with its imaginary part.
-/

public section

namespace TauCeti

open Finset

/-- **Telescoping bound for a product of unit-ball elements.** If `‖a i‖ ≤ 1` and `‖b i‖ ≤ 1` for
every `i ∈ s`, then the difference of the products is at most the sum of the pointwise
differences. -/
theorem norm_prod_sub_prod_le_sum_norm_sub {ι R : Type*} [SeminormedCommRing R]
    (s : Finset ι) {a b : ι → R}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j s hj hs ih =>
    simp only [mem_cons, forall_eq_or_imp] at ha hb
    rw [prod_cons, prod_cons, sum_cons]
    calc _ = ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖ := by
          congr 1; ring
      _ ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * ∑ i ∈ s, ‖a i - b i‖ + ‖a j - b j‖ * 1 := by
          gcongr; exacts [ha.1, ih ha.2 hb.2, norm_prod_le_one_of_nonempty hs hb.2]
      _ = _ := by ring

/-- **Real-valued form** of `norm_prod_sub_prod_le_sum_norm_sub`, phrased with `|·|`: if
`|a i| ≤ 1` and `|b i| ≤ 1` for every `i ∈ s`, then the difference of the products is at most the
sum of the pointwise differences. -/
theorem abs_prod_sub_prod_le_sum_abs_sub {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  simpa only [Real.norm_eq_abs] using
    norm_prod_sub_prod_le_sum_norm_sub s (a := a) (b := b)
      (fun i hi => by simpa only [Real.norm_eq_abs] using ha i hi)
      (fun i hi => by simpa only [Real.norm_eq_abs] using hb i hi)

/-- **A product of translates is close to a power.** In a seminormed commutative ring with
`‖1‖ = 1`, the product `∏ i ∈ s, (z + a i)` differs from `z ^ #s` by at most
`∏ i ∈ s, (‖z‖ + ‖a i‖) - ‖z‖ ^ #s`, the same difference for the norms. -/
theorem norm_prod_add_sub_pow_card_le {ι R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (s : Finset ι) (z : R) (a : ι → R) :
    ‖∏ i ∈ s, (z + a i) - z ^ #s‖ ≤ ∏ i ∈ s, (‖z‖ + ‖a i‖) - ‖z‖ ^ #s := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [prod_cons, prod_cons, card_cons, pow_succ, pow_succ]
    calc ‖(z + a j) * ∏ i ∈ s, (z + a i) - z ^ #s * z‖
        = ‖(z + a j) * (∏ i ∈ s, (z + a i) - z ^ #s) + a j * z ^ #s‖ := by congr 1; ring
      _ ≤ ‖z + a j‖ * ‖∏ i ∈ s, (z + a i) - z ^ #s‖ + ‖a j‖ * ‖z ^ #s‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (‖z‖ + ‖a j‖) * (∏ i ∈ s, (‖z‖ + ‖a i‖) - ‖z‖ ^ #s) + ‖a j‖ * ‖z‖ ^ #s := by
          gcongr
          exacts [norm_add_le _ _, norm_pow_le _ _]
      _ = (‖z‖ + ‖a j‖) * ∏ i ∈ s, (‖z‖ + ‖a i‖) - ‖z‖ ^ #s * ‖z‖ := by ring

/-- **A product of small translates is close to a power.** If `‖a i‖ ≤ A` for every `i ∈ s`, then
`∏ i ∈ s, (z + a i)` differs from `z ^ #s` by at most `(‖z‖ + A) ^ #s - ‖z‖ ^ #s`. -/
theorem norm_prod_add_sub_pow_card_le_of_norm_le {ι R : Type*} [SeminormedCommRing R]
    [NormOneClass R] (s : Finset ι) (z : R) {a : ι → R} {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) :
    ‖∏ i ∈ s, (z + a i) - z ^ #s‖ ≤ (‖z‖ + A) ^ #s - ‖z‖ ^ #s := by
  refine (norm_prod_add_sub_pow_card_le s z a).trans (sub_le_sub_right ?_ _)
  calc ∏ i ∈ s, (‖z‖ + ‖a i‖) ≤ ∏ _i ∈ s, (‖z‖ + A) :=
        prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ by gcongr; exact ha i hi
    _ = (‖z‖ + A) ^ #s := prod_const _

/-- A difference of `n`-th powers is at most `n` times the difference of the bases times the
`(n - 1)`-st power of the larger norm. -/
theorem norm_pow_sub_pow_le {R : Type*} [SeminormedRing R] (a b : R) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ * n * max ‖a‖ ‖b‖ ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    set M := max ‖a‖ ‖b‖
    have hb : ‖b ^ n‖ ≤ M ^ n :=
      (norm_pow_le' b hn).trans (pow_le_pow_left₀ (norm_nonneg b) (le_max_right _ _) n)
    have hMn : M ^ (n - 1) * ‖a‖ ≤ M ^ n := by
      rw [← pow_sub_one_mul (by omega : n ≠ 0)]
      gcongr
      exact le_max_left _ _
    calc
      ‖a ^ (n + 1) - b ^ (n + 1)‖ = ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖ := by
        rw [pow_succ', pow_succ' b, mul_sub, sub_mul, sub_add_sub_cancel]
      _ ≤ ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖a‖ * (‖a - b‖ * n * M ^ (n - 1)) + ‖a - b‖ * M ^ n := by gcongr
      _ = ‖a - b‖ * n * (M ^ (n - 1) * ‖a‖) + ‖a - b‖ * M ^ n := by ring
      _ ≤ ‖a - b‖ * n * M ^ n + ‖a - b‖ * M ^ n := by gcongr
      _ = ‖a - b‖ * ↑(n + 1) * M ^ (n + 1 - 1) := by
        rw [add_tsub_cancel_right]
        push_cast
        ring

end TauCeti
