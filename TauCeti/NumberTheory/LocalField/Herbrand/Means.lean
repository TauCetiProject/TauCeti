/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rams and means of a sequence of slopes

The wild ramification of a separable extension `L/K` of local fields with residue characteristic
`p` and tame ramification index `ε` is recorded by its Swan slopes `s_1 ≤ ⋯ ≤ s_w`. The LMFDB
presents the same datum in two further ways, both linear in the slopes. With `s_0 = r_0 = m_0 = 0`,

* the **rams** satisfy `r_k = r_{k-1} + ε p^{k-1} (s_k - s_{k-1})`; they are the values at the
  slopes of the piecewise affine function of slope `ε p^k` on `[s_k, s_{k+1}]`, the inverse
  Herbrand function of `L/K`;
* the **means** are `m_k = ∑_{j ≤ k} (p - 1) s_j / p^{k+1-j}`, the weighted averages of
  `s_k, s_{k-1}, …, s_1, 0, 0, …` with weights `(p - 1)/p, (p - 1)/p², …`; the last one, `m_w`,
  gives the discriminant exponent `c = f (e - 1 + e m_w)` of `L/K`, for the residue degree `f` and
  ramification index `e`.

This file defines the two transforms for an arbitrary sequence `s : ℕ → ℚ` and proves the
identities that pass between the three presentations. They are pure arithmetic; that they compute
the invariants of `L/K` is proved elsewhere (`TauCeti.coe_herbrand_inverseHerbrand_swanSlope`,
`Polynomial.IsEisensteinAt.rams_eq_map_slopeRam` and `TauCeti.mean_eq_slopeMean`).

Entries are indexed from `1`, the entry of index `0` being the convention `s_0 = 0`; it is a
hypothesis exactly in the identities that need it.

## Main definitions

* `TauCeti.slopeRam`: the `k`-th ram `r_k` of a sequence of slopes.
* `TauCeti.slopeMean`: the `k`-th mean `m_k` of a sequence of slopes.

## Main results

* `TauCeti.slope_succ_eq_slopeMean`: `s_k = (p m_k - m_{k-1}) / (p - 1)`.
* `TauCeti.slope_succ_sub_eq_slopeRam`: `s_k - s_{k-1} = (r_k - r_{k-1}) / (ε p^{k-1})`.
* `TauCeti.slope_sub_slopeMean`: `s_k - m_k = r_k / (ε p^k)`, the *tiny rams*.
* `TauCeti.slopeMean_succ_sub`: `m_k - m_{k-1} = (p - 1) r_k / (ε p^k)`, the *small rams*.
* `TauCeti.slopeRam_succ_eq_slopeMean`: `r_k = ε p^k (m_k - m_{k-1}) / (p - 1)`.
* `TauCeti.slopeMean_eq_sum_slopeRam`: `m_k = ∑_{j ≤ k} (p - 1) r_j / (ε p^j)`.

## References

* The LMFDB Collaboration, *The L-functions and modular forms database*, local-field knowls
  `lf.herbrand_invariant`, `lf.means` and `lf.rams`.
-/

public section

namespace TauCeti

/-- The `k`-th **ram** `r_k = ∑_{j < k} ε p^j (s_{j+1} - s_j)` of a sequence of slopes `s`, for
tame ramification index `ε` and residue characteristic `p`. When `s_0 ≤ s_1 ≤ ⋯ ≤ s_k`, it is
the value at `s_k` of the piecewise affine function that sends `s_0` to `0` and has slope `ε p^j` on
`[s_j, s_{j+1}]` for `j < k`. -/
def slopeRam (p ε : ℕ) (s : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, (ε : ℚ) * (p : ℚ) ^ j * (s (j + 1) - s j)

/-- The `k`-th **mean** `m_k = ∑_{1 ≤ j ≤ k} (p - 1) s_j / p^{k+1-j}` of a sequence of slopes
`s`, for residue characteristic `p`. The sum is indexed by `j - 1`. -/
def slopeMean (p : ℕ) (s : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, ((p : ℚ) - 1) * s (j + 1) / (p : ℚ) ^ (k - j)

variable (p ε : ℕ) (s : ℕ → ℚ) (k : ℕ)

/-- Defining formula for `slopeRam`. -/
theorem slopeRam_def :
    slopeRam p ε s k = ∑ j ∈ Finset.range k, (ε : ℚ) * (p : ℚ) ^ j * (s (j + 1) - s j) := (rfl)

/-- Defining formula for `slopeMean`. -/
theorem slopeMean_def :
    slopeMean p s k = ∑ j ∈ Finset.range k, ((p : ℚ) - 1) * s (j + 1) / (p : ℚ) ^ (k - j) := (rfl)

@[simp]
theorem slopeRam_zero : slopeRam p ε s 0 = 0 := by simp [slopeRam_def]

@[simp]
theorem slopeMean_zero : slopeMean p s 0 = 0 := by simp [slopeMean_def]

/-- `r_{k+1} = r_k + ε p^k (s_{k+1} - s_k)`. -/
theorem slopeRam_succ :
    slopeRam p ε s (k + 1) = slopeRam p ε s k + ε * (p : ℚ) ^ k * (s (k + 1) - s k) := by
  rw [slopeRam_def, slopeRam_def, Finset.sum_range_succ]

/-- `m_{k+1} = (m_k + (p - 1) s_{k+1}) / p`: each mean averages the previous one with the next
slope. -/
theorem slopeMean_succ :
    slopeMean p s (k + 1) = (slopeMean p s k + ((p : ℚ) - 1) * s (k + 1)) / p := by
  rw [slopeMean_def, slopeMean_def, Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one,
    add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.succ_sub (Finset.mem_range.1 hj).le, pow_succ, div_div]

variable {p ε s}

/-- The slopes from the means: `s_{k+1} = (p m_{k+1} - m_k) / (p - 1)`. -/
theorem slope_succ_eq_slopeMean (hp : 1 < p) :
    s (k + 1) = (p * slopeMean p s (k + 1) - slopeMean p s k) / (p - 1) := by
  have hp₀ : (p : ℚ) ≠ 0 := by positivity
  have hp₁ : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.ne')
  rw [slopeMean_succ]
  field_simp
  ring

/-- The slopes from the rams: `s_{k+1} - s_k = (r_{k+1} - r_k) / (ε p^k)`. -/
theorem slope_succ_sub_eq_slopeRam (hp : p ≠ 0) (hε : ε ≠ 0) :
    s (k + 1) - s k = (slopeRam p ε s (k + 1) - slopeRam p ε s k) / (ε * (p : ℚ) ^ k) := by
  rw [slopeRam_succ, add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)]

/-- The **tiny rams**: `s_k - m_k = r_k / (ε p^k)`. -/
theorem slope_sub_slopeMean (hp : p ≠ 0) (hε : ε ≠ 0) (h₀ : s 0 = 0) :
    s k - slopeMean p s k = slopeRam p ε s k / (ε * (p : ℚ) ^ k) := by
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    rw [slopeMean_succ, slopeRam_succ, eq_div_iff (by positivity)]
    rw [eq_div_iff (by positivity)] at ih
    rw [← ih]
    field_simp
    ring

/-- The **small rams**: `m_{k+1} - m_k = (p - 1) r_{k+1} / (ε p^{k+1})`. -/
theorem slopeMean_succ_sub (hp : p ≠ 0) (hε : ε ≠ 0) (h₀ : s 0 = 0) :
    slopeMean p s (k + 1) - slopeMean p s k =
      (p - 1) * slopeRam p ε s (k + 1) / (ε * (p : ℚ) ^ (k + 1)) := by
  rw [mul_div_assoc, ← slope_sub_slopeMean (k + 1) hp hε h₀, slopeMean_succ]
  field_simp
  ring

/-- The rams from the means: `r_{k+1} = ε p^{k+1} (m_{k+1} - m_k) / (p - 1)`. -/
theorem slopeRam_succ_eq_slopeMean (hp : 1 < p) (h₀ : s 0 = 0) :
    slopeRam p ε s (k + 1) =
      ε * (p : ℚ) ^ (k + 1) * (slopeMean p s (k + 1) - slopeMean p s k) / (p - 1) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [slopeRam_def]
  have hp₁ : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.ne')
  rw [slopeMean_succ_sub k (Nat.zero_lt_of_lt hp).ne' hε h₀]
  field_simp

/-- The means from the rams: `m_k = ∑_{1 ≤ j ≤ k} (p - 1) r_j / (ε p^j)`. -/
theorem slopeMean_eq_sum_slopeRam (hp : p ≠ 0) (hε : ε ≠ 0) (h₀ : s 0 = 0) :
    slopeMean p s k =
      ∑ j ∈ Finset.range k, (p - 1) * slopeRam p ε s (j + 1) / (ε * (p : ℚ) ^ (j + 1)) := by
  simp_rw [← slopeMean_succ_sub _ hp hε h₀]
  rw [Finset.sum_range_sub, slopeMean_zero, sub_zero]

end TauCeti
