/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QuadraticSums.Covariation
public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional

/-!
# Examples: covariation sums of paths with unit jumps

For càdlàg `f, g : ℝ≥0 → ℝ` with `f` of bounded variation on `[s, t]`, the sums of the products of
the increments of `f` and `g` over the uniform grids of `[s, t]` converge to the sum of the products
of their jumps in `(s, t]` (`BoundedVariationOn.tendsto_sum_mul_grid`). Here both sides are computed
for paths whose jumps have size one.

* For `f = g` the unit step `1_{[1, ∞)}` and `s < 1 ≤ t`, exactly one cell of every grid contains
  the jump. Every sum is `1`, and so is the square of the only jump.
* For `s = t` every cell has length `0` and there are no jumps, so both sides are `0`.
* For the unit steps at `1` and at `2` there is no common jump and the limit is `0`, although the
  sum over the single cell `(0, 2]` is `1`: only fine grids separate the two jumps.

## References

* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités,
  Lecture Notes in Mathematics 307, Springer, 1973, Chapitre I, translated by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 2.1.
-/

public section

open Filter Function Set
open TauCeti.Examples.SkorokhodFiniteDimensional
open scoped NNReal Topology

namespace TauCeti.Examples.Covariation

variable {s t : ℝ≥0}

/-! ### One common jump -/

/-- **Exactly one cell contains the jump.** For `s < 1 ≤ t` the squared increments of the unit step
at `1` add up to `1` over every uniform grid of `[s, t]`. -/
theorem sum_unitStep_mul_self_grid (hs : s < 1) (ht : 1 ≤ t) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (unitStep 1 (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
          unitStep 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
        (unitStep 1 (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
          unitStep 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) = 1 := by
  -- Every increment is `0` or `1`, so it is equal to its square, and the increments telescope.
  have h (k : ℕ) : (unitStep 1 (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
        unitStep 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
      (unitStep 1 (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
        unitStep 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) =
      unitStep 1 (s + (((k + 1 : ℕ) : ℝ≥0) / (n + 1)) * (t - s)) -
        unitStep 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s)) := by
    have hle : s + ((k : ℝ≥0) / (n + 1)) * (t - s) ≤
        s + (((k + 1 : ℕ) : ℝ≥0) / (n + 1)) * (t - s) := by
      gcongr
      exact k.le_succ
    have hmono := monotone_unitStep 1 hle
    simp only [unitStep_apply, Nat.cast_succ] at hmono ⊢
    split_ifs at hmono ⊢ <;> linarith
  rw [Finset.sum_congr rfl fun k _ ↦ h k,
    Finset.sum_range_sub fun k : ℕ ↦ unitStep 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))]
  simp [unitStep_apply, add_tsub_cancel_of_le (hs.le.trans ht), ht, hs.not_ge]

/-- The square of the only jump of the unit step at `1` is `1`. -/
theorem tsum_jump_unitStep_mul_self (hs : s < 1) (ht : 1 ≤ t) :
    ∑' u : Ioc s t, (unitStep 1 u - leftLim (unitStep 1) u) *
      (unitStep 1 u - leftLim (unitStep 1) u) = 1 := by
  rw [tsum_eq_single ⟨1, hs, ht⟩ fun u hu ↦ ?_]
  · simp [unitStep_sub_leftLim]
  · simp [unitStep_sub_leftLim, show (u : ℝ≥0) ≠ 1 from fun h ↦ hu (Subtype.ext h)]

-- On `[0, 2]` the general theorem gives the limit `1` of the constant sequence `1`.
example : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (unitStep 1 (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
          unitStep 1 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0))) *
        (unitStep 1 (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
          unitStep 1 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0)))) atTop (𝓝 1) :=
  tsum_jump_unitStep_mul_self zero_lt_one one_le_two ▸
    (boundedVariationOn_unitStep 1 _).tendsto_sum_mul_grid (unitStep 1).isCadlag
      (unitStep 1).isCadlag

/-! ### An empty interval -/

-- For `s = t` every sum is `0`, and there are no jumps in `(s, s]`.
example (f g : ℝ≥0 → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (s - s)) - f (s + ((k : ℝ≥0) / (n + 1)) * (s - s))) *
        (g (s + ((k + 1 : ℝ≥0) / (n + 1)) * (s - s)) -
          g (s + ((k : ℝ≥0) / (n + 1)) * (s - s))) = 0 ∧
    ∑' u : Ioc s s, (f u - leftLim f u) * (g u - leftLim g u) = 0 := by
  have : IsEmpty (Ioc s s) := by simp
  simp

/-! ### No common jump -/

-- The unit steps at `1` and at `2` have no common jump, so the limit is `0`.
example : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (unitStep 1 (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
          unitStep 1 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0))) *
        (unitStep 2 (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
          unitStep 2 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0)))) atTop (𝓝 0) := by
  have h := (boundedVariationOn_unitStep 1 (Icc 0 2)).tendsto_sum_mul_grid (unitStep 1).isCadlag
    (unitStep 2).isCadlag
  have h0 (u : ℝ≥0) : (unitStep 1 u - leftLim (unitStep 1) u) *
      (unitStep 2 u - leftLim (unitStep 2) u) = 0 := by
    rw [unitStep_sub_leftLim zero_lt_one, unitStep_sub_leftLim zero_lt_two]
    split_ifs with h1 h2 <;> simp_all
  simpa only [h0, tsum_zero] using h

-- The sum over the grid with the single cell `(0, 2]`, which contains both jumps, is `1`.
example : (unitStep 1 2 - unitStep 1 0) * (unitStep 2 2 - unitStep 2 0) = 1 := by
  simp [unitStep_apply]

end TauCeti.Examples.Covariation
