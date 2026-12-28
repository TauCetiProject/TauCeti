/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QuadraticSums.Covariation
public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.SimpleCountingPath
import TauCeti.Topology.Order.LeftRightLim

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
* For `f = g` a simple counting path, the limit is the increment `f t - f s`. So the sum of the
  squared jumps in `(s, t]` is the number of jumps there. A Poisson process with such paths is its
  own quadratic variation.

## References

* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités,
  Lecture Notes in Mathematics 307, Springer, 1973, Chapitre I, translated by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 2.1.
-/

public section

open Filter Function Set TauCeti.Probability
open TauCeti.Examples.SkorokhodFiniteDimensional
open scoped NNReal Topology

namespace TauCeti.Examples.Covariation

variable {s t : ℝ≥0}

/-- The unit step is nondecreasing. -/
theorem monotone_unitStep (a : ℝ≥0) : Monotone (unitStep a) := fun x y hxy ↦ by
  simp only [unitStep_apply]
  split_ifs with hx hy
  exacts [le_rfl, absurd (hx.trans hxy) hy, zero_le_one, le_rfl]

/-- The unit step has bounded variation. -/
theorem boundedVariationOn_unitStep (a : ℝ≥0) (S : Set ℝ≥0) : BoundedVariationOn (unitStep a) S :=
  ((monotone_unitStep a).monotoneOn S).boundedVariationOn (C := 1) fun x _ ↦ by
    rw [unitStep_apply]
    split_ifs <;> simp

/-- The unit step at `a > 0` has a jump of size `1` at `a`, and no other jump. -/
theorem unitStep_sub_leftLim {a : ℝ≥0} (ha : 0 < a) (u : ℝ≥0) :
    unitStep a u - leftLim (unitStep a) u = if u = a then 1 else 0 := by
  split_ifs with hu
  · subst hu
    have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha⟩
    simp [funext (unitStep_apply u)]
  · exact sub_eq_zero.2 (continuousAt_unitStep hu).continuousWithinAt.leftLim_eq.symm

/-- If the increment of `f` over every cell of a uniform grid of `[s, t]` is `0` or `1`, the squared
increments add up to `f t - f s`. -/
theorem sum_mul_self_grid_eq {f : ℝ≥0 → ℝ} (hst : s ≤ t) (n : ℕ)
    (h : ∀ k ≤ n, f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
        f (s + ((k : ℝ≥0) / (n + 1)) * (t - s)) = 0 ∨
      f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
        f (s + ((k : ℝ≥0) / (n + 1)) * (t - s)) = 1) :
    ∑ k ∈ Finset.range (n + 1),
      (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) - f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
        (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
          f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) = f t - f s := by
  -- Every increment is equal to its square, and the sum of the increments telescopes.
  have hsq (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) - f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
        (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
          f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) =
      f (s + (((k + 1 : ℕ) : ℝ≥0) / (n + 1)) * (t - s)) -
        f (s + ((k : ℝ≥0) / (n + 1)) * (t - s)) := by
    push_cast
    rcases h k (Finset.mem_range_succ_iff.1 hk) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl hsq, Finset.sum_range_sub fun k : ℕ ↦
    f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))]
  simp [add_tsub_cancel_of_le hst]

/-! ### One common jump -/

/-- **Exactly one cell contains the jump.** For `s < 1 ≤ t` the squared increments of the unit step
at `1` add up to `1` over every uniform grid of `[s, t]`. -/
theorem sum_unitStep_mul_self_grid (hs : s < 1) (ht : 1 ≤ t) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (unitStep 1 (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
          unitStep 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
        (unitStep 1 (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
          unitStep 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) = 1 := by
  rw [sum_mul_self_grid_eq (hs.le.trans ht) n fun k _ ↦ ?_]
  · simp [unitStep_apply, ht, hs.not_ge]
  · have hle : s + ((k : ℝ≥0) / (n + 1)) * (t - s) ≤
        s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s) := by
      gcongr
      exact le_self_add
    have h := monotone_unitStep 1 hle
    simp only [unitStep_apply] at h ⊢
    split_ifs at h ⊢ <;> first | linarith | simp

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

/-! ### Simple counting paths -/

variable {f : ℝ≥0 → ℕ}

/-- **The covariation of a simple counting path with itself is its increment.** The squared
increments over the uniform grids of `[s, t]` add up to `f t - f s` as soon as every cell contains
at most one jump. -/
theorem eventually_sum_mul_self_grid_eq (hf : IsSimpleCountingPath f) (hst : s ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range (n + 1),
      ((f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) : ℝ) -
          f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
        ((f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) : ℝ) -
          f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) = f t - f s := by
  obtain ⟨δ, hδ, hgap⟩ := hf.exists_pos_forall_le_add_one t
  have hmesh : Tendsto (fun n : ℕ ↦ (t - s) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul (t - s)
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with n hn
  refine sum_mul_self_grid_eq (f := fun u ↦ (f u : ℝ)) hst n fun k hk ↦ ?_
  have hstep : s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s) =
      s + ((k : ℝ≥0) / (n + 1)) * (t - s) + (t - s) / (n + 1) := by ring
  have hle : s + ((k : ℝ≥0) / (n + 1)) * (t - s) ≤
      s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s) := hstep ▸ le_self_add
  have hkt : s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s) ≤ t := by
    have hk1 : (k + 1 : ℝ≥0) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_le_succ hk
    calc _ ≤ s + 1 * (t - s) := by gcongr
      _ = t := by rw [one_mul, add_tsub_cancel_of_le hst]
  have h1 := hf.monotone hle
  have h2 := hgap hle hkt (hstep ▸ by gcongr)
  obtain h | h : f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) =
      f (s + ((k : ℝ≥0) / (n + 1)) * (t - s)) ∨
      f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) =
      f (s + ((k : ℝ≥0) / (n + 1)) * (t - s)) + 1 := by omega
  all_goals simp [h]

/-- **The squared jumps of a simple counting path count its jumps.** Their sum over `(s, t]` is
`f t - f s`. -/
theorem tsum_jump_mul_self (hf : IsSimpleCountingPath f) (hst : s ≤ t) :
    ∑' u : Ioc s t, ((f u : ℝ) - leftLim (fun u ↦ (f u : ℝ)) u) *
      ((f u : ℝ) - leftLim (fun u ↦ (f u : ℝ)) u) = f t - f s := by
  have hmono : Monotone fun u ↦ (f u : ℝ) := Nat.mono_cast.comp hf.monotone
  have hbv : BoundedVariationOn (fun u ↦ (f u : ℝ)) (Icc s t) :=
    (hmono.monotoneOn _).boundedVariationOn (C := f t) fun u hu ↦ by
      simpa using hf.monotone hu.2
  exact tendsto_nhds_unique
    (hbv.tendsto_sum_mul_grid hf.isCadlag_natCast hf.isCadlag_natCast)
    (tendsto_nhds_of_eventually_eq (eventually_sum_mul_self_grid_eq hf hst))

end TauCeti.Examples.Covariation
