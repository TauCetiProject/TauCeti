/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QuadraticSums.Covariation
public import TauCeti.Probability.Process.SimpleCountingPath

/-!
# Covariation sums of simple counting paths

For càdlàg `f` of bounded variation on `[s, t]`, the sums of the squared increments of `f` over the
uniform grids of `[s, t]` converge to the sum of its squared jumps in `(s, t]`
(`BoundedVariationOn.tendsto_sum_mul_grid`). For a simple counting path all jumps have size one, and
both sides are the increment `f t - f s`, which is the number of jumps in `(s, t]`. So a Poisson
process with such paths is its own quadratic variation.

* `TauCeti.Probability.IsSimpleCountingPath.eventually_sum_mul_self_grid_eq`: the sums over all
  sufficiently fine uniform grids are equal to `f t - f s`.
* `TauCeti.Probability.IsSimpleCountingPath.tsum_jump_mul_self`: the squared jumps in `(s, t]` add
  up to `f t - f s`.

## References

* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités,
  Lecture Notes in Mathematics 307, Springer, 1973, Chapitre I, translated by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 2.1.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace TauCeti.Probability.IsSimpleCountingPath

variable {f : ℝ≥0 → ℕ} {s t : ℝ≥0}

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
    (tendsto_nhds_of_eventually_eq (hf.eventually_sum_mul_self_grid_eq hst))

end TauCeti.Probability.IsSimpleCountingPath
