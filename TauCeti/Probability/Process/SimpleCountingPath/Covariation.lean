/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QuadraticSums.Covariation
public import TauCeti.Probability.Process.SimpleCountingPath
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# Covariation sums of simple counting paths

For càdlàg `f` of bounded variation on `[s, t]`, the sums of the squared increments of `f` along
grids from `s` to `t` whose mesh tends to zero converge to the sum of its squared jumps in `(s, t]`
(`BoundedVariationOn.tendsto_sum_sub_mul_sub_of_isCadlag`). For a simple counting path all jumps
have size one, and both sides are the increment `f t - f s`, which is the number of jumps in
`(s, t]`. So a Poisson process with such paths is its own quadratic variation.

* `TauCeti.Probability.IsSimpleCountingPath.eventually_sum_sub_mul_self_eq`: along any family of
  monotone grids from `s` to `t` whose mesh tends to zero, the sums are eventually equal to
  `f t - f s`.
* `TauCeti.Probability.IsSimpleCountingPath.eventually_sum_mul_self_grid_eq`: the case of the
  uniform grids.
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

/-- **The covariation of a simple counting path with itself is its increment.** Along any family of
monotone grids `u k 0 = s ≤ ⋯ ≤ u k (n k) = t` whose mesh tends to zero, the squared increments
eventually add up to `f t - f s`, namely as soon as every cell contains at most one jump. -/
theorem eventually_sum_sub_mul_self_eq (hf : IsSimpleCountingPath f) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {u : ι → ℕ → ℝ≥0} {mesh : ι → ℝ} (hu : ∀ k, MonotoneOn (u k) (Iic (n k)))
    (hs : ∀ k, u k 0 = s) (ht : ∀ k, u k (n k) = t)
    (hmesh : ∀ k i, i < n k → dist (u k (i + 1)) (u k i) ≤ mesh k)
    (hlim : Tendsto mesh l (𝓝 0)) :
    ∀ᶠ k in l, ∑ i ∈ Finset.range (n k),
      ((f (u k (i + 1)) : ℝ) - f (u k i)) * ((f (u k (i + 1)) : ℝ) - f (u k i)) = f t - f s := by
  obtain ⟨δ, hδ, hgap⟩ := hf.exists_pos_forall_le_add_one t
  filter_upwards [hlim.eventually_lt_const (NNReal.coe_pos.2 hδ)] with k hk
  rw [← hs k, ← ht k]
  refine sum_range_sub_mul_self_eq (a := fun i ↦ (f (u k i) : ℝ)) fun i hi ↦ ?_
  have hle : u k i ≤ u k (i + 1) := hu k (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.le_succ
  have hlt : u k (i + 1) < u k i + δ := by
    have hd := (hmesh k i hi).trans_lt hk
    rw [NNReal.dist_eq, abs_lt] at hd
    rw [← NNReal.coe_lt_coe, NNReal.coe_add]
    linarith [hd.2]
  have h1 := hf.monotone hle
  have h2 := hgap hle (ht k ▸ hu k (mem_Iic.2 hi) self_mem_Iic hi) hlt
  obtain h | h : f (u k (i + 1)) = f (u k i) ∨ f (u k (i + 1)) = f (u k i) + 1 := by omega
  all_goals simp [h]

/-- The squared increments of a simple counting path over the uniform grids of `[s, t]` eventually
add up to `f t - f s`. -/
theorem eventually_sum_mul_self_grid_eq (hf : IsSimpleCountingPath f) (hst : s ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range (n + 1),
      ((f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) : ℝ) -
          f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
        ((f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) : ℝ) -
          f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) = f t - f s := by
  have hgrid (n k : ℕ) :
      s + ((k : ℝ≥0) / (n + 1)) * (t - s) = NNReal.uniformGrid s t (n + 1) k := by
    rw [NNReal.uniformGrid_def, Nat.cast_succ, div_mul_eq_mul_div, mul_div_assoc]
  have h := hf.eventually_sum_sub_mul_self_eq (n := fun n : ℕ ↦ n + 1)
    (fun n ↦ (NNReal.monotone_uniformGrid s t (n + 1)).monotoneOn _)
    (fun n ↦ NNReal.uniformGrid_zero s t (n + 1))
    (fun n ↦ NNReal.uniformGrid_self hst n.succ_ne_zero)
    (fun n k _ ↦ (NNReal.dist_uniformGrid_succ s t (n + 1) k).le)
    ((tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1))
  simpa only [← hgrid, Nat.cast_succ] using h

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
