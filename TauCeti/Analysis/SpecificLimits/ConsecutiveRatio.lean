/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Sequences whose consecutive ratios converge

Let `u` be a sequence with `u (k + 1) / u k → l` and `l ≠ 0`. Then `u` has the same behaviour under
every fixed shift: `u (k + m) / u k → l ^ m` and `u (k - m) / u k → (l ^ m)⁻¹`. Consequently, for
a sequence `a` and a fixed finite set `s` of indices, the sum of the terms with `j ∈ s` of the
convolution `∑ⱼ a j * u (k - j)`, divided by `u k`, tends to `∑_{j ∈ s} a j / l ^ j`.

For `l = 1` these are the basic estimates for long-tailed sequences. They compare the ends of a
convolution with one of its factors.

## Main results

* `Filter.Tendsto.apply_add_div_apply`: the limit of `u (k + m) / u k`, also for `l = 0` if `u` is
  eventually nonzero.
* `Filter.Tendsto.apply_sub_div_apply`: the limit of `u (k - m) / u k`.
* `Filter.Tendsto.sum_mul_apply_sub_div_apply`: the limit of `(∑_{j ∈ s} a j * u (k - j)) / u k`.
-/

public section

open Filter Finset Topology

namespace Filter.Tendsto

section GroupWithZero

variable {𝕜 : Type*} [GroupWithZero 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]
  {u : ℕ → 𝕜} {l : 𝕜}

/-- If the consecutive ratios `u (k + 1) / u k` of an eventually nonzero sequence tend to `l`, then
`u (k + m) / u k` tends to `l ^ m` for every fixed `m`. If the limit `l` is nonzero (and points are
closed), then `u` is eventually nonzero, by the convention `x / 0 = 0`. For `l = 0` this has to be
assumed, since the terms of `u` can vanish at every second index. -/
theorem apply_add_div_apply (hu : Tendsto (fun k ↦ u (k + 1) / u k) atTop (𝓝 l))
    (hne : ∀ᶠ k in atTop, u k ≠ 0) (m : ℕ) :
    Tendsto (fun k ↦ u (k + m) / u k) atTop (𝓝 (l ^ m)) := by
  induction m with
  | zero => exact tendsto_const_nhds.congr' (hne.mono fun k hk ↦ by simp [hk])
  | succ m ih =>
    rw [pow_succ']
    refine ((hu.comp (tendsto_add_atTop_nat m)).mul ih).congr' ?_
    filter_upwards [(tendsto_add_atTop_nat m).eventually hne] with k hk
    simp only [Function.comp_apply, div_mul_div_cancel₀ hk, add_assoc]

/-- If the consecutive ratios `u (k + 1) / u k` tend to `l ≠ 0`, then `u (k - m) / u k` tends to
`(l ^ m)⁻¹` for every fixed `m`. -/
theorem apply_sub_div_apply [T1Space 𝕜] [ContinuousInv₀ 𝕜]
    (hu : Tendsto (fun k ↦ u (k + 1) / u k) atTop (𝓝 l)) (hl : l ≠ 0) (m : ℕ) :
    Tendsto (fun k ↦ u (k - m) / u k) atTop (𝓝 (l ^ m)⁻¹) := by
  have hne : ∀ᶠ k in atTop, u k ≠ 0 := (hu.eventually_ne hl).mono fun k hk h0 ↦ hk (by simp [h0])
  refine (((apply_add_div_apply hu hne m).comp (tendsto_sub_atTop_nat m)).inv₀
    (pow_ne_zero m hl)).congr' ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  simp [Nat.sub_add_cancel hk]

end GroupWithZero

/-- **Finitely many terms of a convolution.** If the consecutive ratios `u (k + 1) / u k` tend to
`l ≠ 0`, then the terms with `j ∈ s` of the convolution `∑ⱼ a j * u (k - j)`, divided by `u k`, have
the sum `∑_{j ∈ s} a j / l ^ j` in the limit `k → ∞`, for every sequence `a` and every fixed finite
set `s`. For `s = range n` this is one end of the convolution. -/
theorem sum_mul_apply_sub_div_apply {𝕜 : Type*} [DivisionSemiring 𝕜] [TopologicalSpace 𝕜]
    [T1Space 𝕜] [IsTopologicalSemiring 𝕜] [ContinuousInv₀ 𝕜] {u : ℕ → 𝕜} {l : 𝕜}
    (hu : Tendsto (fun k ↦ u (k + 1) / u k) atTop (𝓝 l)) (hl : l ≠ 0) (a : ℕ → 𝕜)
    (s : Finset ℕ) :
    Tendsto (fun k ↦ (∑ j ∈ s, a j * u (k - j)) / u k) atTop (𝓝 (∑ j ∈ s, a j / l ^ j)) := by
  simp_rw [Finset.sum_div, mul_div_assoc]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  simpa only [div_eq_mul_inv] using (apply_sub_div_apply hu hl j).const_mul (a j)

end Filter.Tendsto
