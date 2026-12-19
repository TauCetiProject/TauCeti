/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Strongly measurable maps into `ℓ^∞` that are uniformly continuous along a totally bounded set

The space `ℓ^∞(ι; W)` is not separable for infinite `ι`, so a map `g : α → ℓ^∞(ι; W)` whose
coordinates `x ↦ g x i` are all strongly measurable need not be strongly measurable itself. This
file gives a sufficient condition: the coordinates of each `g x` depend uniformly continuously on a
parameter `τ i` ranging over a totally bounded set, with a modulus that may depend on `x` but not
on `i` (`TauCeti.stronglyMeasurable_lp_infty_of_forall_dist_lt`).

The proof replaces each `i` by an index `j` whose parameter `τ j` lies in a fixed finite
`1 / (n + 1)`-net of the parameters. The resulting maps factor through the finite-dimensional
product of finitely many coordinates, hence are strongly measurable, and they converge to `g`
pointwise in the `ℓ^∞` norm.

The typical parameter is a finite tuple of real numbers, as for the coordinatewise maximal
functions of a simple `ℓ^∞`-valued function, whose `i`-th coordinate is a `1`-Lipschitz function
of the tuple of `i`-th coordinates of the finitely many values of the simple function.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {α V W ι : Type*} [MeasurableSpace α] [PseudoMetricSpace V] [NormedAddCommGroup W]

/-- A map `g : α → ℓ^∞(ι; W)` with strongly measurable coordinates is strongly measurable if, for
each `x`, the coordinates `g x i` depend uniformly continuously on a parameter `τ i` ranging over a
totally bounded set: for every `ε > 0` there is `δ > 0` such that `‖g x i - g x j‖ < ε` whenever
`dist (τ i) (τ j) < δ`. The modulus may depend on `x` but not on `i` and `j`. -/
theorem stronglyMeasurable_lp_infty_of_forall_dist_lt {g : α → lp (fun _ : ι ↦ W) ∞}
    (hg : ∀ i, StronglyMeasurable fun x ↦ g x i) {τ : ι → V} (hτ : TotallyBounded (range τ))
    (hunif : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ i j, dist (τ i) (τ j) < δ → dist (g x i) (g x j) < ε) :
    StronglyMeasurable g := by
  classical
  -- For each `n`, every index `i` is replaced by an index `c n i` from a finite set `J n` with
  -- `dist (τ i) (τ (c n i)) < 1 / (n + 1)`.
  have hnet : ∀ n : ℕ, ∃ J : Finset ι, ∃ c : ι → J,
      ∀ i, dist (τ i) (τ (c i)) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨t, hts, htf, hcov⟩ := finite_approx_of_totallyBounded hτ _ Nat.one_div_pos_of_nat
    have := htf.fintype
    choose k hk using fun y : t ↦ hts y.property
    choose y hy using fun i ↦ (by simpa using hcov (mem_range_self i) :
      ∃ y ∈ t, dist (τ i) y < 1 / ((n : ℝ) + 1))
    exact ⟨Finset.univ.image k, fun i ↦ ⟨k ⟨y i, (hy i).1⟩, Finset.mem_image_of_mem _
      (Finset.mem_univ _)⟩, fun i ↦ by simpa only [hk] using (hy i).2⟩
  choose J c hc using hnet
  -- The approximants: the `i`-th coordinate of `G n x` is `g x (c n i)`.
  let A : ∀ n, (J n → W) → lp (fun _ : ι ↦ W) ∞ := fun n y ↦
    ⟨fun i ↦ y (c n i), memℓp_infty_iff.2 ⟨‖y‖, by
      rintro _ ⟨i, rfl⟩
      exact norm_le_pi_norm y (c n i)⟩⟩
  have hA (n : ℕ) : LipschitzWith 1 (A n) := LipschitzWith.of_dist_le_mul fun y y' ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun i ↦ ?_
    simpa only [A, lp.coe_mk, FunLike.coe_sub, Pi.sub_apply] using norm_le_pi_norm (y - y') (c n i)
  have hG (n : ℕ) : StronglyMeasurable fun x ↦ A n fun j ↦ g x j := by
    have hm : StronglyMeasurable fun x (j : J n) ↦ (g x j : W) := by
      have : (fun x (j : J n) ↦ (g x j : W)) = fun x ↦ ∑ j : J n, Pi.single j (g x j : W) := by
        ext x j
        simp
      rw [this]
      exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        (continuous_single j).comp_stronglyMeasurable (hg j)
    exact (hA n).continuous.comp_stronglyMeasurable hm
  refine stronglyMeasurable_of_tendsto atTop hG (tendsto_pi_nhds.2 fun x ↦ ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hxδ⟩ := hunif x (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le (half_pos hε).le fun i ↦ ?_).trans_lt (half_lt_self hε)
  have hni : dist (τ i) (τ (c n i)) < δ := (hc n i).trans_le <| by
    refine (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans
      hN.le
  simpa only [A, lp.coe_mk, FunLike.coe_sub, Pi.sub_apply, dist_eq_norm, norm_sub_rev] using
    (hxδ _ _ hni).le

end TauCeti
