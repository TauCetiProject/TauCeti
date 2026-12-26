/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Analysis.QuadraticSums.Cadlag
import TauCeti.Topology.EMetricSpace.BoundedVariation.Jumps
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.Interval.Subdivision

/-!
# Covariation sums of càdlàg paths

Let `f, g : ℝ≥0 → ℝ` be càdlàg, with `f` of bounded variation on `[s, t]`. Along grids from `s` to
`t` whose mesh tends to zero, the sums `∑ᵢ (f(tᵢ₊₁) - f(tᵢ)) (g(tᵢ₊₁) - g(tᵢ))` of products of
increments converge to `∑_{u ∈ (s, t]} Δf(u) Δg(u)`, the sum of the products of the jumps
`Δf(u) = f u - f(u-)` and `Δg(u) = g u - g(u-)`. The products of the jumps are absolutely summable,
since the jumps of `f` are. In particular the limit is `0` when `f` and `g` have no common jump in
`(s, t]`; for continuous paths compare
`UniformContinuousOn.tendsto_sum_sub_mul_sub_of_boundedVariationOn`.

This pathwise identity shows that a finite-variation càdlàg path and a càdlàg path without common
jumps have vanishing discrete covariation, as in the proof that the jumps of a Lévy process in a
set bounded away from `0` split off independently of the rest of the process.

* `BoundedVariationOn.summable_abs_sub_leftLim_mul_sub_leftLim`: the products of the jumps are
  absolutely summable.
* `BoundedVariationOn.tendsto_sum_sub_mul_sub_of_isCadlag`: convergence along any family of monotone
  grids from `s` to `t` whose mesh tends to zero.
* `BoundedVariationOn.tendsto_sum_mul_grid`: convergence along the uniform grids
  `s + k (t - s) / (n + 1)`, `k ≤ n + 1`.

## Implementation notes

The convergence is the case of real paths on `ℝ≥0`, with the multiplication as bilinear map, of
`IsCadlag.tendsto_sum_apply_sub_of_boundedVariationOn`, which holds for a general time set and for
grids which become fine without reference to a distance. As `ℝ≥0` is densely ordered, the left
values used there are the left limits.

## References

* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités,
  Lecture Notes in Mathematics 307, Springer, 1973, Chapitre I, translated by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 2.1.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace BoundedVariationOn

variable {f g : ℝ≥0 → ℝ} {s t : ℝ≥0}

/-- If `f` has bounded variation on `[s, t]` and `g` is càdlàg, the products of the jumps of `f` and
`g` at the times of `(s, t]` are absolutely summable. -/
theorem summable_abs_sub_leftLim_mul_sub_leftLim (hfv : BoundedVariationOn f (Icc s t))
    (hg : IsCadlag g) :
    Summable fun x : Ioc s t ↦ |(f x - f.leftLim x) * (g x - g.leftLim x)| := by
  obtain ⟨C, hC⟩ := hg.exists_forall_dist_leftLim_le t
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
    (hfv.summable_dist_leftLim.mul_right C)
  rw [abs_mul, Real.dist_eq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_sub_comm, ← Real.dist_eq]
  exact hC x x.property.2

/-- **Covariation of càdlàg paths along grids.** Let `f` and `g` be càdlàg with `f` of bounded
variation on `[s, t]`. Along any family of monotone grids `u k 0 = s ≤ ⋯ ≤ u k (n k) = t` whose
mesh tends to zero, the sums of the products of the increments of `f` and `g` converge to the sum
of the products of their jumps over `(s, t]`. -/
theorem tendsto_sum_sub_mul_sub_of_isCadlag (hfv : BoundedVariationOn f (Icc s t))
    (hf : IsCadlag f) (hg : IsCadlag g) {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {u : ι → ℕ → ℝ≥0} {mesh : ι → ℝ} (hu : ∀ k, MonotoneOn (u k) (Iic (n k)))
    (hs : ∀ k, u k 0 = s) (ht : ∀ k, u k (n k) = t)
    (hmesh : ∀ k i, i < n k → dist (u k (i + 1)) (u k i) ≤ mesh k)
    (hlim : Tendsto mesh l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
        (f (u k (i + 1)) - f (u k i)) * (g (u k (i + 1)) - g (u k i))) l
      (𝓝 (∑' x : Ioc s t, (f x - f.leftLim x) * (g x - g.leftLim x))) := by
  have hleft {h : ℝ≥0 → ℝ} (hh : IsCadlag h) (x : ℝ≥0) :
      Tendsto (fun y : Iio x ↦ h y) atTop (𝓝 (h.leftLim x)) :=
    (tendsto_comp_coe_Iio_atTop (Order.IsSuccPrelimit.of_dense x)).2 (hh.tendsto_nhdsLT_leftLim x)
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using
    hg.tendsto_sum_apply_sub_of_boundedVariationOn (fun x _ ↦ hleft hg x) hf
      (fun x _ ↦ hleft hf x) hfv hu hs ht
      (fun _ _ hc hcd hd ↦ TauCeti.eventually_exists_mem_Ico_of_dist_le hu hs ht
        (fun k i hi ↦ (dist_comm _ _).trans_le (hmesh k i hi)) hlim hc hcd hd)
      (ContinuousLinearMap.mul ℝ ℝ).flip

/-- **Covariation of càdlàg paths along uniform grids.** Let `f` and `g` be càdlàg with `f` of
bounded variation on `[s, t]`. With `tₖ = s + k (t - s) / (n + 1)`, the sums
`∑_{k ≤ n} (f(tₖ₊₁) - f(tₖ)) (g(tₖ₊₁) - g(tₖ))` converge to `∑_{u ∈ (s, t]} Δf(u) Δg(u)` as
`n → ∞`. -/
theorem tendsto_sum_mul_grid (hfv : BoundedVariationOn f (Icc s t)) (hf : IsCadlag f)
    (hg : IsCadlag g) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) - f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
          (g (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
            g (s + ((k : ℝ≥0) / (n + 1)) * (t - s))))
      atTop (𝓝 (∑' u : Ioc s t, (f u - f.leftLim u) * (g u - g.leftLim u))) := by
  rcases lt_or_ge t s with hts | hst
  · -- For `t < s` every grid point is `s` and `(s, t]` is empty.
    have : IsEmpty (Ioc s t) := ⟨fun x ↦ (x.property.1.trans_le x.property.2).not_gt hts⟩
    simp [tsub_eq_zero_of_le hts.le]
  set grid : ℕ → ℕ → ℝ≥0 := fun n k ↦ s + ((k : ℝ≥0) / (n + 1)) * (t - s)
  have hgrid (n k : ℕ) : grid n (k + 1) = s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s) := by
    simp [grid]
  have hdist (n k : ℕ) : dist (grid n (k + 1)) (grid n k) = ((t - s : ℝ≥0) : ℝ) / (n + 1) := by
    rw [NNReal.dist_eq]
    simp only [grid, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    rw [show ∀ a b c d : ℝ, a + b * c - (a + d * c) = (b - d) * c by intros; ring,
      show ((k : ℝ) + 1) / (n + 1) - k / (n + 1) = 1 / (n + 1) by field_simp; ring,
      abs_of_nonneg (by positivity)]
    ring
  have hmono (n : ℕ) : MonotoneOn (grid n) (Iic (n + 1)) := fun i _ j _ hij ↦ by
    simp only [grid]
    gcongr
  have hlim : Tendsto (fun n : ℕ ↦ ((t - s : ℝ≥0) : ℝ) / (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((t - s : ℝ≥0) : ℝ)
  have h := hfv.tendsto_sum_sub_mul_sub_of_isCadlag hf hg (n := fun n ↦ n + 1) (u := grid)
    hmono (fun n ↦ by simp [grid]) (fun n ↦ by
      simp only [grid, Nat.cast_add, Nat.cast_one]
      rw [div_self (by positivity), one_mul, add_tsub_cancel_of_le hst])
    (fun n k _ ↦ (hdist n k).le) hlim
  simpa only [hgrid] using h

end BoundedVariationOn
