/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Order.LeftStep
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Operator.Bilinear.SmallArgument
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.Jumps
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.Cadlag.PartitionSum
import TauCeti.Topology.Order.FineGrid
import TauCeti.Topology.Order.GridCell

/-!
# Covariation sums of càdlàg paths

Let `f` and `g` be càdlàg paths in normed spaces, with `g` of bounded variation on `[a, b]`, and let
`B` be a continuous bilinear map with values in a complete space. Along grids in `[a, b]` which
become fine, the sums `∑ᵢ B (f(tᵢ₊₁) - f(tᵢ)) (g(tᵢ₊₁) - g(tᵢ))` converge to
`∑_{s ∈ (a, b]} B (Δf(s)) (Δg(s))`, where `Δf(s)` and `Δg(s)` are the jumps of the paths. This
series is absolutely summable by `BoundedVariationOn.summable_norm_apply_sub`. In particular the
limit is `0` when `f` and `g` have no common jump in `(a, b]`; for continuous paths compare
`UniformContinuousOn.tendsto_sum_sub_mul_sub_of_boundedVariationOn`.

The time set is any conditionally complete linear order. A jump is measured from the left value of
the path, which is its value at the predecessor if there is one and its left limit otherwise. For
real paths on `ℝ≥0` the left values are the left limits, the products of the jumps are
`(f u - f(u-)) (g u - g(u-))`, and grids from `a` to `b` become fine as soon as their mesh tends to
zero.

This pathwise identity shows that a finite-variation càdlàg path and a càdlàg path without common
jumps have vanishing discrete covariation, as in the proof that the jumps of a Lévy process in a
set bounded away from `0` split off independently of the rest of the process.

* `IsCadlag.tendsto_sum_apply_sub_of_boundedVariationOn`: convergence for a general time set and a
  bilinear map, along grids which become fine.
* `IsCadlag.tendsto_sum_leftStep_apply_sub_of_boundedVariationOn`: the same convergence on
  `[⊥, t]`, along finite sets of times which become fine and eventually contain `t`. Each increment
  is taken from the previous point of the finite set, or from `⊥` for its first point.
* `BoundedVariationOn.summable_abs_sub_leftLim_mul_sub_leftLim`: the products of the jumps of real
  paths on `ℝ≥0` are absolutely summable.
* `BoundedVariationOn.tendsto_sum_sub_mul_sub_of_isCadlag`: convergence for real paths on `ℝ≥0`,
  along any family of monotone grids from `s` to `t` whose mesh tends to zero.
* `BoundedVariationOn.tendsto_sum_mul_grid`: convergence along the uniform grids
  `s + k (t - s) / (n + 1)`, `k ≤ n + 1`.

## References

* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités,
  Lecture Notes in Mathematics 307, Springer, 1973, Chapitre I, translated by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 2.1.

## Provenance

The statements for a continuous bilinear map follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/ContinuousPart.lean` by Rémy Degenne, declaration
`IsCadlag.tendsto_sum_partitionIic_apply_sub`. They are given here for arbitrary grids and finite
sets, and the proofs are different.
-/

public section

open Filter Set
open scoped NNReal Topology

/-- **Covariation with a path of bounded variation.** Let `f` and `g` be càdlàg paths with left
values `f'` and `g'`, with `g` of bounded variation on `[a, b]`, and let `B` be a continuous
bilinear map. Along finer and finer grids in `[a, b]`, the sums of `B` over the increments of `f`
and `g` converge to the sum of `B` over their jumps in `(a, b]`. -/
theorem IsCadlag.tendsto_sum_apply_sub_of_boundedVariationOn {κ X 𝕜 E F G : Type*}
    [ConditionallyCompleteLinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    [CompleteSpace G] {f f' : X → E} {g g' : X → F} {a b : X} (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) (hg : IsCadlag g)
    (hg' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ g x) atTop (𝓝 (g' s)))
    (hgv : BoundedVariationOn g (Icc a b)) {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → X}
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ Icc a b)
    (hfine : ∀ s ∈ Icc a b, ∀ U ∈ 𝓝[Icc a b ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U)
    (B : E →L[𝕜] F →L[𝕜] G) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      B (f (u k (i + 1)) - f (u k i)) (g (u k (i + 1)) - g (u k i))) l
      (𝓝 (∑' s : Ioc a b, B (f s - f' s) (g s - g' s))) := by
  -- Apply the general theorem to the path `(f, g)`, with the increments of `g` as weight.
  have hfg := hf.prodMk hg
  have hwc : Continuous fun p : (E × F) × E × F ↦ dist p.1.2 p.2.2 := by fun_prop
  refine hfg.tendsto_sum_range_of_forall_norm_le_mul (g := fun s ↦ (f' s, g' s))
    (r := fun p : (E × F) × E × F ↦ B (p.2.1 - p.1.1) (p.2.2 - p.1.2))
    (w := fun p ↦ dist p.1.2 p.2.2) (fun s hs ↦ (hf' s hs).prodMk_nhds (hg' s hs))
    (B.continuous₂.comp (f := fun p : (E × F) × E × F ↦ (p.2.1 - p.1.1, p.2.2 - p.1.2))
      (by fun_prop)) hwc.lowerSemicontinuous (fun _ ↦ dist_nonneg) (fun ε hε ↦ ?_) hu huJ hfine
    (C := (eVariationOn g (Icc a b)).toReal) (.of_forall fun k ↦ ?_)
  · obtain ⟨δ, hδ, h⟩ := B.exists_forall_norm_apply_apply_le hε
    refine ⟨δ, hδ, fun x _ y _ hxy ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_comm x.1, dist_eq_norm] at hxy
    rw [dist_comm, dist_eq_norm]
    exact h _ hxy.1 _
  · simpa only [dist_comm] using hgv.sum_dist_le (hu k) (huJ k)

/-- **Covariation along finite sets of times.** Let `f` and `g` be càdlàg paths with left values
`f'` and `g'`, with `g` of bounded variation on `[⊥, t]`, and let `B` be a continuous bilinear map.
Let `D k` be finite sets of times in `[⊥, t]` which eventually contain `t` and a point of `[s, b)`,
for all `s ∈ (⊥, t)` and `b > s`, such as those of `TauCeti.exists_grids`. The sums over `d ∈ D k`
of `B` at the increments of `f` and `g` from the previous point `(D k).leftStep d` to `d` converge
to the sum of `B` over the jumps of `f` and `g` in `(⊥, t]`. -/
theorem IsCadlag.tendsto_sum_leftStep_apply_sub_of_boundedVariationOn {κ X 𝕜 E F G : Type*}
    [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X] [OrderTopology X]
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    [CompleteSpace G] {f f' : X → E} {g g' : X → F} {t : X} (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc ⊥ t, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) (hg : IsCadlag g)
    (hg' : ∀ s ∈ Ioc ⊥ t, Tendsto (fun x : Iio s ↦ g x) atTop (𝓝 (g' s)))
    (hgv : BoundedVariationOn g (Icc ⊥ t)) {l : Filter κ} {D : κ → Finset X}
    (hDt : ∀ k, ∀ d ∈ D k, d ≤ t) (ht : ∀ᶠ k in l, t ∈ D k)
    (hfine : ∀ s ∈ Ioo ⊥ t, ∀ b, s < b → ∀ᶠ k in l, ∃ d ∈ D k, d ∈ Ico s b)
    (B : E →L[𝕜] F →L[𝕜] G) :
    Tendsto (fun k ↦ ∑ d ∈ D k,
      B (f d - f ((D k).leftStep d)) (g d - g ((D k).leftStep d))) l
      (𝓝 (∑' s : Ioc ⊥ t, B (f s - f' s) (g s - g' s))) := by
  obtain ⟨N, u, hu, huJ, hufine, hsum⟩ :=
    TauCeti.exists_monotone_grid_sum_leftStep_eq (M := G) hDt ht hfine
  refine (hf.tendsto_sum_apply_sub_of_boundedVariationOn hf' hg hg' hgv
    (fun k ↦ (hu k).monotoneOn _) (fun k i _ ↦ huJ k i) hufine B).congr fun k ↦ ?_
  exact (hsum k (fun p q ↦ B (f q - f p) (g q - g p)) (by simp)).symm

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
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using
    hg.tendsto_sum_apply_sub_of_boundedVariationOn (fun x _ ↦ hg.tendsto_coe_Iio_atTop_leftLim x) hf
      (fun x _ ↦ hf.tendsto_coe_Iio_atTop_leftLim x) hfv hu
      (fun k _ hi ↦ (hu k).mem_Icc_of_map_zero_of_map_last (hs k) (ht k) hi)
      (fun _ hx _ hU ↦ TauCeti.eventually_exists_mem_of_dist_le hu hs ht
        (fun k i hi ↦ (dist_comm _ _).trans_le (hmesh k i hi)) hlim hx hU)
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
