/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Check: bounded sequences of `ℓ²`-valued Sobolev functions need not have convergent subsequences

Let `E` be a finite-dimensional real normed space with an additive Haar measure, and let
`eⱼ = lp.single 2 j 1` be the standard orthonormal vectors of `ℓ² = ℓ²(ℕ; ℝ)`. The constant
functions `uⱼ(x) = eⱼ` on `E`:

* are in `W^{1,p}_loc` with weak derivative `0`, as constants (`TauCeti.hasWeakFDerivOn_const`,
  `TauCeti.memW1pLoc_const`; see the examples at the end of this file), with the same `Lᵖ` norm on
  every set as the constant function `1` (`TauCeti.Examples.eLpNorm_ellTwoConst`), so they are
  bounded in every `W^{1,p}` norm;
* are pairwise at distance `√2` at every point, `‖eⱼ - eₖ‖ = √2` for `j ≠ k`
  (`lp.dist_single_one_eq_sqrt_two`);
* hence have no subsequence converging in `Lᵖ` on a set of positive measure, for `p ≠ 0`
  (`TauCeti.Examples.not_tendsto_eLpNorm_ellTwoConst_sub`), and no subsequence converging uniformly
  on a nonempty set (`TauCeti.Examples.not_tendstoUniformlyOn_ellTwoConst`). These two statements
  and the `Lᵖ` norms hold on every measure space.

So, for Banach-valued Sobolev functions, Morrey continuity gives no Rellich compactness theorem:
bounded subsets of an infinite-dimensional target are not relatively compact.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti.Examples

/-- The constant function on `E` with value the `j`-th standard vector of `ℓ²(ℕ; ℝ)`. -/
noncomputable abbrev ellTwoConst (E : Type*) (j : ℕ) : E → lp (fun _ : ℕ ↦ ℝ) 2 :=
  fun _ ↦ lp.single 2 j 1

/-- **No subsequence converges uniformly.** On a nonempty set, no subsequence of `x ↦ eⱼ`
converges uniformly to any function. -/
theorem not_tendstoUniformlyOn_ellTwoConst {X : Type*} {B : Set X} (hB : B.Nonempty) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (v : X → lp (fun _ : ℕ ↦ ℝ) 2) :
    ¬ TendstoUniformlyOn (fun i ↦ ellTwoConst X (φ i)) v atTop B := by
  intro h
  obtain ⟨x, hx⟩ := hB
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 h) (√2 / 2) (by positivity))
  have h1 := hN N le_rfl x hx
  have h2 := hN (N + 1) (by omega) x hx
  have h3 := dist_triangle_left (ellTwoConst X (φ N) x) (ellTwoConst X (φ (N + 1)) x) (v x)
  rw [lp.dist_single_one_eq_sqrt_two (hφ.injective.ne (by omega))] at h3
  linarith

variable {X : Type*} [MeasurableSpace X]

/-- The `Lᵖ` norm of `x ↦ eⱼ` on any set is that of the constant function `1`. -/
theorem eLpNorm_ellTwoConst (j : ℕ) (p : ℝ≥0∞) (ν : Measure X) :
    eLpNorm (ellTwoConst X j) p ν = eLpNorm (fun _ : X ↦ (1 : ℝ)) p ν :=
  eLpNorm_congr_norm_ae aestronglyMeasurable_const aestronglyMeasurable_const
    (ae_of_all _ fun _ ↦ by rw [lp.norm_single (by norm_num), norm_one])

/-- **No subsequence converges in `Lᵖ`.** For `p ≠ 0` and a set `B` of positive measure, no
subsequence of `x ↦ eⱼ` converges in `Lᵖ(B)` to any function. -/
theorem not_tendsto_eLpNorm_ellTwoConst_sub {ν : Measure X} {p : ℝ≥0∞} (hp : p ≠ 0) {B : Set X}
    (hB : ν B ≠ 0) (φ : ℕ → ℕ) (hφ : StrictMono φ) (v : X → lp (fun _ : ℕ ↦ ℝ) 2) :
    ¬ Tendsto (fun i ↦ eLpNorm (ellTwoConst X (φ i) - v) p (ν.restrict B)) atTop (𝓝 0) := by
  -- Two distinct terms differ by the constant `√2` in norm, whose `Lᵖ(B)` norm is nonzero.
  have hμB : ν.restrict B ≠ 0 := by rwa [Ne, Measure.restrict_eq_zero]
  have hc : 0 < eLpNorm (fun _ : X ↦ √2) p (ν.restrict B) := by
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have := ae_neBot.2 hμB
    obtain ⟨_, hx⟩ := ((eLpNorm_eq_zero_iff hp).1 h0).exists
    simp at hx
  refine TauCeti.MeasureTheory.not_tendsto_eLpNorm_sub_of_separated hc
    (Eventually.of_forall fun m ↦ (eventually_ne_atTop m).mono fun n hmn ↦ ?_) hφ
  refine (eLpNorm_congr_norm_ae aestronglyMeasurable_const
    (aestronglyMeasurable_const.sub aestronglyMeasurable_const) (ae_of_all _ fun _ ↦ ?_)).le
  change ‖√2‖ = ‖(lp.single 2 m 1 - lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℝ) 2)‖
  rw [← dist_eq_norm, lp.dist_single_one_eq_sqrt_two hmn.symm, Real.norm_of_nonneg (by positivity)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! `x ↦ eⱼ` has weak derivative `0` and is in `W^{1,p}_loc` on every open set. -/

example (j : ℕ) (Ω : Opens E) : HasWeakFDerivOn μ Ω (ellTwoConst E j) fun _ ↦ 0 :=
  hasWeakFDerivOn_const _

example (j : ℕ) (p : ℝ≥0∞) (Ω : Opens E) : MemW1pLoc p Ω (ellTwoConst E j) μ :=
  memW1pLoc_const _

end TauCeti.Examples
