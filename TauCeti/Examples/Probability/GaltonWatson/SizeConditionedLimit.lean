/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Combinatorics.Tree.Plane.WeakConvergence
public import TauCeti.Probability.GaltonWatson.SizeConditionedLimit
import TauCeti.Examples.Probability.GaltonWatson.ConditionedOffspring
import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree
import TauCeti.Examples.Probability.GaltonWatson.TiltedLaw
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: local limits of size-conditioned trees

Worked cases of `MeasureTheory.Measure.tendsto_integral_sizeConditionedLaw`, the convergence in
distribution of the critical Bienaymé–Galton–Watson (BGW) tree conditioned to have `n` vertices to
Kesten's tree, and of its hypotheses, and of
`MeasureTheory.Measure.tendsto_integral_cond_le_vertexCount`, for the tree conditioned to have at
least `n` vertices.

* The uniform plane tree with `n` vertices converges to Kesten's tree of the geometric law of
  parameter `½`. Its root has `k` children with probability tending to `k 2 ^ (-k-1)`.
* The uniform full binary tree, with offspring law `½ δ₀ + ½ δ₂` of span `2`: the limit is along the
  odd sizes. Conditioned to have at least `n` vertices, the tree converges along all `n`.
* A critical law with `ν {k}` proportional to `k ^ (-5/2)` for `k ≥ 2`: its variance is infinite,
  and the theorem applies to it, for the tree with `n` vertices or at least `n` vertices.
* Poisson offspring of any mean `r > 0`: the conditioned trees converge to Kesten's tree of the
  Poisson law of mean `1`. For `r ≠ 1` this is not Kesten's tree of the Poisson law of mean `r`, so
  the mean of the offspring law has to be `1` in the theorem.
* The point mass at `1`: the law conditioned to have exactly `n` vertices is zero for every `n`,
  while Kesten's tree is the ray, so this law has to be excluded. Conditioned to have at least `n`
  vertices, the tree is the ray, and the convergence holds.
* The law `½ δ₀ + ½ δ₁`, of mean `½`: the tree conditioned to have `n` vertices is the path, which
  converges to the ray. This law has no critical tilt, so the theorem on simply generated trees does
  not apply to it.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Example 9.1, p. 26, and Theorem 7.1, p. 20.
* I. Kortchemski, *random-trees-lean* v1.0.1: an earlier Lean formalization of the convergence of
  the truncations for Poisson offspring of mean `1`
  (`BGW.Spine.tendsto_cond_sizeEvent_truncate_poisson_one`).
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.PlaneTree
  TauCeti.LocallyFiniteTree
open unitInterval (half)
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace TauCeti.Examples.GaltonWatsonSizeConditionedLimit

open ConditionedOffspring GaltonWatsonConditionedTree LocalConvergence

/-! ### Uniform plane trees -/

-- The uniform plane tree with `n` vertices converges to Kesten's tree of the geometric law of
-- parameter `½`, which is the critical tilt of the constant weights.
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite ∂simplyGeneratedLaw (fun _ ↦ 1) (j + 1)) atTop
      (𝓝 (∫ T, g T ∂kestenLaw (geometricMeasure half))) := by
  have htilt := Probability.tiltedLaw_one_eq_geometricMeasure unitInterval.half_ne_zero
  have h := Probability.tendsto_integral_simplyGeneratedLaw (w := fun _ ↦ 1)
    (τ := ENNReal.ofReal (1 - half)) (by rw [htilt, offspringMean_geometricMeasure_half])
    (by
      rw [htilt]
      exact Probability.geometricMeasure_singleton_ne_one unitInterval.half_ne_zero
        unitInterval.half_ne_one 1) g
  simpa only [htilt, offspringSpan_geometricMeasure_half, one_mul] using h

-- Its root has `k` children with probability tending to `k 2 ^ (-k-1)`, the size-biased geometric
-- law. `CylinderFormula.tendsto_simplyGeneratedLaw_one_setOf_length_children_eq` proves this limit
-- from the exact probabilities.
example (k : ℕ) :
    Tendsto (fun j : ℕ ↦ (geometricMeasure half).sizeConditionedLaw (j + 1)
      {s | s.children.length = k}) atTop (𝓝 (k * 2⁻¹ ^ (k + 1))) := by
  simpa only [offspringSpan_geometricMeasure_half, one_mul,
    Probability.geometricMeasure_half_singleton] using
    tendsto_sizeConditionedLaw_length_children_eq _ offspringMean_geometricMeasure_half
      (Probability.geometricMeasure_singleton_ne_one unitInterval.half_ne_zero
        unitInterval.half_ne_one 1) k

/-! ### Uniform full binary trees -/

-- With offspring law `½ δ₀ + ½ δ₂`, of span `2`, the limit is along the odd sizes.
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite ∂binary.sizeConditionedLaw (2 * j + 1)) atTop
      (𝓝 (∫ T, g T ∂kestenLaw binary)) := by
  simpa only [offspringSpan_binary] using
    tendsto_integral_sizeConditionedLaw binary offspringMean_binary (by simp) g

-- Conditioned to have at least `n` vertices, the tree converges along all `n`, odd or even.
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ T, g T ∂(bgwLaw binary)[|{T : LocallyFiniteTree |
      (n : ℕ∞) ≤ T.vertexCount}]) atTop (𝓝 (∫ T, g T ∂kestenLaw binary)) :=
  tendsto_integral_cond_le_vertexCount binary offspringMean_binary g

/-! ### A critical law of infinite variance -/

-- The second moment of `heavyLaw` is infinite, by `ConditionedOffspring.lintegral_sq_heavyLaw`.
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite ∂heavyLaw.sizeConditionedLaw (j + 1)) atTop
      (𝓝 (∫ T, g T ∂kestenLaw heavyLaw)) := by
  simpa only [offspringSpan_heavyLaw, one_mul] using
    tendsto_integral_sizeConditionedLaw heavyLaw offspringMean_heavyLaw (by simp) g

example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ T, g T ∂(bgwLaw heavyLaw)[|{T : LocallyFiniteTree |
      (n : ℕ∞) ≤ T.vertexCount}]) atTop (𝓝 (∫ T, g T ∂kestenLaw heavyLaw)) :=
  tendsto_integral_cond_le_vertexCount heavyLaw offspringMean_heavyLaw g

/-! ### Poisson offspring, critical or not -/

/-- For every mean `r > 0`, the Poisson tree conditioned to have `n` vertices converges to Kesten's
tree of the critical Poisson law, whose mean is `1`. -/
theorem tendsto_integral_sizeConditionedLaw_poissonMeasure {r : ℝ≥0} (hr : r ≠ 0)
    (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite ∂(poissonMeasure r).sizeConditionedLaw (j + 1))
      atTop (𝓝 (∫ T, g T ∂kestenLaw (poissonMeasure 1))) := by
  have hspan : (poissonMeasure 1).offspringSpan = 1 :=
    Nat.dvd_one.1 (offspringSpan_dvd (by simp [poissonMeasure_singleton, Real.exp_pos]))
  simpa only [hspan, one_mul, Probability.sizeConditionedLaw_poissonMeasure hr,
    Probability.sizeConditionedLaw_poissonMeasure one_ne_zero] using
    tendsto_integral_sizeConditionedLaw (poissonMeasure 1)
      (by simp [offspringMean_def, Probability.lintegral_natCast_poissonMeasure])
      (by simp [poissonMeasure_singleton]) g

-- The mean has to be `1`: for `r ≠ 1` the conditioned trees do not converge to Kesten's tree of
-- the Poisson law of mean `r` itself, whose root has one plus a Poisson number of mean `r` of
-- children.
example {r : ℝ≥0} (hr : r ≠ 0) (hr1 : r ≠ 1) : ¬∀ g : LocallyFiniteTree →ᵇ ℝ,
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite ∂(poissonMeasure r).sizeConditionedLaw (j + 1))
      atTop (𝓝 (∫ T, g T ∂kestenLaw (poissonMeasure r))) := by
  intro h
  have hlaw : kestenLaw (poissonMeasure r) = kestenLaw (poissonMeasure 1) :=
    ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦
      tendsto_nhds_unique (h g) (tendsto_integral_sizeConditionedLaw_poissonMeasure hr g)
  have hroot := congrArg (fun μ ↦ μ.map rootDegree {1}) hlaw
  have hpre : Nat.succ ⁻¹' {1} = {0} := by ext; simp
  simp only [map_rootDegree_kestenLaw, Probability.weighted_poissonMeasure, hr, one_ne_zero,
    ite_false, map_apply Measurable.of_discrete (measurableSet_singleton 1), hpre] at hroot
  have hreal := congrArg ENNReal.toReal hroot
  simp only [← measureReal_def, Probability.poissonMeasure_real_singleton_zero, Real.exp_eq_exp,
    neg_inj, NNReal.coe_inj] at hreal
  exact hr1 hreal

/-! ### The point mass at `1` -/

-- For `ν = δ₁` the law conditioned to have `n` vertices is zero for every `n`, while Kesten's tree
-- is the ray, so the hypothesis `ν {1} ≠ 1` cannot be dropped.
example : ¬∀ g : LocallyFiniteTree →ᵇ ℝ,
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite ∂(dirac 1).sizeConditionedLaw
      ((dirac 1).offspringSpan * j + 1)) atTop (𝓝 (∫ T, g T ∂kestenLaw (dirac 1))) := by
  intro h
  simpa [sizeConditionedLaw_eq_zero_of_apply_singleton_zero_eq_zero] using h 1

-- Conditioned to have at least `n` vertices, the tree is the ray for every `n`, as is Kesten's
-- tree, so the theorem for this conditioning does not exclude `δ₁`.
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ T, g T ∂(bgwLaw (dirac 1))[|{T : LocallyFiniteTree |
      (n : ℕ∞) ≤ T.vertexCount}]) atTop (𝓝 (∫ T, g T ∂kestenLaw (dirac 1))) :=
  tendsto_integral_cond_le_vertexCount (dirac 1) (by simp) g

/-! ### Offspring numbers `0` and `1` -/

/-- With offspring law `½ δ₀ + ½ δ₁`, the tree conditioned to have `n + 1` vertices is the path. -/
theorem sizeConditionedLaw_bernoulliMeasure_half (n : ℕ) :
    (bernoulliMeasure (1 : ℕ) 0 half).sizeConditionedLaw (n + 1) = dirac (path n) := by
  have hcharge (k : ℕ) (hk : 2 ≤ k) : bernoulliMeasure (1 : ℕ) 0 half {k} = 0 := by
    simp [show 0 ≠ k by omega, show 1 ≠ k by omega]
  have : IsProbabilityMeasure ((bernoulliMeasure (1 : ℕ) 0 half).sizeConditionedLaw (n + 1)) := by
    rw [isProbabilityMeasure_sizeConditionedLaw_iff,
      bgwLaw_vertexCount_of_forall_two_le _ hcharge n.succ_pos]
    simp
  -- A tree of positive mass has `n + 1` vertices, each with at most one child, so it is the path.
  have hae : ∀ᵐ t ∂(bernoulliMeasure (1 : ℕ) 0 half).sizeConditionedLaw (n + 1), t = path n := by
    refine ae_iff_of_countable.2 fun t ht ↦ ?_
    rw [sizeConditionedLaw_singleton, ite_ne_right_iff, ENNReal.div_ne_zero, weight_def] at ht
    refine eq_path_of_forall_mem_degrees_le_one ht.1 fun k hk ↦ ?_
    by_contra! hk2
    exact ht.2.1 (List.prod_eq_zero (List.mem_map.2 ⟨k, hk, hcharge k hk2⟩))
  exact eq_dirac_of_measure_singleton_eq_one
    ((mem_ae_iff_prob_eq_one (measurableSet_singleton _)).1 hae)

-- This law is subcritical and has no critical tilt, but its conditioned trees converge to the ray.
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦
      ∫ t, g t.toLocallyFinite ∂(bernoulliMeasure (1 : ℕ) 0 half).sizeConditionedLaw (j + 1)) atTop
      (𝓝 (g (regular 1))) := by
  simp only [sizeConditionedLaw_bernoulliMeasure_half, integral_dirac]
  exact (g.continuous.tendsto _).comp tendsto_path

end TauCeti.Examples.GaltonWatsonSizeConditionedLimit
