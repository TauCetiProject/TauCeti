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
import TauCeti.Probability.GaltonWatson.CriticalPGF
import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Probability.GaltonWatson.Graft
import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.SpatialMarkov
import TauCeti.Probability.GaltonWatson.SubtreeIndependence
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
* A second proof of the theorem for offspring laws of finite variance, the one of Abraham–Delmas.
  Let `x` be a leaf of a finite tree `t`, and let `ℓ` be the number of vertices of `t` that do not
  extend `x`. By the grafting formula, the conditioned tree `T_n` agrees with `t` off the subtree at
  `x` with probability `P(T ∈ 𝕋(t, x)) P(|T| = n - ℓ) / P(|T| = n)`. When `P(T ∈ 𝕋(t, x)) ≠ 0`,
  the span `d` divides `ℓ`, and the asymptotics `P(|T| = n) ∼ c n^(-3/2)` send the ratio to `1`. A
  given finite tree has probability zero for large `n`, so the grafting criterion for convergence to
  Kesten's tree applies. This proof does not use the limit of conditioned offspring numbers.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Example 9.1, p. 26, and Theorem 7.1, p. 20.
* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their local
  limits*, arXiv:1506.05571v3: Theorem 3.7 (iii), p. 18, and its proof, p. 20, with the size
  functional of p. 23, and the grafting formula (23), p. 15, for the second proof.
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
  have htilt := TiltedLaw.tiltedLaw_one_eq_geometricMeasure unitInterval.half_ne_zero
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

/-! ### A second proof under a finite variance -/

/-- Let `ν` be a critical offspring law other than the point mass at `1`, of span `d` and with a
finite variance. Then `P(|T| = n) / P(|T| = n + d q) → 1` as `n → ∞` along `n ≡ 1` modulo `d`.
This is read off the asymptotics `P(|T| = n) ∼ d (2πσ²)^(-1/2) n^(-3/2)` of
`MeasureTheory.Measure.isEquivalent_bgwLaw_vertexCount`. Without the variance assumption the same
limit follows from `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount_ratio`, which rests on the
limit of conditioned offspring numbers; the proof below avoids that limit. -/
private theorem tendsto_bgwLaw_vertexCount_div_of_memLp (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν)
    (q : ℕ) :
    Tendsto (fun j : ℕ ↦
        bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)} /
          bgwLaw ν {T : LocallyFiniteTree |
            T.vertexCount = (ν.offspringSpan * (j + q) + 1 : ℕ)}) atTop (𝓝 1) := by
  have hE := isEquivalent_bgwLaw_vertexCount ν hcrit hν
  set d := ν.offspringSpan with hd_def
  set c := (d : ℝ) / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν])
  have hc : c ≠ 0 := by
    have hd := offspringSpan_pos_of_offspringMean_ne_zero (ν := ν) (by simp [hcrit])
    have hv := Probability.variance_pos_of_offspringMean_eq_one hcrit hν h1
    positivity
  have hq := tendsto_add_atTop_nat q
  -- The ratio of the equivalents is `((d j + 1) / (d (j + q) + 1)) ^ (-3/2)`, which tends to `1`.
  have hlin : Tendsto (fun j : ℕ ↦ ((d * j + 1 : ℕ) : ℝ) / ((d * (j + q) + 1 : ℕ) : ℝ)) atTop
      (𝓝 1) := by
    refine ((tendsto_natCast_div_add_atTop ((d * q : ℕ) : ℝ)).comp
      (tendsto_offspringSpan_mul_add_one (ν := ν) (by simp [hcrit]))).congr fun j ↦ ?_
    simp only [Function.comp_apply, hd_def]
    push_cast
    ring
  have hpow := hlin.rpow_const (p := -(3 / 2 : ℝ)) (.inl one_ne_zero)
  rw [Real.one_rpow] at hpow
  have hreal := (hE.div (hE.comp_tendsto hq)).symm.tendsto_nhds (hpow.congr fun j ↦ by
    simp only [Pi.div_apply, Function.comp_apply]
    rw [mul_div_mul_left _ _ hc, Real.div_rpow (by positivity) (by positivity)])
  -- Back to `ℝ≥0∞`: the probabilities are finite, and eventually positive.
  have hpos : ∀ᶠ j in atTop, bgwLaw ν {T : LocallyFiniteTree |
      T.vertexCount = (d * (j + q) + 1 : ℕ)} ≠ 0 :=
    hq.eventually (eventually_bgwLaw_vertexCount_ne_zero
      (apply_singleton_zero_ne_zero_of_offspringMean_le_one hcrit.le h1))
  have hlim := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_one] at hlim
  refine hlim.congr' (hpos.mono fun j hj ↦ ?_)
  simp only [Pi.div_apply, Function.comp_apply, measureReal_def]
  rw [← ENNReal.toReal_div, ENNReal.ofReal_toReal (ENNReal.div_ne_top (measure_ne_top _ _) hj)]

/-- Let `ν` be a critical offspring law other than the point mass at `1`, of span `d` and with a
finite variance, and let `x` be a vertex of the finite tree `t`. The probability that the BGW tree
conditioned to have `n` vertices agrees with `t` off the subtree at `x` tends to the same
probability without conditioning, as `n → ∞` along `n ≡ 1` modulo `d`. By the grafting formula it
is `P(T ∈ 𝕋(t, x)) P(|T| = n - ℓ) / P(|T| = n)`, with `ℓ` the number of vertices of `t` that do not
extend `x`, and the ratio tends to `1` when `d` divides `ℓ`; otherwise `P(T ∈ 𝕋(t, x)) = 0`. -/
private theorem tendsto_sizeConditionedLaw_range_graft_of_memLp (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) {t : PlaneTree Unit} {x : List ℕ}
    (hx : x ∈ t.vertices) :
    Tendsto (fun k : ℕ ↦ ν.sizeConditionedLaw (ν.offspringSpan * k + 1) (Set.range (t.graft x)))
      atTop (𝓝 (bgwLaw ν (t.toLocallyFinite.graftSet x))) := by
  set d := ν.offspringSpan
  rw [bgwLaw_graftSet, ← prod_map_degreesOffSubtree fun k ↦ ν {k}]
  set ℓ := (t.degreesOffSubtree x).length
  set p := ((t.degreesOffSubtree x).map fun k ↦ ν {k}).prod with hp_def
  by_cases hp : p = 0
  · -- Both the conditioned and the unconditioned probabilities vanish.
    rw [hp]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    obtain hn | hn := le_or_gt (d * k + 1) ℓ
    · exact (sizeConditionedLaw_range_graft_of_le ν hx hn).symm
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hn
      rw [hm, add_assoc, sizeConditionedLaw_range_graft_eq_bgwLaw_div ν hx, ← hp_def, hp,
        zero_mul, ENNReal.zero_div]
  -- The degrees off the subtree are charged by `ν`, so they and their sum `ℓ` are multiples of `d`.
  obtain ⟨q, hq⟩ : d ∣ ℓ := by
    rw [show ℓ = (t.degreesOffSubtree x).sum from (sum_degreesOffSubtree hx).symm]
    exact List.dvd_sum fun k hk ↦ offspringSpan_dvd fun h ↦
      hp (List.prod_eq_zero (List.mem_map.2 ⟨k, hk, h⟩))
  have hp_top : p ≠ ∞ := by
    rw [hp_def, prod_map_degreesOffSubtree, ← bgwLaw_graftSet]
    exact measure_ne_top _ _
  refine (tendsto_add_atTop_iff_nat q).1 ?_
  have hlim := ENNReal.Tendsto.const_mul
    (tendsto_bgwLaw_vertexCount_div_of_memLp ν hcrit h1 hν q) (.inr hp_top)
  rw [mul_one] at hlim
  refine hlim.congr fun i ↦ ?_
  have hsize : d * (i + q) + 1 = ℓ + (d * i + 1) := by rw [hq]; ring
  rw [hsize, sizeConditionedLaw_range_graft_eq_bgwLaw_div ν hx, ← hp_def, mul_div_assoc]

-- **The finite-variance route to the local limit** (Abraham–Delmas, Theorem 3.7 (iii), with the
-- size functional). Under a finite variance, the convergence of the size-conditioned trees to
-- Kesten's tree follows from the grafting criterion, the grafting formula and the asymptotics of
-- `P(|T| = n)`, without the limit of conditioned offspring numbers used by
-- `MeasureTheory.Measure.tendsto_integral_sizeConditionedLaw`.
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦
        ∫ t, g t.toLocallyFinite ∂ν.sizeConditionedLaw (ν.offspringSpan * j + 1)) atTop
      (𝓝 (∫ T, g T ∂kestenLaw ν)) := by
  set d := ν.offspringSpan
  have hmeas : Measurable (PlaneTree.toLocallyFinite : PlaneTree Unit → _) := measurable_from_top
  -- The conditioning events have positive probability from the size `d J + 1` on.
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_bgwLaw_vertexCount_ne_zero
    (apply_singleton_zero_ne_zero_of_offspringMean_le_one hcrit.le h1))
  have (j : ℕ) : IsProbabilityMeasure
      ((bgwLaw ν)[|{T : LocallyFiniteTree | T.vertexCount = (d * (j + J) + 1 : ℕ)}]) :=
    cond_isProbabilityMeasure (hJ _ (Nat.le_add_left J j))
  have hn : Tendsto (fun j ↦ d * (j + J) + 1) atTop atTop :=
    (tendsto_offspringSpan_mul_add_one (by simp [hcrit])).comp (tendsto_add_atTop_nat J)
  rw [← tendsto_add_atTop_iff_nat J]
  simp_rw [← integral_map hmeas.aemeasurable g.continuous.aestronglyMeasurable,
    map_toLocallyFinite_sizeConditionedLaw]
  refine (tendsto_integral_kestenLaw_iff_graftSet (by simp [hcrit]) hcrit.le _).2
    ⟨fun t ↦ ?_, fun t x hx _ ↦ ?_⟩ g
  · -- A given finite tree has fewer vertices than the conditioned tree, eventually.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually_gt_atTop t.size] with j hj
    have hdisj : {T : LocallyFiniteTree | T.vertexCount = (d * (j + J) + 1 : ℕ)} ∩
        {t.toLocallyFinite} = ∅ :=
      Set.inter_singleton_eq_empty.2 fun h ↦ hj.ne' (by
        rw [Set.mem_ofPred_eq, vertexCount_toLocallyFinite, Nat.cast_inj] at h
        exact h.symm)
    have hS : MeasurableSet {T : LocallyFiniteTree | T.vertexCount = (d * (j + J) + 1 : ℕ)} :=
      LocallyFiniteTree.measurable_vertexCount (measurableSet_singleton _)
    rw [cond_apply hS, hdisj, measure_empty, mul_zero]
  · rw [hcrit, one_pow, div_one]
    simp only [cond_vertexCount_bgwLaw_graftSet]
    exact (tendsto_add_atTop_iff_nat J).2
      (tendsto_sizeConditionedLaw_range_graft_of_memLp ν hcrit h1 hν hx)

end TauCeti.Examples.GaltonWatsonSizeConditionedLimit
