/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.MarkovChain.Harmonic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.MarkovChain.Lazy

/-!
# The Liouville property and merging of the laws of a Markov chain

Let `κ` be a Markov kernel. If the laws `κⁿ(x)` and `κⁿ(y)` of the chain started at two states
merge in total variation as `n → ∞`, then a bounded harmonic function `u` takes the same value at
`x` and `y`, because `u x = ∫ u dκⁿ(x)` for every `n`. So merging from all pairs of states gives
the Liouville property.

Conversely, suppose the space is countable, `κ` has the Liouville property, and the consecutive
laws `κⁿ(x)` and `κⁿ⁺¹(x)` merge for every `x`, as they do for a lazy chain. Then the laws from any
two states merge. To see this, take for each `n` a set `Aₙ` on which `κⁿ(x)` exceeds `κⁿ(y)` by half
their distance. Along a subsequence the functions `z ↦ κⁿ⁻ᵐ(z)(Aₙ)` converge at every state `z` and
for every `m`, and the limits form a bounded space–time harmonic family. Such a family does not
depend on the time `m`, and its common value is harmonic, hence constant; its values at `x` and `y`
differ by half the limit of the distances.

Some condition on consecutive laws is needed: the deterministic chain that exchanges two states has
the Liouville property, but its laws from the two states stay at maximal distance.

## Main results

* `ProbabilityTheory.Kernel.hasLiouvilleProperty_of_tendsto_tvDist`: merging from every pair of
  states gives the Liouville property.
* `ProbabilityTheory.Kernel.HasLiouvilleProperty.tendsto_tvDist_pow_apply`: the converse on a
  countable space, when consecutive laws merge.
* `ProbabilityTheory.Kernel.hasLiouvilleProperty_iff_tendsto_tvDist_of_lazy`: a lazy chain on a
  countable space has the Liouville property exactly when its laws from any two states merge.

## References

* Y. Derriennic, Lois « zéro ou deux » pour les processus de Markov, applications aux marches
  aléatoires, *Ann. Inst. H. Poincaré Sect. B* 12 (1976), 111–129.
* V. A. Kaimanovich and A. M. Vershik, Random walks on discrete groups: boundary and entropy,
  *Ann. Probab.* 11 (1983), 457–490.
-/

public section

open MeasureTheory Filter Topology Set

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} [IsMarkovKernel κ]

/-- **Merging laws give the Liouville property.** If the laws after `n` steps from any two states
merge in total variation as `n → ∞`, then every bounded measurable harmonic function is constant. -/
theorem hasLiouvilleProperty_of_tendsto_tvDist
    (h : ∀ x y, Tendsto (fun n => tvDist ((κ ^ n) x) ((κ ^ n) y)) atTop (𝓝 0)) :
    κ.HasLiouvilleProperty := by
  refine hasLiouvilleProperty_iff.2 fun u hum ⟨C, hC⟩ hu x y => ?_
  have hint (n : ℕ) (z : α) : Integrable u ((κ ^ n) z) :=
    .of_bound hum.aestronglyMeasurable C (.of_forall hC)
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto'
    (by simpa using (h x y).const_mul C) fun n => ?_))
  rw [← hu.integral_pow_apply hum (hint · x) n, ← hu.integral_pow_apply hum (hint · y) n,
    ← Real.norm_eq_abs]
  exact norm_integral_sub_integral_le_mul_tvDist hum.aestronglyMeasurable hum.aestronglyMeasurable
    (.of_forall hC) (.of_forall hC)

variable [Countable α] [MeasurableSingletonClass α]

/-- Along a subsequence of any sequence of times `N j → ∞` and sets `A j`, the probabilities
`(κ ^ (N j - m)) z (A j)` that the chain in state `z` at time `m` is in `A j` at time `N j` converge
for all `m` and `z`, and the limits form a space–time harmonic family. -/
private theorem exists_subseq_tendsto_measureReal_pow_apply {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (A : ℕ → Set α) :
    ∃ (φ : ℕ → ℕ) (Λ : ℕ → α → ℝ), (∀ m z, Λ m z ∈ Icc (0 : ℝ) 1) ∧
      (∀ m z, Tendsto (fun j => ((κ ^ (N (φ j) - m)) z).real (A (φ j))) atTop (𝓝 (Λ m z))) ∧
      ∀ m z, Λ m z = ∫ w, Λ (m + 1) w ∂κ z := by
  set g : ℕ → ℕ × α → ℝ := fun j p => ((κ ^ (N j - p.1)) p.2).real (A j)
  have hg (j : ℕ) (p : ℕ × α) : g j p ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨Λ, hΛ, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : ℕ × α => isCompact_Icc (a := (0 : ℝ))
    (b := 1)).tendsto_subseq (x := g) fun j p _ => hg j p
  rw [tendsto_pi_nhds] at hlim
  refine ⟨φ, fun m z => Λ (m, z), fun m z => hΛ _ (mem_univ _), fun m z => hlim (m, z),
    fun m z => tendsto_nhds_unique (hlim (m, z)) ?_⟩
  -- Pass to the limit in `κⁿ⁻ᵐ(z)(A) = ∫ κⁿ⁻ᵐ⁻¹(w)(A) dκ(z)(w)`, by dominated convergence.
  have hdom : Tendsto (fun j => ∫ w, g (φ j) (m + 1, w) ∂κ z) atTop
      (𝓝 (∫ w, Λ (m + 1, w) ∂κ z)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (measurable_of_countable _).aestronglyMeasurable) (integrable_const 1)
      (fun j => .of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg _ _).1]; exact (hg _ _).2)
      (.of_forall fun w => hlim (m + 1, w))
  refine hdom.congr' ?_
  filter_upwards [(hN.comp hφ.tendsto_atTop).eventually_gt_atTop m] with j hj
  have hAm : MeasurableSet (A (φ j)) := (Set.to_countable _).measurableSet
  have hsub : N (φ j) - m = N (φ j) - (m + 1) + 1 := by simp only [Function.comp_apply] at hj; omega
  simp only [Function.comp_apply, g, hsub, measureReal_def, pow_succ, Kernel.mul_def]
  rw [Kernel.comp_apply' _ _ _ hAm, integral_toReal
    (Kernel.measurable_coe _ hAm).aemeasurable (.of_forall fun w => measure_lt_top _ _)]

/-- **The Liouville property makes the laws from different states merge.** On a countable space,
if `κ` has the Liouville property and its laws after `m` and `m + 1` steps merge in total variation
from every start, then the laws after `n` steps from any two states merge in total variation. -/
theorem HasLiouvilleProperty.tendsto_tvDist_pow_apply (hL : κ.HasLiouvilleProperty)
    (hκ : ∀ y, Tendsto (fun m => tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y)) atTop (𝓝 0)) (x y : α) :
    Tendsto (fun n => tvDist ((κ ^ n) x) ((κ ^ n) y)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun N hN => ?_
  -- `A j` is a set on which the law from `x` exceeds the law from `y` by half their distance.
  have hA (j : ℕ) : ∃ A : Set α,
      tvDist ((κ ^ N j) x) ((κ ^ N j) y) =
        2 * (((κ ^ N j) x).real A - ((κ ^ N j) y).real A) := by
    obtain ⟨s, hs⟩ := exists_isHahnDecomposition ((κ ^ N j) y) ((κ ^ N j) x)
    refine ⟨s, ?_⟩
    rw [tvDist_comm, hs.tvDist_eq, probReal_compl_eq_one_sub hs.measurableSet,
      probReal_compl_eq_one_sub hs.measurableSet]
    ring
  choose A hA using hA
  obtain ⟨φ, Λ, hΛ, hlim, hharm⟩ := exists_subseq_tendsto_measureReal_pow_apply (κ := κ) hN A
  have hΛm (m : ℕ) : Measurable (Λ m) := measurable_of_countable _
  have hΛb (m : ℕ) (z : α) : |Λ m z| ≤ 1 := by
    rw [abs_of_nonneg (hΛ m z).1]; exact (hΛ m z).2
  -- The limiting family is constant in time and in space.
  have hconst : Λ 0 x = Λ 0 y := hasLiouvilleProperty_iff.1 hL (Λ 0) (hΛm 0) ⟨1, hΛb 0⟩
    (isHarmonic_iff.2 (eq_integral_of_tendsto_tvDist_of_eq_integral_succ hκ hΛm hΛb hharm)) x y
  refine ⟨φ, ?_⟩
  have h := ((hlim 0 x).sub (hlim 0 y)).const_mul 2
  simp only [hconst, sub_self, mul_zero, Nat.sub_zero] at h
  exact h.congr fun j => (hA (φ j)).symm

/-- **The Liouville property of a lazy chain.** On a countable space, a Markov kernel holding every
state with probability at least `1 / 2` has the Liouville property exactly when the laws after `n`
steps from any two states merge in total variation. -/
theorem hasLiouvilleProperty_iff_tendsto_tvDist_of_lazy (hκ : ∀ x, 2⁻¹ ≤ κ x {x}) :
    κ.HasLiouvilleProperty ↔
      ∀ x y, Tendsto (fun n => tvDist ((κ ^ n) x) ((κ ^ n) y)) atTop (𝓝 0) :=
  ⟨fun h => h.tendsto_tvDist_pow_apply (tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy hκ),
    hasLiouvilleProperty_of_tendsto_tvDist⟩

end ProbabilityTheory.Kernel
