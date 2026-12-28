/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.GenerationSize
public import TauCeti.Probability.GaltonWatson.ReducedTree

/-!
# Examples: children with an infinite line of descent

Worked values for the number `L*` of children of the root of the Bienaymé–Galton–Watson (BGW) tree
that have infinitely many descendants.

* `ν = ¼ δ₀ + ¼ δ₁ + ½ δ₂`, of extinction probability `½`: all the children of the root have
  infinitely many descendants with probability `½`, and `L*` takes the values `0`, `1` and `2` with
  probabilities `½`, `⅜` and `⅛`.
* Extinction probability `1`: `L* = 0` almost surely, and the joint generating function is that of
  `ν` in the first variable.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 5.28.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability TauCeti.LocallyFiniteTree
open scoped ENNReal unitInterval

namespace TauCeti.Examples.GaltonWatsonReducedTree

open GaltonWatsonGenerationSize

/-- For `¼ δ₀ + ¼ δ₁ + ½ δ₂`, all the children of the root have infinitely many descendants with
probability `½`. -/
example : (bgwLaw offspringLaw).real
    {T : LocallyFiniteTree | T.reducedTree.rootDegree = T.rootDegree} = 1 / 2 := by
  have h := integral_reducedTree_rootDegree offspringLaw (s := 0) (t := 1) (by simp) (by simp)
  have hset : MeasurableSet
      {T : LocallyFiniteTree | T.reducedTree.rootDegree = T.rootDegree} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hind : (fun T : LocallyFiniteTree ↦ (0 : ℝ) ^ (T.rootDegree - T.reducedTree.rootDegree) *
      1 ^ T.reducedTree.rootDegree) =
      {T : LocallyFiniteTree | T.reducedTree.rootDegree = T.rootDegree}.indicator 1 := by
    funext T
    have hle := rootDegree_reducedTree_le (T := T)
    by_cases hT : T.reducedTree.rootDegree = T.rootDegree
    · simp [hT]
    · simp [hT, zero_pow (Nat.sub_ne_zero_of_lt (hle.lt_of_ne hT))]
  rw [hind, integral_indicator_one hset, extinctionProb_offspringLaw, pgf_offspringLaw] at h
  rw [h]
  norm_num

/-- For `¼ δ₀ + ¼ δ₁ + ½ δ₂`, the number of children of the root with infinitely many descendants
is `0`, `1` and `2` with probabilities `½`, `⅜` and `⅛`. -/
example :
    (bgwLaw offspringLaw).real {T : LocallyFiniteTree | T.reducedTree.rootDegree = 0} = 1 / 2 ∧
    (bgwLaw offspringLaw).real {T : LocallyFiniteTree | T.reducedTree.rootDegree = 1} = 3 / 8 ∧
    (bgwLaw offspringLaw).real {T : LocallyFiniteTree | T.reducedTree.rootDegree = 2} = 1 / 8 := by
  have hmeas : Measurable fun T : LocallyFiniteTree ↦ T.reducedTree.rootDegree := by fun_prop
  have h (k : ℕ) : (bgwLaw offspringLaw).real
      {T : LocallyFiniteTree | T.reducedTree.rootDegree = k} =
      4⁻¹ * (binomial 0 (σ ⟨offspringLaw.extinctionProb, extinctionProb_nonneg,
          extinctionProb_le_one⟩)).real {k} +
        4⁻¹ * (binomial 1 (σ ⟨offspringLaw.extinctionProb, extinctionProb_nonneg,
          extinctionProb_le_one⟩)).real {k} +
        2⁻¹ * (binomial 2 (σ ⟨offspringLaw.extinctionProb, extinctionProb_nonneg,
          extinctionProb_le_one⟩)).real {k} := by
    have hk := congrArg (fun μ : Measure ℕ ↦ μ.real {k})
      (map_rootDegree_reducedTree_bgwLaw offspringLaw)
    simp only [map_measureReal_apply hmeas (measurableSet_singleton k)] at hk
    refine hk.trans ?_
    generalize σ ⟨offspringLaw.extinctionProb, _⟩ = p
    have hfin {c : ℝ≥0∞} (hc : c ≠ ∞) (n : ℕ) : (c • binomial n p) {k} ≠ ∞ :=
      ENNReal.mul_ne_top hc (measure_ne_top _ _)
    have h4 : (4 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
    rw [offspringLaw_def, thinLaw_add, thinLaw_add, thinLaw_smul, thinLaw_smul, thinLaw_smul,
      thinLaw_dirac, thinLaw_dirac, thinLaw_dirac,
      measureReal_add_apply (ENNReal.add_ne_top.2 ⟨hfin h4 0, hfin h4 1⟩) (hfin (by simp) 2),
      measureReal_add_apply (hfin h4 0) (hfin h4 1)]
    simp
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [h]
    simp only [binomial_real_singleton, unitInterval.coe_symm_eq, extinctionProb_offspringLaw]
    norm_num [Nat.choose]

/-- If the extinction probability is `1`, almost surely no child of the root has infinitely many
descendants. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (hq : ν.extinctionProb = 1) :
    ∀ᵐ T ∂bgwLaw ν, T.reducedTree.rootDegree = 0 := by
  simpa only [rootDegree_reducedTree_eq_zero_iff] using
    (ae_isFinite_bgwLaw_iff ν).2 (extinctionProb_eq_one_iff.1 hq)

/-- If the extinction probability is `1`, the joint generating function does not depend on its
second variable. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (hq : ν.extinctionProb = 1) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    ∫ T, s ^ (T.rootDegree - T.reducedTree.rootDegree) * t ^ T.reducedTree.rootDegree
        ∂bgwLaw ν = pgf id ν s := by
  simp [integral_reducedTree_rootDegree ν hs ht, hq]

end TauCeti.Examples.GaltonWatsonReducedTree
