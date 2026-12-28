/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.ReducedTree
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Thinning
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Combinatorics.Tree.Plane.LocalTopology
import TauCeti.Probability.GaltonWatson.BranchingProperty
import TauCeti.Probability.GaltonWatson.GenerationSize

/-!
# Children with an infinite line of descent in a Bienaymé–Galton–Watson tree

Let `T` be the Bienaymé–Galton–Watson (BGW) tree of offspring law `ν`, with generating function `f`
and extinction probability `q`. Let `L` be the number of children of the root and `L*` the number of
those with infinitely many descendants, which is the root degree of the reduced tree of `T`. This
file computes the joint law of `L - L*` and `L*` through its generating function,
`E[s ^ (L - L*) t ^ L*] = f (q s + (1 - q) t)`, and deduces that `L*` has the law of the binomial
thinning of `ν` with parameter `1 - q`: each child of the root survives independently with
probability `1 - q`.

No assumption is made on `ν`: its mean may be infinite, and `q` may be `0` or `1`.

## Main statements

* `MeasureTheory.Measure.integral_reducedTree_rootDegree`: the joint generating function of `L - L*`
  and `L*` (Lyons–Peres, Proposition 5.28 (iii)).
* `MeasureTheory.Measure.map_rootDegree_reducedTree_bgwLaw`: `L*` has the thinned law with
  parameter `1 - q`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 5.28 (iii).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability TauCeti.LocallyFiniteTree
open scoped unitInterval

namespace MeasureTheory.Measure

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

open Classical in
/-- The product over the children of the root of the weight `s` for a finite subtree and `t` for an
infinite one. -/
private theorem prod_child_ite_isFinite (T : LocallyFiniteTree) (s t : ℝ) :
    ∏ j ∈ Finset.Icc 1 T.rootDegree, (if (T.child j).IsFinite then s else t) =
      s ^ (T.rootDegree - T.reducedTree.rootDegree) * t ^ T.reducedTree.rootDegree := by
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 T.rootDegree)
    fun j ↦ (T.child j).IsFinite
  rw [← rootDegree_reducedTree, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← rootDegree_reducedTree,
    Nat.eq_sub_of_add_eq hcard]

/-- **Children with an infinite line of descent** (Lyons–Peres, Proposition 5.28 (iii)). In the BGW
tree of offspring law `ν`, let `L` be the number of children of the root and `L*` the number of
those with infinitely many descendants. For `|s|, |t| ≤ 1`,
`E[s ^ (L - L*) t ^ L*] = f (q s + (1 - q) t)`, where `f` is the generating function of `ν` and `q`
its extinction probability. -/
theorem integral_reducedTree_rootDegree {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    ∫ T, s ^ (T.rootDegree - T.reducedTree.rootDegree) * t ^ T.reducedTree.rootDegree
        ∂bgwLaw ν =
      pgf id ν (ν.extinctionProb * s + (1 - ν.extinctionProb) * t) := by
  classical
  set g : LocallyFiniteTree → ℝ := fun T ↦ if T.IsFinite then s else t
  have hF := measurableSet_setOf_isFinite
  have hg : Measurable g := measurable_const.ite hF measurable_const
  have hg1 (T : LocallyFiniteTree) : ‖g T‖ ≤ 1 := by
    simp only [g]
    split_ifs <;> assumption
  have hgint : ∫ T, g T ∂bgwLaw ν = ν.extinctionProb * s + (1 - ν.extinctionProb) * t := by
    have h := integral_add_compl hF (Integrable.of_bound hg.aestronglyMeasurable 1
      (ae_of_all (bgwLaw ν) hg1))
    have hFs : Set.EqOn g (fun _ ↦ s) {T | T.IsFinite} := fun T (hT : T.IsFinite) ↦ by simp [g, hT]
    have hFt : Set.EqOn g (fun _ ↦ t) {T | T.IsFinite}ᶜ :=
      fun T (hT : ¬T.IsFinite) ↦ by simp [g, hT]
    rw [← h, setIntegral_congr_fun hF hFs, setIntegral_congr_fun hF.compl hFt, setIntegral_const,
      setIntegral_const, probReal_compl_eq_one_sub hF, bgwLaw_isFinite, smul_eq_mul, smul_eq_mul]
  have habs : |∫ T, g T ∂bgwLaw ν| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all (bgwLaw ν) hg1)
  simp_rw [← prod_child_ite_isFinite]
  rw [← hgint, pgf_eq_tsum ν habs]
  exact (isBGW_bgwLaw ν).integral_prod_child hg hg1

/-- In the BGW tree of offspring law `ν`, the number of children of the root with infinitely many
descendants has the law of the binomial thinning of `ν` with parameter `1 - q`, where `q` is the
extinction probability of `ν`. -/
theorem map_rootDegree_reducedTree_bgwLaw :
    (bgwLaw ν).map (fun T ↦ T.reducedTree.rootDegree) =
      thinLaw (σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩) ν := by
  have hmeas : Measurable fun T : LocallyFiniteTree ↦ T.reducedTree.rootDegree := by fun_prop
  refine measure_eq_of_pgf_eqOn fun t ht ↦ ?_
  have ht : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
  rw [pgf_map hmeas.aemeasurable, pgf_thinLaw _ _ ht, pgf_def]
  simpa using integral_reducedTree_rootDegree ν (s := 1) (by simp) ht

end MeasureTheory.Measure
