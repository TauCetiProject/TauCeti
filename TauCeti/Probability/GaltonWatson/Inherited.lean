/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Combinatorics.Tree.Plane.LocalTopology
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.GaltonWatson.BranchingProperty
import TauCeti.Probability.GaltonWatson.GenerationSize

/-!
# Inherited properties of Bienaymé–Galton–Watson trees

A set `A` of locally finite plane trees is *inherited* (`Set.IsInherited`) when it contains every
finite tree and, with a tree, the subtrees at all the children of its root. Examples are the finite
trees themselves, and, for bond percolation with parameter `p > 0`, the trees in which the open
cluster of the root is almost surely finite.

The zero–one law for inherited properties says that such a property of the BGW tree has
probability either `q`, the extinction probability, or `1`: given survival, it holds with
probability `0` or `1`. This is how almost-sure statements on survival, such as the value of the
critical percolation parameter of the BGW tree, are derived from statements about expectations.

The proof is that of Lyons and Peres. Let `a` be the probability of `A`. Since `A` contains the
finite trees, `q ≤ a`; since `A` is inherited, the branching property gives `a ≤ f a`, where `f`
is the generating function of the offspring law; and strictly between its fixed points `q` and `1`
the graph of `f` lies below the diagonal. When every individual has exactly one child, the last
step fails, but then the tree is the ray almost surely, so `a` is `0` or `1`, and `q = 0`.

## Main definitions

* `Set.IsInherited A`: the set `A` of trees contains every finite tree and the subtrees at the
  children of the root of each of its elements.

## Main statements

* `MeasureTheory.Measure.bgwLaw_eq_extinctionProb_or_eq_one`: an inherited set has BGW
  probability `q` or `1` (Lyons–Peres, Proposition 5.6). No measurability is needed, the
  probability being the outer measure.
* `MeasureTheory.Measure.ae_eq_setOf_isFinite_or_ae_mem_of_isInherited`: an inherited set that is
  null-measurable for the BGW law is either almost surely the set of finite trees, or almost sure.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §5.1, Proposition 5.6.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

namespace Set

open TauCeti.LocallyFiniteTree

/-- A set `A` of locally finite plane trees is *inherited* when it contains every finite tree and,
with a tree, the subtrees at all the children of its root (Lyons–Peres, §5.1). -/
def IsInherited (A : Set LocallyFiniteTree) : Prop :=
  (∀ T : LocallyFiniteTree, T.IsFinite → T ∈ A) ∧
    ∀ T ∈ A, ∀ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ A

variable {A : Set LocallyFiniteTree}

/-- Unfolding `Set.IsInherited`. -/
theorem isInherited_iff : A.IsInherited ↔
    (∀ T : LocallyFiniteTree, T.IsFinite → T ∈ A) ∧
      ∀ T ∈ A, ∀ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ A :=
  Iff.rfl

namespace IsInherited

/-- An inherited set contains every finite tree. -/
theorem setOf_isFinite_subset (hA : A.IsInherited) : {T : LocallyFiniteTree | T.IsFinite} ⊆ A :=
  hA.1

/-- An inherited set contains the subtrees at the children of the root of each of its elements. -/
theorem child_mem (hA : A.IsInherited) {T : LocallyFiniteTree} (hT : T ∈ A) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 T.rootDegree) : T.child j ∈ A :=
  hA.2 T hT j hj

end IsInherited

/-- The set of finite trees is inherited; it is the least inherited set. -/
@[simp] theorem isInherited_setOf_isFinite : {T : LocallyFiniteTree | T.IsFinite}.IsInherited :=
  ⟨fun _ hT ↦ hT, fun _ hT j _ ↦ IsFinite.child hT j⟩

/-- The set of all trees is inherited. -/
@[simp] theorem isInherited_univ : (univ : Set LocallyFiniteTree).IsInherited :=
  ⟨fun _ _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩

end Set

namespace MeasureTheory.Measure

open TauCeti.LocallyFiniteTree

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- **The zero–one law for inherited properties** (Lyons–Peres, Proposition 5.6). An inherited set
of trees has BGW probability either the extinction probability `q` or `1`. The set need not be
measurable: its probability is then its outer measure. -/
theorem bgwLaw_eq_extinctionProb_or_eq_one {A : Set LocallyFiniteTree} (hA : A.IsInherited) :
    bgwLaw ν A = ENNReal.ofReal ν.extinctionProb ∨ bgwLaw ν A = 1 := by
  by_cases h1 : ν {1} = 1
  · -- every individual has one child: the tree is the ray, and `q = 0`
    obtain rfl := eq_dirac_of_measure_singleton_eq_one h1
    rw [extinctionProb_dirac_one, ENNReal.ofReal_zero, bgwLaw_dirac, dirac_apply]
    by_cases h : prune (fun _ ↦ 1) ∈ A <;> simp [h]
  set μ := bgwLaw ν
  -- `A` contains the finite trees, which have probability `q`
  have hq : ν.extinctionProb ≤ μ.real A := by
    rw [← bgwLaw_isFinite]
    exact measureReal_mono hA.setOf_isFinite_subset
  -- `A` lies in the event that the subtrees at the children of the root all lie in a measurable
  -- hull of `A`, whose probability is `f (μ A)` by the branching property
  have hf : μ.real A ≤ pgf id ν (μ.real A) := by
    have hsub : A ⊆ {T : LocallyFiniteTree |
        ∀ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ toMeasurable μ A} :=
      fun T hT j hj ↦ subset_toMeasurable μ A (hA.child_mem hT hj)
    have hle := measureReal_mono (μ := μ) hsub
    conv_rhs at hle => rw [measureReal_def,
      (isBGW_bgwLaw ν).measure_setOf_forall_child_mem (measurableSet_toMeasurable μ A),
      measure_toMeasurable, ENNReal.tsum_toReal_eq fun k ↦ by finiteness]
    have hA1 : |μ.real A| ≤ 1 := abs_le.2 ⟨by linarith [measureReal_nonneg (μ := μ) (s := A)],
      measureReal_le_one⟩
    simpa [pgf_eq_tsum ν hA1, ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def]
      using hle
  rcases eq_extinctionProb_or_eq_one_of_le_pgf h1 hq measureReal_le_one hf with h | h
  · exact .inl (by rw [← ofReal_measureReal, h])
  · exact .inr (by rw [← ofReal_measureReal, h, ENNReal.ofReal_one])

/-- **The zero–one law for inherited properties, almost-sure form.** An inherited set of trees
that is null-measurable for the BGW law either agrees almost surely with the set of finite trees, so
that the BGW tree almost surely lacks the property on survival, or contains the BGW tree almost
surely. -/
theorem ae_eq_setOf_isFinite_or_ae_mem_of_isInherited {A : Set LocallyFiniteTree}
    (hA : A.IsInherited) (hAm : NullMeasurableSet A (bgwLaw ν)) :
    A =ᵐ[bgwLaw ν] {T : LocallyFiniteTree | T.IsFinite} ∨ ∀ᵐ T ∂bgwLaw ν, T ∈ A := by
  refine (bgwLaw_eq_extinctionProb_or_eq_one ν hA).imp (fun h ↦ ?_) fun h ↦ ?_
  · refine (ae_eq_of_subset_of_measure_ge hA.setOf_isFinite_subset ?_
      measurableSet_setOf_isFinite.nullMeasurableSet (measure_ne_top _ _)).symm
    rw [h, ← bgwLaw_isFinite, ofReal_measureReal]
  · rwa [ae_mem_iff_measure_eq hAm, measure_univ]

end MeasureTheory.Measure
