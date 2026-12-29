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

* `Set.isInherited_setOf_tendsto_generationSize_div_pow_zero`: the trees whose generation sizes
  are negligible with respect to `c ^ n` form an inherited set.
* `MeasureTheory.Measure.bgwLaw_eq_extinctionProb_or_eq_one`: an inherited set has BGW
  probability `q` or `1` (Lyons–Peres, Proposition 5.6). No measurability is needed, the
  probability being the outer measure.
* `MeasureTheory.Measure.ae_eq_setOf_isFinite_of_isInherited`: an inherited set of BGW probability
  `q` is almost surely the set of finite trees. No measurability is needed here either.
* `MeasureTheory.Measure.ae_eq_setOf_isFinite_or_ae_mem_of_isInherited`: an inherited set that is
  null-measurable for the BGW law is either almost surely the set of finite trees, or almost sure.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §5.1, Proposition 5.6.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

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

/-- The trees whose generation sizes are negligible with respect to `c ^ n` form an inherited set,
for every real `c`: a finite tree has only finitely many nonempty generations, and generation `n` of
the subtree at a child of the root is part of generation `n + 1` of the tree. -/
theorem isInherited_setOf_tendsto_generationSize_div_pow_zero (c : ℝ) :
    {T : LocallyFiniteTree |
      Tendsto (fun n ↦ (T.generationSize n : ℝ) / c ^ n) atTop (𝓝 0)}.IsInherited := by
  refine ⟨fun T hT ↦ ?_, fun T hT j hj ↦ ?_⟩
  · obtain ⟨N, hN⟩ := isFinite_iff_exists_generationSize_eq_zero.1 hT
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [generationSize_eq_zero_of_le hn hN, Nat.cast_zero, zero_div]
  · rcases eq_or_ne c 0 with rfl | hc
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [zero_pow hn, div_zero]
    -- the size of generation `n` of the subtree is at most that of generation `n + 1` of the tree
    have hlim := ((tendsto_add_atTop_iff_nat 1).2 hT).norm.const_mul |c|
    rw [norm_zero, mul_zero] at hlim
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    have hle : ((T.child j).generationSize n : ℝ) ≤ T.generationSize (n + 1) := by
      rw [generationSize_succ]
      exact_mod_cast Finset.single_le_sum
        (f := fun i ↦ (T.child i).generationSize n) (fun _ _ ↦ Nat.zero_le _) hj
    have hcancel (x : ℝ) : |c| * (x / |c| ^ (n + 1)) = x / |c| ^ n := by
      field_simp
      ring
    simp only [norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast, hcancel]
    gcongr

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

/-- An inherited set of trees whose BGW probability is the extinction probability agrees almost
surely with the set of finite trees. The set need not be measurable: its probability is then its
outer measure. -/
theorem ae_eq_setOf_isFinite_of_isInherited {A : Set LocallyFiniteTree} (hA : A.IsInherited)
    (h : bgwLaw ν A = ENNReal.ofReal ν.extinctionProb) :
    A =ᵐ[bgwLaw ν] {T : LocallyFiniteTree | T.IsFinite} :=
  (ae_eq_of_subset_of_measure_ge hA.setOf_isFinite_subset
    (by rw [h, ← bgwLaw_isFinite, ofReal_measureReal])
    measurableSet_setOf_isFinite.nullMeasurableSet (measure_ne_top _ _)).symm

/-- **The zero–one law for inherited properties, almost-sure form.** An inherited set of trees
that is null-measurable for the BGW law either agrees almost surely with the set of finite trees, so
that the BGW tree almost surely lacks the property on survival, or contains the BGW tree almost
surely. -/
theorem ae_eq_setOf_isFinite_or_ae_mem_of_isInherited {A : Set LocallyFiniteTree}
    (hA : A.IsInherited) (hAm : NullMeasurableSet A (bgwLaw ν)) :
    A =ᵐ[bgwLaw ν] {T : LocallyFiniteTree | T.IsFinite} ∨ ∀ᵐ T ∂bgwLaw ν, T ∈ A := by
  refine (bgwLaw_eq_extinctionProb_or_eq_one ν hA).imp
    (ae_eq_setOf_isFinite_of_isInherited ν hA) fun h ↦ ?_
  rwa [ae_mem_iff_measure_eq hAm, measure_univ]

end MeasureTheory.Measure
