/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.ArySubtree
import TauCeti.Probability.GaltonWatson.GenerationSize

/-!
# Examples: `d`-ary subtrees of the Bienaymé–Galton–Watson tree

* For `d = 0` every tree has a `d`-ary subtree at the root, and for `d = 1` the probability of
  having none is the extinction probability.
* `ν = δ_2`: the tree is the complete binary tree, which has a binary subtree at the root but no
  ternary one. The criterion for the complete `b`-ary tree is
  `TauCeti.LocallyFiniteTree.hasRootedArySubtree_prune_const`.
* `ν = Bin(3, 9/10)`: the fixed points of `s ↦ P(Bin(L, 1 - s) < 2)` are `2/27`, `7/27` and `1`, and
  the tree has a binary subtree at the root with probability `25/27`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 5.29, pp. 158–159.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.Probability
open unitInterval

namespace TauCeti.Examples.GaltonWatsonArySubtree

/-- Every tree has a `0`-ary subtree at the root. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (bgwLaw ν).real {T | T.HasRootedArySubtree 0} = 1 := by
  simp

/-- The probability of having no `1`-ary subtree at the root is the extinction probability. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    1 - (bgwLaw ν).real {T | T.HasRootedArySubtree 1} = ν.extinctionProb := by
  rw [← bgwLaw_isFinite,
    ← probReal_compl_eq_one_sub (LocallyFiniteTree.measurableSet_setOf_hasRootedArySubtree 1)]
  congr 1
  ext T
  simp

/-- With the deterministic offspring number `2`, the tree has a binary subtree at the root but no
ternary one. -/
example : (bgwLaw (dirac 2)).real {T | T.HasRootedArySubtree 2} = 1 ∧
    (bgwLaw (dirac 2)).real {T | T.HasRootedArySubtree 3} = 0 := by
  constructor <;>
    simp [bgwLaw_dirac, measureReal_def,
      dirac_apply' _ (LocallyFiniteTree.measurableSet_setOf_hasRootedArySubtree _)]

/-- For `ν = Bin(3, p)`, the function of the fixed-point equation for binary subtrees is
`(1 - r) ^ 3 + 3 r (1 - r) ^ 2` with `r = p (1 - s)`. -/
theorem thinLaw_symm_binomial_three_real_Iio_two (p s : I) :
    (thinLaw (σ s) (binomial 3 p)).real (Set.Iio 2) =
      (1 - p * (1 - s)) ^ 3 + 3 * (p * (1 - s)) * (1 - p * (1 - s)) ^ 2 := by
  have hset : (Set.Iio 2 : Set ℕ) = ({0, 1} : Finset ℕ) := by
    ext n
    simp
    omega
  rw [thinLaw_binomial, hset, ← sum_measureReal_singleton, Finset.sum_pair zero_ne_one,
    binomial_real_singleton, binomial_real_singleton]
  simp

/-- With offspring law `Bin(3, 9/10)`, the tree has a binary subtree at the root with
probability `25/27`. -/
example {p : I} (hp : (p : ℝ) = 9 / 10) :
    (bgwLaw (binomial 3 p)).real {T | T.HasRootedArySubtree 2} = 25 / 27 := by
  have h : IsLeast (Subtype.val '' {s : I | (thinLaw (σ s) (binomial 3 p)).real (Set.Iio 2) = s})
      (2 / 27) := by
    simp only [thinLaw_symm_binomial_three_real_Iio_two, hp]
    refine ⟨⟨⟨2 / 27, by norm_num, by norm_num⟩, by norm_num, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    -- the difference of the two sides is a multiple of `(s - 2/27) (s - 7/27) (s - 1)`
    have h0 : ((s : ℝ) - 2 / 27) * ((s - 7 / 27) * (s - 1)) = 0 := by
      have hs : _ = (s : ℝ) := hs
      linear_combination (-500 / 729 : ℝ) * hs
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    rcases mul_eq_zero.1 h with h | h <;> linarith
  have := (isLeast_bgwLaw_hasRootedArySubtree (binomial 3 p) 2).unique h
  linarith

end TauCeti.Examples.GaltonWatsonArySubtree
