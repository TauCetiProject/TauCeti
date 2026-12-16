/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.FormalCharacter
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pushing normalized weight multiplicities along a lattice map

For a finite-dimensional Lie module, restrict the coefficients of its formal character
to a subgroup of the weight space, collect them by their labels, and divide by the
dimension. The label map may include a relabelling of the elements of a finite quotient
by a set of conjugacy classes. Successive labellings amount to summing over fibres.

For a nonzero triangularizable module with all weights in the subgroup these masses
form a probability distribution. The motivating example is the root lattice and
the multiplicities in elliptic character averaging, as in C. Fu, *Stability of elliptic
Fargues–Scholze L-packets*, arXiv:2501.00652, §3.3.
-/

public section

namespace TauCeti

open Finset LieAlgebra _root_.LieModule Module

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing.IsNilpotent L]
  (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [LinearWeights K L M] [FiniteDimensional K M]
  {Q : AddSubgroup (Dual K L)} {A B : Type*} (φ : Q → A)

open scoped Classical in
/-- The sum of weight multiplicities in the fibre over `a`, divided by the dimension of
`M`. Weights outside `Q` contribute zero. -/
noncomputable def normalizedWeightPushforward (a : A) : ℝ :=
  ((formalCharacter K L M).coeff.sum fun χ n ↦
    if h : χ ∈ Q then (if φ ⟨χ, h⟩ = a then (n : ℝ) else 0) else 0) / finrank K M

open scoped Classical in
/-- The fibre formula for the normalized weight multiplicities. -/
theorem normalizedWeightPushforward_apply (a : A) :
    normalizedWeightPushforward M φ a =
      ((formalCharacter K L M).coeff.sum fun χ n ↦
        if h : χ ∈ Q then (if φ ⟨χ, h⟩ = a then (n : ℝ) else 0) else 0) / finrank K M :=
  (rfl)

/-- Every normalized fibre mass is nonnegative. -/
theorem normalizedWeightPushforward_nonneg (a : A) :
    0 ≤ normalizedWeightPushforward M φ a := by
  rw [normalizedWeightPushforward_apply, Finsupp.sum]
  refine div_nonneg (sum_nonneg fun χ _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact_mod_cast formalCharacter_coeff_nonneg (M := M) χ
  all_goals exact le_rfl

/-- Relabelling the weights by a composite amounts to summing the masses in each fibre
of the second map. -/
theorem normalizedWeightPushforward_comp [Fintype A] [DecidableEq B] (f : A → B) (b : B) :
    normalizedWeightPushforward M (f ∘ φ) b =
      ∑ a with f a = b, normalizedWeightPushforward M φ a := by
  classical
  simp only [normalizedWeightPushforward_apply, Finsupp.sum]
  rw [← sum_div, sum_comm (s := univ.filter _)]
  congr 1
  refine sum_congr rfl fun χ _ ↦ ?_
  by_cases h : χ ∈ Q
  · simp [h, Function.comp_apply]
  · simp [h]

/-- When all weights lie in the lattice, the normalized masses of a nonzero
triangularizable module sum to one. -/
theorem sum_normalizedWeightPushforward [Fintype A] [Nontrivial M] [IsTriangularizable K L M]
    (hs : ∀ χ ∈ (formalCharacter K L M).coeff.support, χ ∈ Q) :
    ∑ a, normalizedWeightPushforward M φ a = 1 := by
  classical
  simp only [normalizedWeightPushforward_apply, Finsupp.sum]
  rw [← sum_div, sum_comm, div_eq_iff (Nat.cast_ne_zero.mpr (finrank_pos (R := K) (M := M)).ne'),
    one_mul]
  have hdim := congrArg (Int.cast (R := ℝ)) (sum_formalCharacter_coeff_eq_finrank K L M)
  rw [Finsupp.sum, Int.cast_sum, Int.cast_natCast] at hdim
  exact (sum_congr rfl fun χ hχ ↦ by simp [hs χ hχ]).trans hdim

end TauCeti
