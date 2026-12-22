/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.FormalCharacter
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Data.Finsupp.MapDomain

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

/-- The sum of weight multiplicities in the fibre over `a`, divided by the dimension of
`M`. Weights outside `Q` contribute zero. -/
noncomputable def normalizedWeightPushforward (a : A) : ℝ :=
  (((formalCharacter K L M).coeff.subtypeDomain (· ∈ Q)).mapDomain φ a : ℝ) / finrank K M

open scoped Classical in
/-- The fibre formula for the normalized weight multiplicities. -/
theorem normalizedWeightPushforward_apply (a : A) :
    normalizedWeightPushforward M φ a =
      ((formalCharacter K L M).coeff.sum fun χ n ↦
        if h : χ ∈ Q then (if φ ⟨χ, h⟩ = a then (n : ℝ) else 0) else 0) / finrank K M := by
  classical
  rw [normalizedWeightPushforward, Finsupp.mapDomain_apply, Finsupp.sum,
    Finsupp.support_subtypeDomain, Int.cast_sum, Finsupp.sum,
    ← sum_filter_of_ne (p := (· ∈ Q)) fun χ _ h ↦ by_contra fun hχ ↦ h (by simp [hχ]),
    ← sum_subtype_eq_sum_filter]
  congr 1
  exact sum_congr rfl fun χ _ ↦ by simp [Finsupp.single_apply, χ.property, eq_comm]

/-- Every normalized fibre mass is nonnegative. -/
theorem normalizedWeightPushforward_nonneg (a : A) :
    0 ≤ normalizedWeightPushforward M φ a := by
  unfold normalizedWeightPushforward
  refine div_nonneg (Int.cast_nonneg ?_) (Nat.cast_nonneg _)
  exact Finsupp.mapDomain_nonneg (f := φ)
    (g := (formalCharacter K L M).coeff.subtypeDomain (· ∈ Q))
    (fun χ ↦ formalCharacter_coeff_nonneg (M := M) χ.val) a

/-- Relabelling the weights by a composite amounts to summing the masses in each fibre
of the second map. -/
theorem normalizedWeightPushforward_comp [Fintype A] [DecidableEq B] (f : A → B) (b : B) :
    normalizedWeightPushforward M (f ∘ φ) b =
      ∑ a with f a = b, normalizedWeightPushforward M φ a := by
  unfold normalizedWeightPushforward
  rw [Finsupp.mapDomain_comp, Finsupp.mapDomain_fintype, _root_.sum_apply,
    Int.cast_sum, ← sum_div, sum_filter]
  simp [Finsupp.single_apply, eq_comm]

/-- When all weights lie in the lattice, the normalized masses of a nonzero
triangularizable module sum to one. -/
theorem sum_normalizedWeightPushforward [Fintype A] [Nontrivial M] [IsTriangularizable K L M]
    (hs : ∀ χ ∈ (formalCharacter K L M).coeff.support, χ ∈ Q) :
    ∑ a, normalizedWeightPushforward M φ a = 1 := by
  unfold normalizedWeightPushforward
  rw [← sum_div, ← Int.cast_sum, ← Finsupp.degree_eq_sum, Finsupp.degree_mapDomain,
    Finsupp.degree_subtypeDomain_of_support_subset _ _ hs]
  have hdim := sum_formalCharacter_coeff_eq_finrank K L M
  rw [Finsupp.sum] at hdim
  rw [Finsupp.degree_apply, hdim, Int.cast_natCast,
    div_self (Nat.cast_ne_zero.mpr (finrank_pos (R := K) (M := M)).ne')]

end TauCeti
