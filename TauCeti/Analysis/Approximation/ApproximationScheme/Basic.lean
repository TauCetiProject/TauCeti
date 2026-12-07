/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import TauCeti.Analysis.Approximation.QuasiENorm.Basic
public import TauCeti.Data.ENat.LeastBound

/-!
# Approximation schemes

Given a `QuasiENorm`, an `ApproximationScheme` specifies nested sets of approximants.
The `ApproximationScheme.IsLinear` predicate singles out schemes whose levels are submodules.
The `ApproximationScheme.complexity` of an element records the least level containing it,
or infinity if it belongs to no level, using `leastENatBound`.

## References

* A. Pietsch, *Approximation spaces*, J. Approx. Theory 32 (1981), 115–134, §1.
-/

public section

noncomputable section

open scoped ENat

namespace TauCeti

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- An approximation scheme for `N` consists of nested sets of finite-quasi-norm elements.
Level zero is `{0}`, scalar multiplication preserves each level, and the sum of elements
at levels `m` and `n` lies at level `m + n`. -/
structure ApproximationScheme (N : QuasiENorm 𝕜 X) where
  /-- The set of approximants at each index. -/
  level : ℕ → Set X
  /-- The levels increase with the index. -/
  monotone_level : Monotone level
  /-- Only zero is in level zero. -/
  level_zero : level 0 = {0}
  /-- All approximants have finite quasi-norm. -/
  level_subset_finiteSubmodule (n : ℕ) : level n ⊆ N.finiteSubmodule
  /-- Multiplying an approximant by a scalar preserves its level. -/
  smul_mem (c : 𝕜) {n : ℕ} {x : X} : x ∈ level n → c • x ∈ level n
  /-- The sum of two approximants is in the level indexed by the sum of their indices. -/
  add_mem {m n : ℕ} {x y : X} : x ∈ level m → y ∈ level n → x + y ∈ level (m + n)

namespace ApproximationScheme

variable {N : QuasiENorm 𝕜 X}

/-- Approximation schemes are equal if their level families agree. -/
@[ext]
theorem ext {A B : ApproximationScheme N} (h : A.level = B.level) : A = B := by
  cases A
  cases B
  cases h
  rfl

variable (A : ApproximationScheme N)

/-- Zero belongs to every level of an approximation scheme. -/
theorem zero_mem_level (n : ℕ) : (0 : X) ∈ A.level n := by
  apply A.monotone_level (Nat.zero_le n)
  rw [A.level_zero]
  exact Set.mem_singleton 0

/-- A scheme is linear if each level is the carrier of a `Submodule`. -/
def IsLinear : Prop :=
  ∀ n, ∃ p : Submodule 𝕜 X, (p : Set X) = A.level n

-- Not a simp lemma: keep `IsLinear` in normal form rather than expanding it into quantifiers.
/-- A scheme is linear exactly when each level is closed under addition within that level. -/
theorem isLinear_iff :
    A.IsLinear ↔ ∀ (n : ℕ) ⦃x y : X⦄, x ∈ A.level n → y ∈ A.level n → x + y ∈ A.level n := by
  constructor
  · intro h n x y hx hy
    obtain ⟨p, hp⟩ := h n
    rw [← hp] at hx hy ⊢
    exact p.add_mem hx hy
  · intro h n
    exact ⟨{ carrier := A.level n
             zero_mem' := A.zero_mem_level n
             add_mem' := fun hx hy ↦ h n hx hy
             smul_mem' := fun c {_} hx ↦ A.smul_mem c hx }, rfl⟩

/-- The least level containing `x`, or `⊤` if no level contains it. -/
def complexity (x : X) : ℕ∞ :=
  leastENatBound fun n ↦ x ∈ A.level n

-- Not a simp lemma: keep the equality to `⊤` available for arithmetic on complexities,
-- rather than expanding it into a quantified nonmembership condition.
/-- An element has infinite complexity exactly when it belongs to no level. -/
theorem complexity_eq_top_iff {x : X} : A.complexity x = ⊤ ↔ ∀ n, x ∉ A.level n :=
  leastENatBound_eq_top_iff

-- Not a simp lemma: order reasoning can use the complexity bound directly.
/-- An element has finite complexity exactly when it belongs to some level. -/
theorem complexity_lt_top_iff {x : X} : A.complexity x < ⊤ ↔ ∃ n, x ∈ A.level n := by
  rw [lt_top_iff_ne_top, ne_eq, A.complexity_eq_top_iff, not_forall_not]

/-- The complexity is at most `n` exactly when `x` belongs to level `n`. -/
@[simp]
theorem complexity_le_iff {x : X} {n : ℕ} : A.complexity x ≤ (n : ℕ∞) ↔ x ∈ A.level n :=
  leastENatBound_le_iff_of_monotone (fun _ _ h hx ↦ A.monotone_level h hx) n

/-- Only zero has complexity zero. -/
@[simp]
theorem complexity_eq_zero_iff {x : X} : A.complexity x = 0 ↔ x = 0 :=
  leastENatBound_eq_zero_iff.trans (by rw [A.level_zero, Set.mem_singleton_iff])

/-- The complexity of zero is zero. -/
@[simp]
theorem complexity_zero : A.complexity 0 = 0 :=
  A.complexity_eq_zero_iff.mpr rfl

/-- Scalar multiplication does not increase complexity. -/
theorem complexity_smul_le (c : 𝕜) (x : X) : A.complexity (c • x) ≤ A.complexity x :=
  leastENatBound_antitone fun _ ↦ A.smul_mem c

/-- Multiplication by a nonzero scalar preserves complexity. -/
@[simp]
theorem complexity_smul_of_ne_zero {c : 𝕜} (hc : c ≠ 0) (x : X) :
    A.complexity (c • x) = A.complexity x := by
  refine le_antisymm (A.complexity_smul_le c x) ?_
  simpa only [inv_smul_smul₀ hc] using A.complexity_smul_le c⁻¹ (c • x)

/-- Negation preserves complexity. -/
@[simp]
theorem complexity_neg (x : X) : A.complexity (-x) = A.complexity x := by
  simpa only [neg_one_smul] using
    A.complexity_smul_of_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : 𝕜) ≠ 0)) x

/-- The complexity of a sum is at most the sum of the complexities. -/
theorem complexity_add_le (x y : X) : A.complexity (x + y) ≤ A.complexity x + A.complexity y := by
  refine tsub_le_iff_right.mp (le_leastENatBound_iff.mpr fun m hm ↦ ?_)
  refine tsub_le_iff_right.mpr (tsub_le_iff_left.mp (le_leastENatBound_iff.mpr fun n hn ↦ ?_))
  have hxy : x + y ∈ A.level (m + n) := A.add_mem hm hn
  apply tsub_le_iff_left.mpr
  simpa only [Nat.cast_add] using A.complexity_le_iff.mpr hxy

end ApproximationScheme

end TauCeti
