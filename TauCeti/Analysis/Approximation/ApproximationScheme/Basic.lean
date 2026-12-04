/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import TauCeti.Analysis.Approximation.QuasiENorm.Basic

/-!
# Approximation schemes

Given a `QuasiENorm`, an `ApproximationScheme` specifies nested sets of approximants.
The `ApproximationScheme.IsLinear` predicate singles out schemes whose levels are submodules.
The `ApproximationScheme.complexity` of an element records the least level containing it,
or infinity if it belongs to no level.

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
    have hz : (0 : X) ∈ A.level 0 := by rw [A.level_zero]; exact Set.mem_singleton 0
    exact ⟨{ carrier := A.level n
             zero_mem' := A.monotone_level (Nat.zero_le n) hz
             add_mem' := fun hx hy ↦ h n hx hy
             smul_mem' := fun c {_} hx ↦ A.smul_mem c hx }, rfl⟩

/-- The least level containing `x`, or `⊤` if no level contains it. -/
def complexity (x : X) : ℕ∞ :=
  ⨅ n : {n : ℕ // x ∈ A.level n}, (n.val : ℕ∞)

/-- An element has finite complexity exactly when it belongs to some level.
This is not a simp lemma: order reasoning can use the complexity bound directly. -/
theorem complexity_lt_top_iff {x : X} : A.complexity x < ⊤ ↔ ∃ n, x ∈ A.level n :=
  ENat.iInf_natCast_lt_top.trans nonempty_subtype

/-- An element has infinite complexity exactly when it belongs to no level.
This is not a simp lemma: the equality is useful for rewriting in complexity bounds. -/
theorem complexity_eq_top_iff {x : X} : A.complexity x = ⊤ ↔ ∀ n, x ∉ A.level n := by
  rw [← not_lt_top_iff, A.complexity_lt_top_iff, not_exists]

/-- The complexity is at most `n` exactly when `x` belongs to level `n`. -/
@[simp]
theorem complexity_le_iff {x : X} {n : ℕ} : A.complexity x ≤ (n : ℕ∞) ↔ x ∈ A.level n := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hfin : A.complexity x < ⊤ := h.trans_lt (ENat.natCast_lt_top n)
    have : Nonempty {k : ℕ // x ∈ A.level k} := ENat.iInf_natCast_lt_top.mp hfin
    obtain ⟨k, hk⟩ := ENat.exists_eq_iInf (fun k : {k : ℕ // x ∈ A.level k} ↦ (k.val : ℕ∞))
    have hkn : (k.val : ℕ∞) ≤ (n : ℕ∞) := hk.le.trans h
    exact A.monotone_level (by exact_mod_cast hkn) k.property
  · exact iInf_le (fun k : {k : ℕ // x ∈ A.level k} ↦ (k.val : ℕ∞)) ⟨n, hx⟩

/-- Only zero has complexity zero. -/
@[simp]
theorem complexity_eq_zero_iff {x : X} : A.complexity x = 0 ↔ x = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa only [Nat.cast_zero, A.level_zero, Set.mem_singleton_iff] using
    (A.complexity_le_iff (x := x) (n := 0))

/-- Scalar multiplication does not increase complexity. -/
theorem complexity_smul_le (c : 𝕜) (x : X) : A.complexity (c • x) ≤ A.complexity x := by
  refine le_iInf fun n : {n : ℕ // x ∈ A.level n} ↦ ?_
  exact A.complexity_le_iff.mpr (A.smul_mem c n.property)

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
  refine ENat.le_iInf_add_iInf
    (f := fun m : {m : ℕ // x ∈ A.level m} ↦ (m.val : ℕ∞))
    (g := fun n : {n : ℕ // y ∈ A.level n} ↦ (n.val : ℕ∞)) fun m n ↦ ?_
  have hxy : x + y ∈ A.level (m.val + n.val) := A.add_mem m.property n.property
  simpa only [Nat.cast_add] using A.complexity_le_iff.mpr hxy

end ApproximationScheme

end TauCeti
