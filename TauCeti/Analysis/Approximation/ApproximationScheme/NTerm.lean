/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.ApproxError
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Best `N`-term approximation from a family

For a family of vectors `e`, `TauCeti.nTermSet` consists of linear combinations of at most `N`
members of `e`. The distance to this set is `TauCeti.nTermError`. When each vector has finite
quasi-norm, these sets form the levels of `TauCeti.QuasiENorm.nTermScheme`.
For a seminormed space, `TauCeti.nTermScheme` uses the ambient norm.
`TauCeti.ofReal_nTermError` identifies the real error with the scheme error for the ambient norm.

## References

* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7, (7.30)–(7.31),
  p. 115.
-/

public section

open Finset Metric
open scoped ENNReal

namespace TauCeti

section NTermSet

variable {ι 𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] {e : ι → E} {N : ℕ}
  {g : E}

variable (𝕜) in
/-- The set of the linear combinations of at most `N` members of the family `e`. It is not a
submodule in general. -/
def nTermSet (e : ι → E) (N : ℕ) : Set E :=
  {g | ∃ Λ : Finset ι, #Λ ≤ N ∧ ∃ a : ι → 𝕜, g = ∑ i ∈ Λ, a i • e i}

/-- Membership in `nTermSet`: being a linear combination of at most `N` members of the family. -/
theorem mem_nTermSet_iff :
    g ∈ nTermSet 𝕜 e N ↔ ∃ Λ : Finset ι, #Λ ≤ N ∧ ∃ a : ι → 𝕜, g = ∑ i ∈ Λ, a i • e i :=
  Iff.rfl

/-- A linear combination over at most `N` indices belongs to `nTermSet`. -/
theorem sum_smul_mem_nTermSet {Λ : Finset ι} (hΛ : #Λ ≤ N) (a : ι → 𝕜) :
    ∑ i ∈ Λ, a i • e i ∈ nTermSet 𝕜 e N :=
  mem_nTermSet_iff.2 ⟨Λ, hΛ, a, rfl⟩

/-- Zero is a linear combination of no terms. -/
@[simp]
theorem zero_mem_nTermSet : 0 ∈ nTermSet 𝕜 e N := by
  simpa using sum_smul_mem_nTermSet (𝕜 := 𝕜) (e := e) (Λ := ∅) (Nat.zero_le N) 0

/-- `nTermSet` is nonempty. -/
theorem nTermSet_nonempty : (nTermSet 𝕜 e N).Nonempty :=
  ⟨0, zero_mem_nTermSet⟩

/-- The only linear combination of no terms is zero. -/
@[simp]
theorem nTermSet_zero : nTermSet 𝕜 e 0 = {0} := by
  ext g
  simp [mem_nTermSet_iff]

variable (𝕜 e) in
/-- `nTermSet` increases with the number of terms. -/
theorem nTermSet_mono : Monotone (nTermSet 𝕜 e) := fun _ _ hNM _ hg ↦
  let ⟨Λ, hΛ, a, ha⟩ := mem_nTermSet_iff.1 hg
  mem_nTermSet_iff.2 ⟨Λ, hΛ.trans hNM, a, ha⟩

/-- `nTermSet` is closed under scalar multiplication. -/
theorem smul_mem_nTermSet (c : 𝕜) (hg : g ∈ nTermSet 𝕜 e N) : c • g ∈ nTermSet 𝕜 e N := by
  obtain ⟨Λ, hΛ, a, rfl⟩ := mem_nTermSet_iff.1 hg
  simpa only [smul_sum, smul_smul] using sum_smul_mem_nTermSet hΛ fun i ↦ c * a i

/-- Adding approximants adds their term budgets, even when their supports overlap. -/
theorem add_mem_nTermSet {M : ℕ} {f : E} (hf : f ∈ nTermSet 𝕜 e M)
    (hg : g ∈ nTermSet 𝕜 e N) : f + g ∈ nTermSet 𝕜 e (M + N) := by
  classical
  obtain ⟨s, hs, a, rfl⟩ := mem_nTermSet_iff.1 hf
  obtain ⟨t, ht, b, rfl⟩ := mem_nTermSet_iff.1 hg
  refine mem_nTermSet_iff.2 ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht),
    fun i ↦ (if i ∈ s then a i else 0) + (if i ∈ t then b i else 0), ?_⟩
  simp only [add_smul, ite_smul, zero_smul, sum_add_distrib, ← sum_filter]
  rw [filter_mem_eq_inter, filter_mem_eq_inter, union_inter_cancel_left, union_inter_cancel_right]

end NTermSet

section

variable {ι 𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [PseudoMetricSpace E] [Module 𝕜 E]
  {e : ι → E} {N : ℕ} {f g : E}

variable (𝕜) in
/-- The error of best `N`-term approximation of `f` from the family `e`: the distance of `f` to
the set of the linear combinations of at most `N` members of `e`. -/
noncomputable def nTermError (e : ι → E) (N : ℕ) (f : E) : ℝ :=
  infDist f (nTermSet 𝕜 e N)

/-- The error of best `N`-term approximation as a distance to a set. -/
theorem nTermError_def : nTermError 𝕜 e N f = infDist f (nTermSet 𝕜 e N) :=
  (rfl)

/-- The error of best `N`-term approximation is nonnegative. -/
theorem nTermError_nonneg : 0 ≤ nTermError 𝕜 e N f :=
  infDist_nonneg

variable (𝕜 e f) in
/-- Allowing more terms can only decrease the best approximation error. -/
theorem nTermError_antitone : Antitone fun N ↦ nTermError 𝕜 e N f :=
  fun _ _ h ↦ infDist_le_infDist_of_subset (nTermSet_mono 𝕜 e h) nTermSet_nonempty

/-- The error of best `N`-term approximation vanishes on the combinations of `N` terms. -/
theorem nTermError_eq_zero_of_mem (hg : g ∈ nTermSet 𝕜 e N) : nTermError 𝕜 e N g = 0 :=
  infDist_zero_of_mem hg

/-- The error of best `N`-term approximation of zero is zero. -/
@[simp]
theorem nTermError_zero_right : nTermError 𝕜 e N 0 = 0 :=
  nTermError_eq_zero_of_mem zero_mem_nTermSet

end

section NTermError

variable {ι 𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {e : ι → E}
  {N : ℕ} {f g : E}

/-- The error of best `N`-term approximation is at most that of any particular approximation by
`N` terms. -/
theorem nTermError_le_norm_sub (hg : g ∈ nTermSet 𝕜 e N) : nTermError 𝕜 e N f ≤ ‖f - g‖ :=
  (infDist_le_dist_of_mem hg).trans_eq (dist_eq_norm f g)

/-- A lower bound on the best error is equivalent to the same bound for every approximant. -/
theorem le_nTermError_iff {r : ℝ} :
    r ≤ nTermError 𝕜 e N f ↔ ∀ g ∈ nTermSet 𝕜 e N, r ≤ ‖f - g‖ := by
  rw [nTermError_def, le_infDist nTermSet_nonempty]
  simp only [dist_eq_norm]

/-- A strict upper bound on the best error is attained as a strict bound by some approximant. -/
theorem nTermError_lt_iff {r : ℝ} :
    nTermError 𝕜 e N f < r ↔ ∃ g ∈ nTermSet 𝕜 e N, ‖f - g‖ < r := by
  rw [nTermError_def, infDist_lt_iff nTermSet_nonempty]
  simp only [dist_eq_norm]

/-- The error of best approximation by no terms is the norm. -/
@[simp]
theorem nTermError_zero_left : nTermError 𝕜 e 0 f = ‖f‖ := by
  rw [nTermError_def, nTermSet_zero, infDist_singleton, dist_zero_right]

variable (𝕜 e) in
/-- Best approximation errors are subadditive when the term budgets are added. -/
theorem nTermError_add_le (M N : ℕ) (f g : E) :
    nTermError 𝕜 e (M + N) (f + g) ≤ nTermError 𝕜 e M f + nTermError 𝕜 e N g := by
  rw [← sub_le_iff_le_add, le_nTermError_iff]
  intro x hx
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_nTermError_iff]
  intro y hy
  rw [sub_le_iff_le_add']
  refine (nTermError_le_norm_sub (add_mem_nTermSet hx hy)).trans ?_
  rw [add_sub_add_comm]
  exact norm_add_le _ _

end NTermError

section

variable {ι E : Type*} [SeminormedAddCommGroup E]

/-- Negation preserves best approximation error. -/
@[simp]
theorem nTermError_neg (𝕜 : Type*) [Ring 𝕜] [Module 𝕜 E] (e : ι → E) (N : ℕ) (f : E) :
    nTermError 𝕜 e N (-f) = nTermError 𝕜 e N f := by
  have h (x : E) : nTermError 𝕜 e N (-x) ≤ nTermError 𝕜 e N x := by
    refine le_nTermError_iff.2 fun g hg ↦ ?_
    have hneg := nTermError_le_norm_sub (f := -x) (smul_mem_nTermSet (-1 : 𝕜) hg)
    rwa [neg_one_smul, neg_sub_neg, norm_sub_rev] at hneg
  exact le_antisymm (h f) (by simpa using h (-f))

open scoped Pointwise in
/-- Best approximation error is absolutely homogeneous. -/
@[simp]
theorem nTermError_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (e : ι → E) (N : ℕ) (c : 𝕜) (f : E) :
    nTermError 𝕜 e N (c • f) = ‖c‖ * nTermError 𝕜 e N f := by
  by_cases hc : c = 0
  · simp [hc]
  have hs : c • nTermSet 𝕜 e N = nTermSet 𝕜 e N :=
    Set.Subset.antisymm (Set.smul_set_subset_iff.2 fun _ hg ↦ smul_mem_nTermSet c hg)
      fun g hg ↦ ⟨c⁻¹ • g, smul_mem_nTermSet _ hg, smul_inv_smul₀ hc g⟩
  rw [nTermError_def, nTermError_def, ← infDist_smul₀, hs]

end

section Scheme

variable {ι 𝕜 E : Type*} [NormedField 𝕜]

section

variable [AddCommGroup E] [Module 𝕜 E] (q : QuasiENorm 𝕜 E) (e : ι → E)
  (he : ∀ i, e i ∈ q.finiteSubmodule)

/-- Approximation by sums of at most `N` terms from a family of finite quasi-norm. -/
def QuasiENorm.nTermScheme : ApproximationScheme q where
  level := nTermSet 𝕜 e
  monotone_level := nTermSet_mono 𝕜 e
  level_zero := nTermSet_zero
  level_subset_finiteSubmodule := by
    rintro n x ⟨s, _, a, rfl⟩
    exact q.finiteSubmodule.sum_mem fun i _ ↦ q.finiteSubmodule.smul_mem (a i) (he i)
  smul_mem c := smul_mem_nTermSet c
  add_mem := add_mem_nTermSet

/-- The levels of the scheme are the sets of `N`-term sums. -/
@[simp]
theorem QuasiENorm.nTermScheme_level (N : ℕ) :
    (q.nTermScheme e he).level N = nTermSet 𝕜 e N := (rfl)

end

variable [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
variable (𝕜) (e : ι → E)

/-- The approximation scheme of sums of at most `N` terms from `e` for the ambient norm.
Every vector has finite norm, so no finiteness hypothesis on the family is needed. -/
def nTermScheme : ApproximationScheme (QuasiENorm.ofENorm 𝕜 E) :=
  (QuasiENorm.ofENorm 𝕜 E).nTermScheme e (by simp [QuasiENorm.mem_finiteSubmodule])

/-- The levels of the ambient norm scheme are the sets of `N`-term sums. -/
@[simp]
theorem nTermScheme_level (N : ℕ) : (nTermScheme 𝕜 e).level N = nTermSet 𝕜 e N := (rfl)

/-- The extended error of the scheme agrees with the real best approximation error. -/
theorem ofReal_nTermError (N : ℕ) (f : E) :
    ENNReal.ofReal (nTermError 𝕜 e N f) = (nTermScheme 𝕜 e).approxError N f := by
  rw [ApproximationScheme.approxError_ofENorm, nTermScheme_level, nTermError_def,
    infDist, ENNReal.ofReal_toReal (infEDist_ne_top nTermSet_nonempty)]

end Scheme

end TauCeti
