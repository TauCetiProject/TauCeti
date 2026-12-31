/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sums with weights in the unit interval

A sum `∑ i ∈ s, f i • c i` with weights `0 ≤ f i ≤ 1` lies between the sum of the negative terms
of `c` and the sum of its positive terms. Both are sums of `c` over subsets of `s`, so any bound
on the absolute values of all subset sums of `c` also bounds every such weighted sum. The values
`c i` lie in a linearly ordered additive group, a module over the preordered semiring of weights
in which `a • b` is monotone in `a` for `0 ≤ b` (`SMulPosMono`); for ring-valued `c` the scalar
action is multiplication. Applying this once in each variable gives the corresponding statement for
a matrix `w` tested against two weight vectors.

In regularity arguments this upgrades a discrepancy bound on rectangles `s' × t'` to one for
tests `f i * g j` with values in `[0, 1]`, as needed for counting lemmas.

Over an ordered commutative ring, weights `w i ≤ 1` on `s` of total mass at most `#s`, on values
that are at least `c ≥ 0` on `s`, give a weighted sum at most the sum of the values over `s`, once a
correction term for the indices outside `s` is added. This is the scalar core of Ky Fan's trace
inequality for projections.

Weights strictly between `0` and `1` whose sum is a natural number cannot sit at a single index. The
weights of a non-degenerate box point of a face of a lattice simplex, reduced modulo `1`, have these
properties, so such a face has at least two vertices.

## Main results

* `Finset.abs_sum_smul_le_of_forall_subset`: weighted sums are controlled by subset sums.
* `Finset.abs_sum_sum_mul_mul_le_of_forall_subset`: the two-variable version for a ring-valued
  matrix.
* `Finset.sum_mul_add_sum_compl_le`: a weighted sum with weights at most `1` and total mass at most
  `#s`, plus the correction `∑ i ∉ s, (c - lam i) * w i`, is at most `∑ i ∈ s, lam i`.
* `Finset.Nonempty.nontrivial_of_sum_eq_natCast`: a nonempty finite set with weights strictly
  between `0` and `1` whose sum is a natural number has at least two elements.
-/

public section

namespace Finset

variable {ι κ 𝕜 E R : Type*}

section Module

variable [Semiring 𝕜] [Preorder 𝕜] [AddCommGroup E] [LinearOrder E] [IsOrderedAddMonoid E]
  [Module 𝕜 E] [SMulPosMono 𝕜 E]

/-- If every subset sum of `c` over `s` has absolute value at most `M`, then so has every sum
`∑ i ∈ s, f i • c i` with weights `0 ≤ f i ≤ 1`. -/
theorem abs_sum_smul_le_of_forall_subset {s : Finset ι} {f : ι → 𝕜} {c : ι → E} {M : E}
    (hf₀ : ∀ i ∈ s, 0 ≤ f i) (hf₁ : ∀ i ∈ s, f i ≤ 1)
    (h : ∀ t ⊆ s, |∑ i ∈ t, c i| ≤ M) : |∑ i ∈ s, f i • c i| ≤ M := by
  classical
  refine abs_le.2 ⟨(neg_le_of_abs_le (h _ (filter_subset (fun i ↦ c i < 0) s))).trans ?_,
    le_trans ?_ (le_of_abs_le (h _ (filter_subset (fun i ↦ 0 < c i) s)))⟩
  · rw [sum_filter]
    refine sum_le_sum fun i hi ↦ ?_
    split_ifs with hc
    · -- `f i • (-c i) ≤ -c i`, negated
      simpa only [smul_neg, neg_neg] using
        neg_le_neg (smul_le_of_le_one_left (neg_nonneg.2 hc.le) (hf₁ i hi))
    · exact smul_nonneg' (hf₀ i hi) (not_lt.1 hc)
  · rw [sum_filter]
    refine sum_le_sum fun i hi ↦ ?_
    split_ifs with hc
    · exact smul_le_of_le_one_left hc.le (hf₁ i hi)
    · -- `0 ≤ f i • (-c i)`, negated
      simpa only [smul_neg, neg_nonneg] using smul_nonneg' (hf₀ i hi) (neg_nonneg.2 (not_lt.1 hc))

end Module

section Ring

variable [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- If every rectangle sum `∑ i ∈ s', ∑ j ∈ t', w i j` with `s' ⊆ s` and `t' ⊆ t` has absolute
value at most `M`, then so has every sum `∑ i ∈ s, ∑ j ∈ t, f i * g j * w i j` with weights in
`[0, 1]`. -/
theorem abs_sum_sum_mul_mul_le_of_forall_subset {s : Finset ι} {t : Finset κ} {f : ι → R}
    {g : κ → R} {w : ι → κ → R} {M : R} (hf₀ : ∀ i ∈ s, 0 ≤ f i) (hf₁ : ∀ i ∈ s, f i ≤ 1)
    (hg₀ : ∀ j ∈ t, 0 ≤ g j) (hg₁ : ∀ j ∈ t, g j ≤ 1)
    (h : ∀ s' ⊆ s, ∀ t' ⊆ t, |∑ i ∈ s', ∑ j ∈ t', w i j| ≤ M) :
    |∑ i ∈ s, ∑ j ∈ t, f i * g j * w i j| ≤ M := by
  simp_rw [mul_assoc, ← mul_sum, ← smul_eq_mul]
  refine abs_sum_smul_le_of_forall_subset hf₀ hf₁ fun s' hs' ↦ ?_
  rw [sum_comm]
  simp_rw [← smul_sum]
  refine abs_sum_smul_le_of_forall_subset hg₀ hg₁ fun t' ht' ↦ ?_
  rw [sum_comm]
  exact h s' hs' t' ht'

end Ring

section CommRing

variable [CommRing R] [PartialOrder R] [IsOrderedRing R] [Fintype ι] [DecidableEq ι]

/-- Weights `w i ≤ 1` on `s` of total mass at most `#s`, on values `lam i` that are at least
`c ≥ 0` on `s`, satisfy `∑ i, w i * lam i + ∑ i ∉ s, (c - lam i) * w i ≤ ∑ i ∈ s, lam i`. When
moreover `0 ≤ w i` and `lam i ≤ c` off `s`, the correction term is nonnegative, so the weighted sum
itself is at most `∑ i ∈ s, lam i`. -/
theorem sum_mul_add_sum_compl_le {lam w : ι → R} {s : Finset ι} {c : R} (hc : 0 ≤ c)
    (hs : ∀ i ∈ s, c ≤ lam i) (hw : ∀ i ∈ s, w i ≤ 1) (hsum : ∑ i, w i ≤ #s) :
    ∑ i, w i * lam i + ∑ i ∈ sᶜ, (c - lam i) * w i ≤ ∑ i ∈ s, lam i := by
  have h1 : ∑ i ∈ s, (1 - w i) * c ≤ ∑ i ∈ s, (1 - w i) * lam i :=
    sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hs i hi) (sub_nonneg.2 (hw i hi))
  have h2 := sum_add_sum_compl s w
  have h3 := sum_add_sum_compl s fun i ↦ w i * lam i
  have h4 : ∑ i ∈ sᶜ, (c - lam i) * w i = c * ∑ i ∈ sᶜ, w i - ∑ i ∈ sᶜ, w i * lam i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h5 : ∑ i ∈ s, (1 - w i) * c = c * #s - c * ∑ i ∈ s, w i := by
    simp only [sub_mul, one_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
    ring
  have h6 : ∑ i ∈ s, (1 - w i) * lam i = ∑ i ∈ s, lam i - ∑ i ∈ s, w i * lam i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  linear_combination h1 + mul_le_mul_of_nonneg_left hsum hc - h3 + h4 - h5 + h6 + c * h2

end CommRing

/-- A nonempty finite set with weights strictly between `0` and `1` whose sum is a natural number
has at least two elements. -/
theorem Nonempty.nontrivial_of_sum_eq_natCast [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {s : Finset ι} {w : ι → R} (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i ∧ w i < 1) {k : ℕ}
    (hk : ∑ i ∈ s, w i = k) : s.Nontrivial := by
  obtain ⟨p, rfl⟩ | hs := hs.exists_eq_singleton_or_nontrivial
  · obtain ⟨h₀, h₁⟩ := hw p (mem_singleton_self p)
    rw [sum_singleton] at hk
    rw [hk] at h₀ h₁
    have : 0 < k := by exact_mod_cast h₀
    have : k < 1 := by exact_mod_cast h₁
    omega
  · exact hs

end Finset
