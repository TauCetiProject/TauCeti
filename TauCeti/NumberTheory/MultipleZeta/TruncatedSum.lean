/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MultipleZeta.Basic

/-!
# Truncated multiple zeta sums

The *truncated multiple zeta sum* of an index `k = [k₁, …, k_r]` at the bound `N` is the finite sum
```text
ζ_N(k) = ∑_{N ≥ n₁ > ⋯ > n_r > 0} n₁^(-k₁) ⋯ n_r^(-k_r)
```
over the strictly decreasing tuples of positive integers bounded by `N`. It is defined for every
index, with no convergence hypothesis, and satisfies the recursion
`ζ_{N+1}(a :: u) = ζ_N(a :: u) + (N + 1)^(-a) ζ_N(u)` obtained by splitting off the terms whose
largest variable is `N + 1`. For an admissible index the truncated sums converge to the multiple
zeta value `ζ(k)`.

## Main definitions

* `TauCeti.MultipleZeta.truncatedTuples N r`: the strictly decreasing `r`-tuples of positive
  integers bounded by `N`.
* `TauCeti.MultipleZeta.truncatedSum N k`: the truncated multiple zeta sum
  `ζ_N(k) = ∑_{N ≥ n₁ > ⋯ > n_r > 0} ∏ n_i^(-k_i)`.

## Main statements

* `TauCeti.MultipleZeta.truncatedSum_succ_cons`: the recursion
  `ζ_{N+1}(a :: u) = ζ_N(a :: u) + (N + 1)^(-a) ζ_N(u)`.
* `TauCeti.MultipleZeta.tendsto_truncatedSum`: for an admissible index, `ζ_N(k) → ζ(k)`.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §1.
* M. E. Hoffman, *The algebra of multiple harmonic series*, J. Algebra 194 (1997), 477–495.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

namespace MultipleZeta

open Classical in
/-- The strictly decreasing `r`-tuples `N ≥ n₀ > n₁ > ⋯ > n_{r-1} > 0` of positive integers
bounded by `N`: the summation range of the truncated multiple zeta sum. -/
def truncatedTuples (N r : ℕ) : Finset (Fin r → ℕ) :=
  {n ∈ Fintype.piFinset fun _ ↦ Finset.Iic N | n ∈ descendingTuples r}

@[simp]
theorem mem_truncatedTuples {N r : ℕ} {n : Fin r → ℕ} :
    n ∈ truncatedTuples N r ↔ n ∈ descendingTuples r ∧ ∀ i, n i ≤ N := by
  simp [truncatedTuples, and_comm]

/-- The only tuple of length `0` is the empty tuple. -/
@[simp]
theorem truncatedTuples_zero_right (N : ℕ) : truncatedTuples N 0 = {Fin.elim0} := by
  ext n
  simp [Subsingleton.elim n Fin.elim0, Subsingleton.strictAnti]

/-- There are no nonempty strictly decreasing tuples of positive integers bounded by `0`. -/
@[simp]
theorem truncatedTuples_zero_succ (r : ℕ) : truncatedTuples 0 (r + 1) = ∅ := by
  ext n
  simp only [mem_truncatedTuples, mem_descendingTuples, Finset.notMem_empty, iff_false]
  rintro ⟨⟨hpos, -⟩, hle⟩
  exact (hpos 0).ne' (Nat.le_zero.mp (hle 0))

/-- Splitting `truncatedTuples (N + 1) (r + 1)` according to whether the first entry is `N + 1`. -/
private theorem sum_truncatedTuples_succ_succ (N r : ℕ) (f : (Fin (r + 1) → ℕ) → ℝ) :
    ∑ n ∈ truncatedTuples (N + 1) (r + 1), f n =
      ∑ n ∈ truncatedTuples N (r + 1), f n + ∑ t ∈ truncatedTuples N r, f (Fin.cons (N + 1) t) := by
  let e : (Fin r → ℕ) ↪ (Fin (r + 1) → ℕ) :=
    ⟨fun t ↦ Fin.cons (N + 1) t, Fin.cons_right_injective (α := fun _ ↦ ℕ) (N + 1)⟩
  have hdisj : Disjoint (truncatedTuples N (r + 1)) ((truncatedTuples N r).map e) := by
    refine Finset.disjoint_left.mpr fun n hn hn' ↦ ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hn'
    simpa [e] using (mem_truncatedTuples.mp hn).2 0
  rw [show ∑ t ∈ truncatedTuples N r, f (Fin.cons (N + 1) t) = ∑ n ∈ (truncatedTuples N r).map e,
    f n from (Finset.sum_map _ e f).symm, ← Finset.sum_disjUnion hdisj]
  refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_disjUnion, Finset.mem_map, mem_truncatedTuples]
  constructor
  · rintro ⟨hn, hle⟩
    rcases (hle 0).lt_or_eq with h | h
    · exact .inl ⟨hn, fun i ↦ ((mem_descendingTuples.mp hn).2.antitone (Fin.zero_le i)).trans
        (Nat.le_of_lt_succ h)⟩
    · have hcons : Fin.cons (N + 1) (Fin.tail n) = n := h ▸ Fin.cons_self_tail n
      rw [← hcons] at hn
      obtain ⟨-, hlt, ht⟩ := cons_mem_descendingTuples.mp hn
      exact .inr ⟨Fin.tail n, ⟨ht, fun i ↦ Nat.le_of_lt_succ (hlt i)⟩, hcons⟩
  · rintro (⟨hn, hle⟩ | ⟨t, ⟨ht, hle⟩, rfl⟩)
    · exact ⟨hn, fun i ↦ (hle i).trans N.le_succ⟩
    · refine ⟨cons_mem_descendingTuples.mpr ⟨N.succ_pos, fun i ↦ Nat.lt_succ_of_le (hle i), ht⟩,
        fun i ↦ ?_⟩
      cases i using Fin.cases with
      | zero => simp [e]
      | succ i => simpa [e] using (hle i).trans N.le_succ

/-- The *truncated multiple zeta sum* `ζ_N(k) = ∑_{N ≥ n₁ > ⋯ > n_r > 0} ∏ i, n_i ^ (-k_i)`, the
finite partial sum of the multiple zeta series of `k` over the tuples bounded by `N`. -/
def truncatedSum (N : ℕ) (k : List ℕ) : ℝ := ∑ n ∈ truncatedTuples N k.length, term k n

theorem truncatedSum_def (N : ℕ) (k : List ℕ) :
    truncatedSum N k = ∑ n ∈ truncatedTuples N k.length, term k n :=
  (rfl)

@[simp]
theorem truncatedSum_nil (N : ℕ) : truncatedSum N [] = 1 := by
  simp [truncatedSum_def]

@[simp]
theorem truncatedSum_zero_cons (a : ℕ) (u : List ℕ) : truncatedSum 0 (a :: u) = 0 := by
  simp [truncatedSum_def]

/-- Splitting off the terms whose largest variable is `N + 1`:
`ζ_{N+1}(a :: u) = ζ_N(a :: u) + (N + 1)^(-a) ζ_N(u)`. -/
theorem truncatedSum_succ_cons (N a : ℕ) (u : List ℕ) :
    truncatedSum (N + 1) (a :: u) =
      truncatedSum N (a :: u) + (((N + 1 : ℕ) : ℝ) ^ a)⁻¹ * truncatedSum N u := by
  rw [truncatedSum_def, truncatedSum_def, truncatedSum_def, Finset.mul_sum]
  -- `(a :: u).length` reduces to `u.length + 1`, the shape of the splitting lemma.
  refine (sum_truncatedTuples_succ_succ N u.length (term (a :: u))).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [term_cons, Fin.cons_zero, Fin.tail_cons]

/-- The truncated sums of an admissible index converge to its multiple zeta value. -/
theorem tendsto_truncatedSum {k : List ℕ} (hk : Admissible k) :
    Tendsto (fun N ↦ truncatedSum N k) atTop (𝓝 (multipleZeta k)) := by
  have h : Tendsto (fun s ↦ ∑ n ∈ s, (descendingTuples k.length).indicator (term k) n) atTop
      (𝓝 (multipleZeta k)) :=
    hasSum_subtype_iff_indicator.mp (hasSum_multipleZeta hk)
  have hT : Tendsto (fun N ↦ Fintype.piFinset fun _ : Fin k.length ↦ Finset.Iic N) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun (N M : ℕ) hNM ↦ Fintype.piFinset_subset _ _ fun _ ↦ Finset.Iic_subset_Iic.mpr hNM)
      fun n ↦ ⟨Finset.univ.sup n, Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_Iic.mpr (Finset.le_sup (Finset.mem_univ i))⟩
  refine (h.comp hT).congr fun N ↦ ?_
  rw [Function.comp_apply, truncatedSum_def, truncatedTuples, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n ∈ descendingTuples k.length <;> simp [hn]

end MultipleZeta

end TauCeti
