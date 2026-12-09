/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Multiplicity

/-!
# The Hoffman–Singleton theorem

A strongly regular graph with parameters `(n, k, 0, 1)`, that is, a `k`-regular graph on `n`
vertices without triangles in which every pair of distinct nonadjacent vertices has exactly one
common neighbour, is either complete
or has `(n, k)` equal to `(5, 2)`, `(10, 3)`, `(50, 7)` or `(3250, 57)`. The noncomplete graphs
with these parameters are the Moore graphs of diameter two (Brouwer–Haemers, Theorem 9.1.5). The
first three cases are realised by the pentagon, the Petersen graph and the Hoffman–Singleton graph
(`TauCeti.cycleGraph_five_isSRGWith`, `TauCeti.petersenGraph_isSRGWith` and
`TauCeti.hoffmanSingletonGraph_isSRGWith`); whether a graph with parameters `(3250, 57, 0, 1)`
exists is open.

## Main results

* `SimpleGraph.IsSRGWith.hoffman_singleton`: a noncomplete strongly regular graph with parameters
  `(n, k, 0, 1)` has `(n, k) ∈ {(5, 2), (10, 3), (50, 7), (3250, 57)}`.

## Proof

By `SimpleGraph.IsSRGWith.conference_or_integral` the graph is either a conference graph, and
then `(n, k) = (5, 2)`, or its parameter roots `r` and `s` are integers. In the second case
`r + s = -1` and `r s = 1 - k`, so `k = r² + r + 1`, and the parameter relation gives
`n = 1 + k²`. With `√Δ = r - s = 2r + 1`, the multiplicity formula of
`SimpleGraph.IsSRGWith.adjEigenMultiplicity_spec` becomes `k² - 2k = (2r + 1)(2f - k²)`, so
`2r + 1` divides `k (k - 2)`. Since `4k = (2r + 1)² + 3`, it follows that
`16 k (k - 2) = (2r + 1)⁴ - 2 (2r + 1)² - 15`, so `2r + 1` divides `15`, and `r ∈ {0, 1, 2, 7}`.
The value `r = 0` gives the complete graph `K₂`, and `r = 1, 2, 7` give `k = 3, 7, 57`.

## References

* A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res.
  Develop. 4 (1960), 497–504.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 9.1.5, p. 117.
-/

public section

open TauCeti

namespace SimpleGraph.IsSRGWith

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}

/-- For a noncomplete strongly regular graph with parameters `(n, k, 0, 1)` whose larger
parameter root `r` is an integer, `k = r² + r + 1`, `n = 1 + k²` and the multiplicity
formula gives `2r + 1 ∣ k (k - 2)`. -/
private theorem dvd_of_srgEigenvalueR_eq (h : G.IsSRGWith n k 0 1) (htop : G ≠ ⊤) {a : ℤ}
    (ha : (a : ℝ) = srgEigenvalueR k 0 1) :
    0 ≤ a ∧ (k : ℤ) = a ^ 2 + a + 1 ∧ (n : ℤ) = 1 + k ^ 2 ∧ 2 * a + 1 ∣ (k : ℤ) * (k - 2) := by
  have hkn := h.two_mul_sub_add_two_le_of_ne_top htop
  have hΔ := h.srgDiscriminant_pos one_pos htop
  -- `s = -1 - r` is an integer too; `r s = 1 - k` and `r - s = √Δ > 0`.
  obtain ⟨b, hb'⟩ : ∃ b : ℤ, b = -1 - a := ⟨_, rfl⟩
  have hb : (b : ℝ) = srgEigenvalueS k 0 1 := by
    have := srgEigenvalueR_add_srgEigenvalueS (k := k) (ℓ := 0) (μ := 1)
    push_cast [hb', ha] at this ⊢
    linarith only [this]
  have hk : (k : ℤ) = a ^ 2 + a + 1 := by
    have := srgEigenvalueR_mul_srgEigenvalueS hΔ.le
    rw [← ha, ← hb] at this
    have : a * b = 1 - k := by exact_mod_cast this
    rw [hb'] at this
    linear_combination this
  have hsqrt : √(srgDiscriminant k 0 1) = ((a - b : ℤ) : ℝ) := by
    rw [← srgEigenvalueR_sub_srgEigenvalueS, ← ha, ← hb, Int.cast_sub]
  have hn : (n : ℤ) = 1 + k ^ 2 := by
    have := h.param_eq_cast (R := ℤ) (by omega)
    push_cast at this
    linear_combination -this
  refine ⟨?_, hk, hn, ?_⟩
  · have : (0 : ℝ) < ((a - b : ℤ) : ℝ) := hsqrt ▸ Real.sqrt_pos.2 hΔ
    have : 0 < a - b := by exact_mod_cast this
    omega
  · -- The multiplicity `f` of `r` satisfies `k² - 2k = (2r + 1)(2f - k²)`.
    obtain ⟨-, hf, -⟩ := h.adjEigenMultiplicity_spec one_pos htop
    rw [hsqrt] at hf
    have hf' : 2 * (G.adjEigenMultiplicity (srgEigenvalueR k 0 1) : ℤ) * (a - b) =
        ((n : ℤ) - 1) * (a - b) - (2 * k + ((n : ℤ) - 1) * (0 - 1)) := by
      exact_mod_cast hf
    refine ⟨2 * G.adjEigenMultiplicity (srgEigenvalueR k 0 1) - k ^ 2, ?_⟩
    rw [hb', hn] at hf'
    linear_combination -hf'

/-- **The Hoffman–Singleton theorem.** A strongly regular graph with parameters `(n, k, 0, 1)`
that is not complete has `(n, k)` equal to `(5, 2)`, `(10, 3)`, `(50, 7)` or `(3250, 57)`. -/
theorem hoffman_singleton (h : G.IsSRGWith n k 0 1) (htop : G ≠ ⊤) :
    (n = 5 ∧ k = 2) ∨ (n = 10 ∧ k = 3) ∨ (n = 50 ∧ k = 7) ∨ (n = 3250 ∧ k = 57) := by
  have hn : 1 < n := by
    obtain ⟨v, w, hvw, -⟩ := ne_top_iff_exists_not_adj.1 htop
    rw [← h.card]
    exact Fintype.one_lt_card_iff.2 ⟨v, w, hvw⟩
  rcases h.conference_or_integral hn with ⟨hn, hk, -⟩ | ⟨a, -, ha, -⟩
  · omega
  right
  obtain ⟨ha0, hk, hn, ⟨c, hc⟩⟩ := h.dvd_of_srgEigenvalueR_eq htop ha
  -- Since `4k = (2r + 1)² + 3`, the divisor `2r + 1` of `k (k - 2)` divides `15`.
  have h15 : 2 * a + 1 ∣ 15 := by
    refine ⟨(2 * a + 1) ^ 3 - 2 * (2 * a + 1) - 16 * c, ?_⟩
    linear_combination (-16) * hc + (16 * ((k : ℤ) + a ^ 2 + a + 1) - 32) * hk
  have ha7 : a ≤ 7 := by
    have := Int.le_of_dvd (by norm_num) h15
    omega
  have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 7 := by
    interval_cases a <;> revert h15 <;> decide
  -- `r = 0` gives `K₂`, which is complete.
  have hkn : (k : ℤ) + 2 ≤ n := by
    have := h.two_mul_sub_add_two_le_of_ne_top htop
    omega
  rcases hcases with rfl | rfl | rfl | rfl <;> norm_num at hk <;> rw [hk] at hn hkn <;>
    norm_num at hn hkn <;> omega

end SimpleGraph.IsSRGWith
