/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Conference

/-!
# The Hoffman–Singleton theorem

A strongly regular graph with parameters `(n, k, 0, 1)` that is not complete has `(n, k)` equal
to `(5, 2)`, `(10, 3)`, `(50, 7)` or `(3250, 57)`. These are the parameters of the Moore graphs
of diameter two: the pentagon, the Petersen graph, the Hoffman–Singleton graph
(`TauCeti.cycleGraph_five_isSRGWith`, `TauCeti.petersenGraph_isSRGWith`,
`TauCeti.hoffmanSingletonGraph_isSRGWith`), and a graph of degree `57` whose existence is
unknown.

The proof applies the rationality conditions. The parameter relation gives `n = k² + 1`. A
conference graph with `ℓ = 0` and `μ = 1` has `(n, k) = (5, 2)`. Otherwise the restricted
eigenvalues `r > s` are integers with `r + s = -1` and `r s = 1 - k`, so `k = r² + r + 1` and the
square root of the discriminant is `r - s = 2r + 1`. The multiplicity formula
`(f - g)(2r + 1) = k (k - 2)` then makes `2r + 1` divide `k (k - 2)`, and since
`16 k (k - 2) = (4k)(4k - 8) = ((2r + 1)² + 3)((2r + 1)² - 5)`, it divides `15`. So
`r ∈ {0, 1, 2, 7}`, where `r = 0` is the complete graph `K₂`, and `r = 1, 2, 7` give
`k = 3, 7, 57`.

## Main results

* `SimpleGraph.IsSRGWith.hoffman_singleton`: the Hoffman–Singleton theorem.

## References

* A. J. Hoffman and R. R. Singleton, On Moore graphs with diameters 2 and 3, *IBM Journal of
  Research and Development* 4 (1960), 497–504.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 9.1.5, p. 117 of the authors' version.
-/

public section

namespace SimpleGraph.IsSRGWith

open TauCeti

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}

/-- If `r ≥ 0` and `2r + 1` divides `k (k - 2)` for `k = r² + r + 1`, then `r ∈ {0, 1, 2, 7}`:
since `16 k (k - 2) = ((2r + 1)² + 3)((2r + 1)² - 5)`, the number `2r + 1` divides `15`. -/
private theorem eq_of_two_mul_add_one_dvd {r : ℤ} (hr : 0 ≤ r)
    (hdvd : 2 * r + 1 ∣ (r ^ 2 + r + 1) * (r ^ 2 + r + 1 - 2)) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 7 := by
  obtain ⟨c, hc⟩ := hdvd
  have h15 : 2 * r + 1 ∣ 15 :=
    ⟨(2 * r + 1) ^ 3 - 2 * (2 * r + 1) - 16 * c, by linear_combination -16 * hc⟩
  have : r ≤ 7 := by linarith [Int.le_of_dvd (by norm_num) h15]
  interval_cases r <;> omega

/-- In a noncomplete strongly regular graph with parameters `(n, k, 0, 1)` whose restricted
eigenvalues are integers `r > s`, we have `r ≥ 0`, `k = r² + r + 1`, and `2r + 1` divides
`k (k - 2)`. Indeed `r + s = -1` and `r s = 1 - k`, the square root of the discriminant is
`r - s = 2r + 1`, and the multiplicity formula reads `(f - g)(2r + 1) = k (k - 2)`. -/
private theorem two_mul_add_one_dvd (h : G.IsSRGWith n k 0 1) (htop : G ≠ ⊤) {r s : ℤ}
    (hr : (r : ℝ) = srgEigenvalueR k 0 1) (hs : (s : ℝ) = srgEigenvalueS k 0 1) :
    0 ≤ r ∧ (k : ℤ) = r ^ 2 + r + 1 ∧ 2 * r + 1 ∣ (k : ℤ) * (k - 2) := by
  have hk1 : 1 ≤ k := h.le_of_ne_top htop
  have hsum : r + s = -1 := by
    have : (r : ℝ) + s = -1 := by
      rw [hr, hs, srgEigenvalueR_add_srgEigenvalueS]
      push_cast
      ring
    exact_mod_cast this
  have hprod : r * s = 1 - k := by
    have : (r : ℝ) * s = 1 - k := by
      rw [hr, hs, srgEigenvalueR_mul_srgEigenvalueS (srgDiscriminant_nonneg hk1)]
      push_cast
      ring
    exact_mod_cast this
  have hsr : s < r := by
    have := h.srgEigenvalueS_lt_srgEigenvalueR htop (h.ne_bot one_pos htop)
    rw [← hr, ← hs] at this
    exact_mod_cast this
  have hs' : s = -1 - r := by omega
  refine ⟨by omega, by rw [hs'] at hprod; linear_combination hprod, ?_⟩
  have hsqrt : √(srgDiscriminant k 0 1) = 2 * r + 1 := by
    rw [← srgEigenvalueR_sub_srgEigenvalueS, ← hr, ← hs, hs']
    push_cast
    ring
  have hdiff :=
    h.adjEigenMultiplicity_srgEigenvalueR_sub_adjEigenMultiplicity_srgEigenvalueS_mul_sqrt
      one_pos htop
  rw [hsqrt] at hdiff
  -- The parameter relation `k (k - 1) = n - k - 1` gives `n = k² + 1`.
  have hn : (n : ℝ) = k ^ 2 + 1 := by
    have := h.param_eq_cast (R := ℝ) (by have := h.two_mul_sub_add_two_le_of_ne_top htop; omega)
    push_cast at this
    linear_combination -this
  refine ⟨(G.adjEigenMultiplicity (srgEigenvalueR k 0 1) : ℤ) -
    G.adjEigenMultiplicity (srgEigenvalueS k 0 1), ?_⟩
  push_cast at hdiff
  exact_mod_cast (by linear_combination -hdiff - hn :
    (k : ℝ) * (k - 2) = (2 * r + 1) * ((G.adjEigenMultiplicity (srgEigenvalueR k 0 1) : ℝ) -
      G.adjEigenMultiplicity (srgEigenvalueS k 0 1)))

/-- **The Hoffman–Singleton theorem.** A strongly regular graph with parameters `(n, k, 0, 1)`
that is not complete has `(n, k)` equal to `(5, 2)`, `(10, 3)`, `(50, 7)` or `(3250, 57)`. -/
theorem hoffman_singleton (h : G.IsSRGWith n k 0 1) (htop : G ≠ ⊤) :
    (n = 5 ∧ k = 2) ∨ (n = 10 ∧ k = 3) ∨ (n = 50 ∧ k = 7) ∨ (n = 3250 ∧ k = 57) := by
  have hkn := h.two_mul_sub_add_two_le_of_ne_top htop
  have hn : n = k ^ 2 + 1 := by
    have hparam := h.param_eq_cast (R := ℤ) (by omega)
    push_cast at hparam
    exact_mod_cast (by linear_combination -hparam : (n : ℤ) = k ^ 2 + 1)
  rcases h.conference_or_integral htop with ⟨hn5, hk2, -⟩ | ⟨r, s, hr, hs⟩
  · left
    omega
  obtain ⟨hr0, hk, hdvd⟩ := h.two_mul_add_one_dvd htop hr hs
  rw [hk] at hdvd
  -- `r = 0` gives `k = 1` and `n = 2`, the complete graph `K₂`; the others give `k = 3, 7, 57`.
  have hkN : k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
    rcases eq_of_two_mul_add_one_dvd hr0 hdvd with rfl | rfl | rfl | rfl <;> norm_num at hk <;>
      omega
  rcases hkN with rfl | rfl | rfl | rfl <;> omega

end SimpleGraph.IsSRGWith
