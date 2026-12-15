/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Multiplicity

import Mathlib.NumberTheory.Real.Irrational

/-!
# Conference graphs and integral eigenvalues

Let `G` be a strongly regular graph with parameters `(n, k, ℓ, μ)` that is not complete and has
`0 < μ`, and let `f` and `g` be the multiplicities of its restricted eigenvalues `r > s`. The
multiplicity formulas say `(f - g) √Δ = -(2k + (n - 1)(ℓ - μ))`, where
`Δ = (ℓ - μ)² + 4(k - μ)`. This leaves two cases.

* If `f = g`, then `(μ - ℓ)(n - 1) = 2k` with `0 < k < n - 1`, which forces `μ - ℓ = 1` and
  `n - 1 = 2k`; the parameter relation then gives `k = 2μ`. So `G` is a *conference graph*, with
  parameters `(4μ + 1, 2μ, μ - 1, μ)`. Conversely these parameters give `f = g`, and then
  `f = g = 2μ`.
* If `f ≠ g`, then `√Δ` is rational, so the integer `Δ` is a perfect square and `r`, `s` are
  integers.

When `μ = 0` (and `G` is not complete) the multiplicity formulas fail, but the parameter relation
`k (k - ℓ - 1) = 0` gives `k = 0` or `ℓ = k - 1`, so `Δ` is `ℓ²` or `(k + 1)²` and `r`, `s` are
again integers. So every noncomplete strongly regular graph is a conference graph or has integral
restricted eigenvalues.

These are the rationality conditions on the parameters of a strongly regular graph. They are the
input of the Hoffman–Singleton theorem on Moore graphs of diameter two.

## Main results

* `TauCeti.exists_int_eq_srgEigenvalues_iff_isSquare`: the restricted eigenvalues are integers
  exactly when the integer `(ℓ - μ)² + 4(k - μ)` is a perfect square (for `0 ≤ Δ`).
* `IsSRGWith.adjEigenMultiplicity_srgEigenvalueR_eq_adjEigenMultiplicity_srgEigenvalueS_iff`
  (the half case): the two restricted multiplicities agree exactly for conference parameters.
* `SimpleGraph.IsSRGWith.adjEigenMultiplicity_srgEigenvalueR_eq_two_mul`,
  `SimpleGraph.IsSRGWith.adjEigenMultiplicity_srgEigenvalueS_eq_two_mul`: a conference graph
  has `f = g = 2μ`.
* `SimpleGraph.IsSRGWith.conference_or_integral`: a noncomplete strongly regular graph is a
  conference graph, or its restricted eigenvalues are integers.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 9.1.3 (iv) and §9.1.6, p. 116 of the authors' version.
-/

public section

namespace TauCeti

variable {k ℓ μ : ℕ}

/-- The discriminant `srgDiscriminant k ℓ μ` is the cast of the integer `(ℓ - μ)² + 4(k - μ)`. -/
theorem srgDiscriminant_eq_intCast :
    srgDiscriminant k ℓ μ = ((((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) : ℤ) : ℝ) := by
  rw [srgDiscriminant_def]
  push_cast
  ring

/-- For a nonnegative discriminant, the two restricted eigenvalues `srgEigenvalueR k ℓ μ` and
`srgEigenvalueS k ℓ μ` are integers exactly when the integer discriminant `(ℓ - μ)² + 4(k - μ)` is
a perfect square. -/
theorem exists_int_eq_srgEigenvalues_iff_isSquare (hΔ : 0 ≤ srgDiscriminant k ℓ μ) :
    (∃ r s : ℤ, (r : ℝ) = srgEigenvalueR k ℓ μ ∧ (s : ℝ) = srgEigenvalueS k ℓ μ) ↔
      IsSquare (((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ)) := by
  constructor
  · rintro ⟨r, s, hr, hs⟩
    -- `r - s = √Δ`, so `Δ = (r - s)²`.
    refine ⟨r - s, ?_⟩
    have hsqrt : ((r - s : ℤ) : ℝ) = √(srgDiscriminant k ℓ μ) := by
      push_cast
      rw [hr, hs, srgEigenvalueR_sub_srgEigenvalueS]
    have hsq := Real.mul_self_sqrt hΔ
    rw [← hsqrt, srgDiscriminant_eq_intCast] at hsq
    exact_mod_cast hsq.symm
  · rintro ⟨m, hm⟩
    -- Write `d = ℓ - μ`. Since `|m|² - d² = 4(k - μ)` is even, `|m| - d` and `|m| + d` are
    -- both even, so `r = (d + |m|)/2` and `s = (d - |m|)/2` are integers.
    set d : ℤ := (ℓ : ℤ) - μ with hd
    obtain ⟨t, ht⟩ : Even (|m| - d) := by
      have hprod : (|m| - d) * (|m| + d) = 2 * (2 * ((k : ℤ) - μ)) := by
        linear_combination abs_mul_abs_self m - hm
      rcases Int.even_mul.1 (hprod ▸ even_two_mul _) with hev | hev
      · exact hev
      · rw [show |m| - d = |m| + d - 2 * d by ring]
        exact hev.sub (even_two_mul d)
    have hsqrt : √(srgDiscriminant k ℓ μ) = d + 2 * t := by
      rw [srgDiscriminant_eq_intCast, hm, Int.cast_mul, Real.sqrt_mul_self_eq_abs,
        ← Int.cast_abs]
      exact_mod_cast (by linear_combination ht : |m| = d + 2 * t)
    refine ⟨d + t, -t, ?_, ?_⟩
    · rw [srgEigenvalueR_def, hsqrt, hd]
      push_cast
      ring
    · rw [srgEigenvalueS_def, hsqrt, hd]
      push_cast
      ring

end TauCeti

namespace SimpleGraph.IsSRGWith

open TauCeti

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- For a noncomplete strongly regular graph with `0 < μ`, the quantity
`2k + (n - 1)(ℓ - μ)` vanishes exactly for conference parameters `(4μ + 1, 2μ, μ - 1, μ)`. -/
private theorem two_mul_add_eq_zero_iff (h : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (htop : G ≠ ⊤) :
    2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) = 0 ↔ n = 4 * μ + 1 ∧ k = 2 * μ ∧ ℓ + 1 = μ := by
  have hμk := h.le_of_ne_top htop
  have hkn : k + 2 ≤ n := by
    have := h.two_mul_sub_add_two_le_of_ne_top htop
    omega
  have hparam := h.param_eq_cast (R := ℤ) (by omega)
  constructor
  · intro hc
    -- `(μ - ℓ)(n - 1) = 2k` with `0 < 2k < 2(n - 1)` forces `μ - ℓ = 1` and `n - 1 = 2k`.
    have hkpos : (0 : ℤ) < k := by exact_mod_cast hμ.trans_le hμk
    have hn1 : (k : ℤ) + 2 ≤ n := by omega
    have hx : (μ : ℤ) - ℓ = 1 := by
      rcases lt_trichotomy ((μ : ℤ) - ℓ) 1 with hlt | heq | hgt
      · nlinarith [hn1]
      · exact heq
      · nlinarith [hn1]
    have hn : (n : ℤ) = 2 * k + 1 := by linear_combination -hc - ((n : ℤ) - 1) * hx
    -- The parameter relation `k (k - ℓ - 1) = (n - k - 1) μ` now reads `k (k - 2μ) = 0`.
    have hk : (k : ℤ) = 2 * μ := by
      have hk0 : (k : ℤ) * ((k : ℤ) - 2 * μ) = 0 := by
        linear_combination hparam - (k : ℤ) * hx + (μ : ℤ) * hn
      have := (mul_eq_zero.1 hk0).resolve_left hkpos.ne'
      linear_combination this
    omega
  · rintro ⟨hn, hk, hℓ⟩
    subst hn hk hℓ
    push_cast
    ring

/-- **The half case.** For a noncomplete strongly regular graph with `0 < μ`, the two restricted
eigenvalues have the same multiplicity exactly when the graph is a conference graph, that is,
has parameters `(4μ + 1, 2μ, μ - 1, μ)`. -/
theorem adjEigenMultiplicity_srgEigenvalueR_eq_adjEigenMultiplicity_srgEigenvalueS_iff
    (h : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (htop : G ≠ ⊤) :
    G.adjEigenMultiplicity (srgEigenvalueR k ℓ μ) =
        G.adjEigenMultiplicity (srgEigenvalueS k ℓ μ) ↔
      n = 4 * μ + 1 ∧ k = 2 * μ ∧ ℓ + 1 = μ := by
  rw [← h.two_mul_add_eq_zero_iff hμ htop]
  have hdiff :=
    h.adjEigenMultiplicity_srgEigenvalueR_sub_adjEigenMultiplicity_srgEigenvalueS_mul_sqrt hμ htop
  constructor
  · intro hfg
    rw [hfg, sub_self, zero_mul, eq_comm, neg_eq_zero] at hdiff
    exact_mod_cast hdiff
  · intro hc
    -- Since `√Δ > 0`, the product `(f - g) √Δ = -(2k + (n - 1)(ℓ - μ)) = 0` forces `f = g`.
    have hsqrt : 0 < √(srgDiscriminant k ℓ μ) := Real.sqrt_pos.2
      (srgDiscriminant_pos (h.le_of_ne_top htop) (h.lt_of_ne_bot (h.ne_bot hμ htop)))
    have hc' : 2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ) = 0 := by exact_mod_cast hc
    rw [hc', neg_zero] at hdiff
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hsqrt.ne')

/-- A conference graph, a strongly regular graph with parameters `(4μ + 1, 2μ, μ - 1, μ)`, has
both restricted multiplicities equal to `2μ`. Here `n = 4μ + 1` follows from the parameter
relation on a nonempty vertex type, and the graph is not complete since `2μ < 4μ`. -/
private theorem adjEigenMultiplicity_eq_two_mul [Nonempty V] (h : G.IsSRGWith n k ℓ μ)
    (hk : k = 2 * μ) (hℓ : ℓ + 1 = μ) :
    G.adjEigenMultiplicity (srgEigenvalueR k ℓ μ) = 2 * μ ∧
      G.adjEigenMultiplicity (srgEigenvalueS k ℓ μ) = 2 * μ := by
  have hμ : 0 < μ := by omega
  have hn : n = 4 * μ + 1 := by
    have hparam := h.param_eq_cast (R := ℤ) (h.card ▸ Fintype.card_pos)
    have hμ' : (μ : ℤ) ≠ 0 := by exact_mod_cast hμ.ne'
    have hx : (μ : ℤ) * ((n : ℤ) - 4 * μ - 1) = 0 := by
      rw [show (k : ℤ) = 2 * μ by omega, show (ℓ : ℤ) = μ - 1 by omega] at hparam
      linear_combination -hparam
    have := (mul_eq_zero.1 hx).resolve_left hμ'
    omega
  have htop : G ≠ ⊤ := by
    obtain ⟨v⟩ := ‹Nonempty V›
    intro hG
    have hv : G.IsUniversal v := fun w hw ↦ by rw [hG]; exact hw
    have := (G.degree_eq_card_sub_one v).2 hv
    rw [h.regular v, h.card] at this
    omega
  have hfg := (h.adjEigenMultiplicity_srgEigenvalueR_eq_adjEigenMultiplicity_srgEigenvalueS_iff
    hμ htop).2 ⟨hn, hk, hℓ⟩
  have hsum :=
    h.adjEigenMultiplicity_srgEigenvalueR_add_adjEigenMultiplicity_srgEigenvalueS hμ htop
  rw [hfg, hn] at hsum
  have hg : G.adjEigenMultiplicity (srgEigenvalueS k ℓ μ) = 2 * μ := by
    have : (G.adjEigenMultiplicity (srgEigenvalueS k ℓ μ) : ℝ) = 2 * μ := by
      push_cast at hsum
      linear_combination hsum / 2
    exact_mod_cast this
  exact ⟨hfg.trans hg, hg⟩

/-- A conference graph, a strongly regular graph with parameters `(4μ + 1, 2μ, μ - 1, μ)`, has
larger restricted eigenvalue of multiplicity `2μ`. The vertex count `4μ + 1` is not assumed: it
follows from the parameter relation on a nonempty vertex type. -/
theorem adjEigenMultiplicity_srgEigenvalueR_eq_two_mul [Nonempty V] (h : G.IsSRGWith n k ℓ μ)
    (hk : k = 2 * μ) (hℓ : ℓ + 1 = μ) :
    G.adjEigenMultiplicity (srgEigenvalueR k ℓ μ) = 2 * μ :=
  (h.adjEigenMultiplicity_eq_two_mul hk hℓ).1

/-- A conference graph, a strongly regular graph with parameters `(4μ + 1, 2μ, μ - 1, μ)`, has
smaller restricted eigenvalue of multiplicity `2μ`. The vertex count `4μ + 1` is not assumed: it
follows from the parameter relation on a nonempty vertex type. -/
theorem adjEigenMultiplicity_srgEigenvalueS_eq_two_mul [Nonempty V] (h : G.IsSRGWith n k ℓ μ)
    (hk : k = 2 * μ) (hℓ : ℓ + 1 = μ) :
    G.adjEigenMultiplicity (srgEigenvalueS k ℓ μ) = 2 * μ :=
  (h.adjEigenMultiplicity_eq_two_mul hk hℓ).2

/-- A noncomplete strongly regular graph with `μ = 0` has a square integer discriminant
`(ℓ - μ)² + 4(k - μ)`: it is `ℓ²` if `k = 0`, and otherwise the parameter relation
`k (k - ℓ - 1) = 0` gives `ℓ = k - 1` and the discriminant `(k + 1)²`. -/
private theorem isSquare_of_eq_zero (h : G.IsSRGWith n k ℓ μ) (hμ : μ = 0) (htop : G ≠ ⊤) :
    IsSquare (((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ)) := by
  subst hμ
  obtain ⟨v, -, -, -⟩ := ne_top_iff_exists_not_adj.1 htop
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨ℓ, by push_cast; ring⟩
  have hbot : G ≠ ⊥ := by
    rintro rfl
    rw [← h.regular v, (degree_eq_zero _ _).2 IsIsolated.bot] at hk
    exact hk.false
  have hℓk := h.lt_of_ne_bot hbot
  have hparam := h.param_eq G (h.card ▸ Fintype.card_pos_iff.2 ⟨v⟩)
  rw [mul_zero, mul_eq_zero] at hparam
  obtain rfl : k = ℓ + 1 := by omega
  exact ⟨ℓ + 2, by push_cast; ring⟩

/-- **Conference graphs and integral eigenvalues.** A strongly regular graph that is not complete
is a conference graph, with parameters `(4μ + 1, 2μ, μ - 1, μ)`, or its restricted eigenvalues
`r = srgEigenvalueR k ℓ μ` and `s = srgEigenvalueS k ℓ μ` are integers. When `μ = 0` the
restricted eigenvalues are always integers. -/
theorem conference_or_integral (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤) :
    (n = 4 * μ + 1 ∧ k = 2 * μ ∧ ℓ + 1 = μ) ∨
      ∃ r s : ℤ, (r : ℝ) = srgEigenvalueR k ℓ μ ∧ (s : ℝ) = srgEigenvalueS k ℓ μ := by
  have hμk := h.le_of_ne_top htop
  rw [or_iff_not_imp_left, exists_int_eq_srgEigenvalues_iff_isSquare (srgDiscriminant_nonneg hμk)]
  intro hconf
  rcases Nat.eq_zero_or_pos μ with hμ | hμ
  · exact h.isSquare_of_eq_zero hμ htop
  -- Otherwise `f ≠ g`, and `√Δ = -(2k + (n - 1)(ℓ - μ)) / (f - g)` is rational, so `Δ` is a square.
  rw [← h.adjEigenMultiplicity_srgEigenvalueR_eq_adjEigenMultiplicity_srgEigenvalueS_iff hμ htop]
    at hconf
  by_contra hsq
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg
    (add_nonneg (sq_nonneg ((ℓ : ℤ) - μ)) (by omega))).2 hsq
  rw [← srgDiscriminant_eq_intCast] at hirr
  have hfg : (G.adjEigenMultiplicity (srgEigenvalueR k ℓ μ) : ℝ) -
      G.adjEigenMultiplicity (srgEigenvalueS k ℓ μ) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast hconf)
  refine hirr.ne_rational (-(2 * k + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ)))
    ((G.adjEigenMultiplicity (srgEigenvalueR k ℓ μ) : ℤ) -
      G.adjEigenMultiplicity (srgEigenvalueS k ℓ μ)) ?_
  push_cast
  rw [eq_div_iff hfg]
  linear_combination
    h.adjEigenMultiplicity_srgEigenvalueR_sub_adjEigenMultiplicity_srgEigenvalueS_mul_sqrt hμ htop

end SimpleGraph.IsSRGWith
