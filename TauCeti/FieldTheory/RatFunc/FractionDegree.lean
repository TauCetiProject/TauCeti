/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Degree

/-!
# When a fraction of polynomials has the largest possible map degree

Let `p` and `q ≠ 0` be polynomials over a field `k` of degree at most `N`. Homogenised in degree
`N`, they are two binary forms `P` and `Q` of degree `N`, and `[P : Q]` is the map `ℙ¹ → ℙ¹`
given by `p / q`. Its degree `RatFunc.mapDegree (p / q)` is at most `N`
(`RatFunc.mapDegree_div_le`), the defect coming from the common factors of `P` and `Q`. This file
proves that the map degree is `N` exactly when `P` and `Q` have no common factor
(`RatFunc.mapDegree_div_eq_iff`): `p` and `q` are coprime, and they do not both have degree less
than `N`, that is, `P` and `Q` do not both vanish at `∞`.

For a Weierstrass equation of weight `d` over `k[t]`, applied with `p = c₄³`, `q = Δ` and
`N = 12d`, this is the equality case of the bound `12d` on the degree of the functional
`j`-invariant.
-/

public section

open Polynomial

namespace RatFunc

variable {k : Type*} [Field k]

/-- **Fractions of full map degree.** Let `p` and `q ≠ 0` be polynomials of degree at most `N`.
The fraction `p / q` has map degree `N` exactly when `p` and `q` are coprime and the coefficient
of `t ^ N` of `p` or of `q` is nonzero: read as binary forms of degree `N`, `p` and `q` have no
common zero on `ℙ¹`. -/
theorem mapDegree_div_eq_iff {p q : k[X]} {N : ℕ} (hp : p.natDegree ≤ N) (hqN : q.natDegree ≤ N)
    (hq : q ≠ 0) :
    (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q).mapDegree = N ↔
      IsCoprime p q ∧ (p.coeff N ≠ 0 ∨ q.coeff N ≠ 0) := by
  refine ⟨fun h ↦ ⟨isCoprime_of_max_natDegree_le_mapDegree_div hq (h ▸ max_le hp hqN), ?_⟩,
    fun ⟨hcop, hN⟩ ↦ ?_⟩
  · -- reducing to lowest terms does not increase degrees, so `p` or `q` has degree `N`
    have hle : N ≤ max p.natDegree q.natDegree := h ▸ mapDegree_div_le p q
    by_cases hqd : q.natDegree = N
    · right
      rw [← hqd, coeff_natDegree]
      exact leadingCoeff_ne_zero.2 hq
    · have hpd : p.natDegree = N := by omega
      have hp0 : p ≠ 0 := by
        rintro rfl
        rw [natDegree_zero] at hpd
        omega
      left
      rw [← hpd, coeff_natDegree]
      exact leadingCoeff_ne_zero.2 hp0
  · rw [mapDegree_div_of_isCoprime hcop]
    refine le_antisymm (max_le hp hqN) ?_
    rcases hN with h | h
    · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
    · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

end RatFunc
