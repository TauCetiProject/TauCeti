/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.NormInnerSq
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Equiangular.Neumann

/-!
# The absolute bound for equiangular lines

An equiangular family of `n` unit vectors with angle `α < 1` in a real inner product space of
dimension `d` has `2 n ≤ d (d + 1)`; in a complex inner product space of dimension `d` it has
`n ≤ d ^ 2`.

The classical proof shows that the rank-one operators `x i ⊗ x i` are linearly independent in the
real vector space of self-adjoint operators, whose real dimension is `d (d + 1) / 2` in the real
case and `d ^ 2` in the complex case. We argue with matrices instead. The rows of the real matrix
`(‖⟪x i, x j⟫‖ ^ 2)` are linearly independent
(`TauCeti.IsEquiangular.linearIndependent_norm_inner_sq`), and the dimension bounds
`TauCeti.two_mul_card_le_of_linearIndependent_norm_inner_sq` and
`TauCeti.card_le_sq_of_linearIndependent_norm_inner_sq` then bound the number of rows through the
rank of `G ⊙ G` over `ℝ` and of `G ⊙ conj G` over `ℂ`, where `G` is the Gram matrix.

Equality in the real absolute bound, `2 n = d (d + 1)` with `d ≥ 2`, forces `(d + 2) α ^ 2 = 1`.
At equality the squares `⟪x i, ·⟫ ^ 2` span the quadratic forms, so
`‖y‖ ^ 2 = ∑ i, c i ⟪x i, y⟫ ^ 2` for some coefficients `c`
(`TauCeti.exists_sum_mul_inner_sq_eq_norm_sq_of_linearIndependent_norm_inner_sq`). Evaluating at
`y = x j` gives `c j (1 - α ^ 2) + α ^ 2 ∑ i, c i = 1`, and evaluating at an orthonormal basis and
summing gives `∑ i, c i = d`; together they give equality in the relative bound,
`n (1 - d α ^ 2) = d (1 - α ^ 2)`, which with `2 n = d (d + 1)` is `(d + 2) α ^ 2 = 1`. With
Neumann's theorem (`TauCeti.IsEquiangular.exists_odd_mul_eq_one`), which applies when `d ≥ 4`
because then `n > 2 d`, `d + 2` is the square of the odd integer `1 / α`. The equality cases
`d = 2, 3, 7` are realised by three lines at `60°` in the plane, the six diagonals of the
icosahedron and the `28` lines of `ℝ⁷`.

## Main results

* `TauCeti.two_mul_card_le_of_isEquiangular`: the absolute bound.
* `TauCeti.IsEquiangular.card_mul_eq_of_finrank_mul_le_two_mul_card`: equality in the absolute
  bound gives equality in the relative bound.
* `TauCeti.IsEquiangular.add_two_mul_sq_eq_one`: equality in the absolute bound forces
  `(d + 2) α ^ 2 = 1`.
* `TauCeti.IsEquiangular.exists_odd_sq_eq_finrank_add_two`: at equality with `d ≥ 4`, `d + 2` is
  the square of an odd number.
* `TauCeti.card_le_sq_of_isEquiangular`: the absolute bound over `ℂ`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, Theorem 10.6.1 and
  Proposition 10.6.2; the remark before Proposition 10.6.4, and Proposition 10.6.4, for the
  equality case.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512.
-/

public section

open Module

open scoped InnerProductSpace

namespace TauCeti

variable {E ι : Type*} [Fintype ι]

/-- The absolute bound: an equiangular family of unit vectors with angle `α < 1` in a real inner
product space of dimension `d` has at most `d (d + 1) / 2` members. -/
theorem two_mul_card_le_of_isEquiangular [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x : ι → E} {α : ℝ} (hx : IsEquiangular ℝ x α) (hα : α < 1) :
    2 * Fintype.card ι ≤ finrank ℝ E * (finrank ℝ E + 1) :=
  two_mul_card_le_of_linearIndependent_norm_inner_sq (hx.linearIndependent_norm_inner_sq hα)

/-- **Equality in the absolute bound gives equality in the relative bound.** An equiangular
family of `n` unit vectors with angle `α < 1` in a real inner product space of finite dimension
`d` with `d (d + 1) ≤ 2 n`, that is with exactly `d (d + 1) / 2` members, satisfies
`n (1 - d α ^ 2) = d (1 - α ^ 2)`. -/
theorem IsEquiangular.card_mul_eq_of_finrank_mul_le_two_mul_card [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : ι → E} {α : ℝ}
    (hx : IsEquiangular ℝ x α) (hα : α < 1)
    (hcard : finrank ℝ E * (finrank ℝ E + 1) ≤ 2 * Fintype.card ι) :
    (Fintype.card ι : ℝ) * (1 - finrank ℝ E * α ^ 2) = finrank ℝ E * (1 - α ^ 2) := by
  classical
  -- The identity is `∑ c i X i` for the projections `X i` onto the lines.
  obtain ⟨c, hc⟩ := exists_sum_mul_inner_sq_eq_norm_sq_of_linearIndependent_norm_inner_sq
    (hx.linearIndependent_norm_inner_sq hα) hcard
  -- Evaluating at `x j` gives `c j (1 - α ^ 2) + α ^ 2 ∑ c = 1`.
  have hj (j : ι) : c j * (1 - α ^ 2) + α ^ 2 * ∑ i, c i = 1 := by
    have hsq (i : ι) : ⟪x i, x j⟫_ℝ ^ 2 = α ^ 2 + if i = j then 1 - α ^ 2 else 0 := by
      split_ifs with hij
      · rw [hij, hx.inner_self_eq_one, one_pow, add_sub_cancel]
      · rw [← sq_abs, ← Real.norm_eq_abs, hx.norm_inner_eq hij, add_zero]
    have h := hc (x j)
    simp only [hsq, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hx.norm_eq_one, one_pow, ← Finset.sum_mul] at h
    linear_combination h
  -- Taking the trace, that is evaluating at an orthonormal basis and summing, gives `∑ c = d`.
  have hsum : ∑ i, c i = finrank ℝ E := by
    set b := stdOrthonormalBasis ℝ E
    have h := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hc (b a)
    simp only [b.orthonormal.1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    rw [← h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, OrthonormalBasis.sum_sq_inner_left, hx.norm_eq_one, one_pow, mul_one]
  -- Summing the first identity over `j` concludes.
  have h := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hj j
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hsum] at h
  linear_combination -h

/-- **Equality in the absolute bound.** An equiangular family of `n` unit vectors with angle
`α < 1` in a real inner product space of dimension `d ≥ 2` with `d (d + 1) ≤ 2 n`, that is with
exactly `d (d + 1) / 2` members, has `(d + 2) α ^ 2 = 1`. -/
theorem IsEquiangular.add_two_mul_sq_eq_one [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ι → E} {α : ℝ} (hx : IsEquiangular ℝ x α) (hα : α < 1) (hd : 2 ≤ finrank ℝ E)
    (hcard : finrank ℝ E * (finrank ℝ E + 1) ≤ 2 * Fintype.card ι) :
    ((finrank ℝ E : ℝ) + 2) * α ^ 2 = 1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h := hx.card_mul_eq_of_finrank_mul_le_two_mul_card hα hcard
  have hcard' : (2 * Fintype.card ι : ℝ) = finrank ℝ E * (finrank ℝ E + 1) := by
    exact_mod_cast (two_mul_card_le_of_isEquiangular hx hα).antisymm hcard
  have hd' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  -- `2 n (1 - d α ^ 2) = 2 d (1 - α ^ 2)` and `2 n = d (d + 1)` give
  -- `d (d - 1) (1 - (d + 2) α ^ 2) = 0`.
  have hne : (finrank ℝ E : ℝ) * (finrank ℝ E - 1) ≠ 0 := by
    apply mul_ne_zero <;> linarith
  refine (mul_right_inj' hne).1 ?_
  linear_combination (-2) * h + (1 - finrank ℝ E * α ^ 2) * hcard'

/-- **Equality in the absolute bound in dimension at least `4`.** If an equiangular family of
`n` unit vectors with angle `α < 1` in a real inner product space of dimension `d ≥ 4` has
`d (d + 1) ≤ 2 n`, that is exactly `d (d + 1) / 2` members, then `d + 2` is the square of an odd
natural number. -/
theorem IsEquiangular.exists_odd_sq_eq_finrank_add_two [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ι → E} {α : ℝ} (hx : IsEquiangular ℝ x α) (hα : α < 1)
    (hd : 4 ≤ finrank ℝ E) (hcard : finrank ℝ E * (finrank ℝ E + 1) ≤ 2 * Fintype.card ι) :
    ∃ m : ℕ, Odd m ∧ m ^ 2 = finrank ℝ E + 2 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  -- There are more than `2 d` vectors, so Neumann's theorem gives `m α = 1` with `m` odd.
  have hn : 2 * finrank ℝ E < Fintype.card ι := by nlinarith
  obtain ⟨m, hm, hmα⟩ := hx.exists_odd_mul_eq_one hn
  refine ⟨m, hm, ?_⟩
  have h := hx.add_two_mul_sq_eq_one hα (by omega) hcard
  have hα0 : α ^ 2 ≠ 0 := pow_ne_zero 2 (right_ne_zero_of_mul_eq_one hmα)
  have : ((m ^ 2 : ℕ) : ℝ) = (finrank ℝ E + 2 : ℕ) := by
    refine (mul_left_inj' hα0).1 ?_
    push_cast
    linear_combination (m * α + 1) * hmα - h
  exact_mod_cast this

/-- The absolute bound over `ℂ`: an equiangular family of unit vectors with angle `α < 1` in a
complex inner product space of dimension `d` has at most `d ^ 2` members. -/
theorem card_le_sq_of_isEquiangular [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {x : ι → E} {α : ℝ} (hx : IsEquiangular ℂ x α) (hα : α < 1) :
    Fintype.card ι ≤ finrank ℂ E ^ 2 :=
  card_le_sq_of_linearIndependent_norm_inner_sq (hx.linearIndependent_norm_inner_sq hα)

end TauCeti
