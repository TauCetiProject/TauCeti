/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Geometric
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.GeometricLattice
import TauCeti.Combinatorics.HyperplaneArrangement.Interval
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Signs of the Möbius function and the characteristic polynomial of an arrangement

Let `A` be a hyperplane arrangement with a finite index type. The closed intervals of its
intersection poset are geometric lattices graded by codimension, so by Rota's sign theorem the
Möbius values `μ(X, Y)` with `X ≤ Y` are nonzero and alternate in sign with the codimension. Summing
over the flats of a given codimension gives the signs of the coefficients of the characteristic
polynomial `χ_A`. Let `n` be the dimension of the space and `r` the dimension of the span of the
normals. Then the coefficient of `q^(n - k)` is nonzero of sign `(-1)^k` for `k ≤ r`, and the
coefficients of the powers of `q` below `q^(n - r)` vanish.

## Main results

* `TauCeti.Arrangement.neg_one_pow_mul_mu_pos`: `0 < (-1)^(codim Y - codim X) μ(X, Y)` for `X ≤ Y`.
* `TauCeti.Arrangement.coeff_charPoly_card_sub`: for `k ≤ n`, the coefficient of `q^(n - k)` in
  `χ_A` is the sum of the Möbius values of the flats of codimension `k`.
* `TauCeti.Arrangement.neg_one_pow_mul_coeff_charPoly_pos`: this coefficient has sign `(-1)^k` for
  `k ≤ r`.
* `TauCeti.Arrangement.coeff_charPoly_eq_zero`: the coefficient of `q^m` vanishes for `m < n - r`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Propositions 3.10.1 and
  3.11.2.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook of
  Enumerative Combinatorics*, CRC Press, 2015, Theorem 6.3.4.
-/

public section

open Finset IncidenceAlgebra Module

namespace TauCeti.Arrangement

open IntersectionPoset

variable {K ι d : Type*} [Field K] [Finite ι] [Fintype d]

/-- The Möbius function of the intersection poset of a finite arrangement is nonzero on every closed
interval, and its sign alternates with the codimension. -/
theorem neg_one_pow_mul_mu_pos {A : Arrangement K ι d} [DecidableEq A.IntersectionPoset]
    {X Y : A.IntersectionPoset} (hXY : X ≤ Y) :
    0 < (-1) ^ (codim Y - codim X) * mu ℤ X Y := by
  classical
  have : Fact (X ≤ Y) := ⟨hXY⟩
  have h := IncidenceAlgebra.neg_one_pow_mul_mu_pos (bot_le : (⊥ : Set.Icc X Y) ≤ ⊤)
  rwa [mu_subtype, ← Set.OrdConnected.grade_coe, ← Set.OrdConnected.grade_coe, Set.Icc.coe_bot,
    Set.Icc.coe_top, grade_eq_codim, grade_eq_codim] at h

/-- For a finite arrangement, the Möbius value `μ(V, X)` from the whole space to a flat `X` of
codimension `k` is nonzero of sign `(-1)^k`. -/
theorem neg_one_pow_codim_mul_mu_space_pos {A : Arrangement K ι d}
    [DecidableEq A.IntersectionPoset] (X : A.IntersectionPoset) :
    0 < (-1) ^ codim X * mu ℤ (space A) X := by
  simpa using neg_one_pow_mul_mu_pos (space_le X)

variable (A : Arrangement K ι d)

/-- In a space of dimension `n`, for `k ≤ n`, the coefficient of `q^(n - k)` in the characteristic
polynomial is the sum of the Möbius values `μ(V, X)` over the flats `X` of codimension `k`. -/
theorem coeff_charPoly_card_sub [DecidableEq A.IntersectionPoset] {k : ℕ}
    (hk : k ≤ Fintype.card d) :
    A.charPoly.coeff (Fintype.card d - k) =
      ∑ X : A.IntersectionPoset with codim X = k, mu ℤ (space A) X := by
  rw [charPoly_def, Polynomial.finsetSum_coeff, sum_filter]
  refine sum_congr rfl fun X _ ↦ ?_
  have hX := codim_add_finrank X
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  exact if_congr (by omega) rfl rfl

/-- In a space of dimension `n`, the coefficient of `q^(n - k)` in the characteristic polynomial is
nonzero of sign `(-1)^k` when `k` is at most the dimension of the span of the normals. -/
theorem neg_one_pow_mul_coeff_charPoly_pos {k : ℕ}
    (hk : k ≤ finrank K (Submodule.span K (Set.range A.normal))) :
    0 < (-1) ^ k * A.charPoly.coeff (Fintype.card d - k) := by
  classical
  have hkd : k ≤ Fintype.card d :=
    hk.trans ((Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card K))
  obtain ⟨X, hX⟩ := exists_codim_eq hk
  rw [coeff_charPoly_card_sub A hkd, mul_sum]
  refine sum_pos (fun Y hY ↦ ?_) ⟨X, by simpa using hX⟩
  rw [← (mem_filter.1 hY).2]
  exact neg_one_pow_codim_mul_mu_space_pos Y

/-- In a space of dimension `n`, the characteristic polynomial has no term `q^m` with `m < n - r`,
where `r` is the dimension of the span of the normals. -/
theorem coeff_charPoly_eq_zero {m : ℕ}
    (hm : m < Fintype.card d - finrank K (Submodule.span K (Set.range A.normal))) :
    A.charPoly.coeff m = 0 := by
  classical
  obtain ⟨k, hk, rfl⟩ : ∃ k ≤ Fintype.card d, m = Fintype.card d - k :=
    ⟨Fintype.card d - m, by omega, by omega⟩
  rw [coeff_charPoly_card_sub A hk]
  refine sum_eq_zero fun X hX ↦ ?_
  have hXk := (mem_filter.1 hX).2
  have := codim_le_finrank_span_normal X
  omega

end TauCeti.Arrangement
