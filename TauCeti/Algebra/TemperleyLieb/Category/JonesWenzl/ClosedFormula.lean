/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Hom
public import TauCeti.Combinatorics.PlanarMatching.ArcPositions
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Coefficients

/-!
# The closed formula for the coefficients of the Jones–Wenzl projections

Every diagram on `n` strands is built from the empty matching by inserting arcs, for
`k = 0, …, n - 1` in turn, at a position `s k ≤ k` (`TauCeti.PlanarMatching.ofArcPositions`). A
diagram can have several such sequences: on three strands the generator `e₁` has two.

When `[1], …, [n]` are units, the coefficient of a diagram in the Jones–Wenzl projection `f_n` is
`1 / [n]!` times the sum, over the sequences `s` that build the diagram, of the products of the
`(-1)^(k - s k) [s k + 1]` (`TauCeti.TLCat.coeff_jonesWenzlHom`). This is Proposition 5.1 of
Morrison, and follows from the recursion `TauCeti.TLCat.coeff_jonesWenzlHom_succ` by splitting off
the last position.

## Main results

* `TauCeti.TLCat.coeff_jonesWenzlHom`: the closed formula.
* `TauCeti.TLCat.jonesWenzlHom_eq_smul_sum`: the same formula as an expansion of `f_n`, a sum of
  `n!` multiples of diagrams.

## References

* S. Morrison, *A formula for the Jones–Wenzl projections*, arXiv:1503.00384, Proposition 5.1.
  Morrison uses the loop value `-[2]`, where the loop value here is `δ = [2]`. Replacing his quantum
  integer `[k]` by `(-1)^(k+1) [k]` gives the signs in the formula here.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace TLCat

open TemperleyLieb PlanarMatching

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- The closed formula with one quotient of quantum integers for each inserted arc. -/
private theorem coeff_jonesWenzlHom_aux (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (x : PlanarMatching (n + n)) :
    (jonesWenzlHom δ n).coeff x =
      ∑ s : (k : Fin n) → Fin (k + 1) with ofArcPositions n s = x,
        ∏ k : Fin n, (-1) ^ (k - s k : ℕ) * qInt R δ (s k + 1) *
          Ring.inverse (qInt R δ (k + 1)) := by
  induction n with
  | zero =>
    obtain rfl : x = nested 0 := PlanarMatching.ext fun i => i.elim0
    simp [coeff_id]
  | succ n ih =>
    rw [coeff_jonesWenzlHom_succ h, Finset.sum_filter,
      ← (Fin.snocEquiv fun k : Fin (n + 1) => Fin (k + 1)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < n + n + 1 := by omega
    -- The sequences whose last position is `i` give `x` when `x` has an arc at `i`.
    have key (s : (k : Fin n) → Fin (k + 1)) :
        ofArcPositions (n + 1) (Fin.snoc (α := fun k : Fin (n + 1) => Fin (k + 1)) s i) = x ↔
          (x.val.val ⟨i, by omega⟩ : ℕ) = i + 1 ∧
            ofArcPositions n s =
              (x.cast (Nat.add_add_add_comm n 1 n 1)).contract ⟨i, hi⟩ := by
      have := ofArcPositions_succ_eq_iff (y := x)
        (s := Fin.snoc (α := fun k : Fin (n + 1) => Fin (k + 1)) s i)
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using this
    rw [ih (isUnit_qInt_of_le n.le_succ h), Finset.sum_filter]
    simp only [Fin.snocEquiv_apply, key, ite_and]
    split_ifs with hx
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc,
        Fin.val_last, mul_ite, mul_zero]
      exact if_congr Iff.rfl (mul_comm _ _) rfl
    · simp

/-- **The closed formula for the coefficients of the Jones–Wenzl projections** (Morrison,
Proposition 5.1). When `[1], …, [n]` are units, the coefficient of a diagram `x` in `f_n` is
`1 / [n]!` times the sum, over the sequences of positions `s 0, …, s (n - 1)` with `s k ≤ k` from
which `x` is built by inserting arcs, of the products of the `(-1)^(k - s k) [s k + 1]`. -/
theorem coeff_jonesWenzlHom (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (x : PlanarMatching (n + n)) :
    (jonesWenzlHom δ n).coeff x =
      Ring.inverse (∏ k : Fin n, qInt R δ (k + 1)) *
        ∑ s : (k : Fin n) → Fin (k + 1) with ofArcPositions n s = x,
          ∏ k : Fin n, (-1) ^ (k - s k : ℕ) * qInt R δ (s k + 1) := by
  have hinv : ∏ k : Fin n, Ring.inverse (qInt R δ (k + 1)) =
      Ring.inverse (∏ k : Fin n, qInt R δ (k + 1)) := by
    simp only [← MonoidWithZero.inverse_apply, map_prod]
  rw [coeff_jonesWenzlHom_aux h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, hinv, mul_comm]

/-- **The closed formula as an expansion**: when `[1], …, [n]` are units, `[n]! f_n` is the sum,
over all sequences of positions `s` with `s k ≤ k`, of the diagram built from `s` multiplied by the
product of the `(-1)^(k - s k) [s k + 1]`. -/
theorem jonesWenzlHom_eq_smul_sum (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    jonesWenzlHom δ n =
      Ring.inverse (∏ k : Fin n, qInt R δ (k + 1)) •
        ∑ s : (k : Fin n) → Fin (k + 1),
          (∏ k : Fin n, (-1) ^ (k - s k : ℕ) * qInt R δ (s k + 1)) •
            diagBasis (.of n) (.of n) (ofArcPositions n s) := by
  classical
  refine hom_ext (Finsupp.ext fun x => ?_)
  -- `x` is a matching of `(of n).as + (of n).as` points, which is `n + n` by definition.
  rw [coeff_jonesWenzlHom h x, coeff_smul, coeff_sum, smul_apply, sum_apply, Finset.sum_filter,
    smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [coeff_smul, coeff_diagBasis, smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  exact if_congr eq_comm rfl rfl

end TLCat

end TauCeti
