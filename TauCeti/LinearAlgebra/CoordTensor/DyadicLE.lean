/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Fintype.Order
public import TauCeti.Data.Rat.Dyadic
public import TauCeti.LinearAlgebra.CoordTensor.Basic
public import TauCeti.NumberTheory.Zsqrtd.PClose

/-!
# The two-error comparison of tensors with dyadic entries

For coordinate tensors `X` and `Y` over `ℚ`, the two-error comparison
`TauCeti.CoordTensor.DyadicLE X Y` says that the Kronecker powers of `X` are approximated, under a
small and a divisible error, by sums of few restrictions of the same Kronecker powers of `Y` by
matrices of linearly growing height:
for every `ε > 0` and every integer `c ≥ 1` there is `C` such that, for all large `n`, the power
`X ^ n` is `(c n)`-close (`TauCeti.IsPClose`), entry by entry, to a sum of at most `2 ^ (ε n)`
restrictions of `Y ^ n` by matrices with dyadic entries of height at most `C n`, one matrix for
each party.

The height bound is what makes this comparison meaningful: without it, the identity matrix of
size `N ≥ 2` would be approximated by restrictions of the unit tensor `1`, through the rank-one
matrices `(2 ^ (c n (i - j)))_(i, j)`, whose heights grow like `c n N ^ n`.

A restriction of `Y` by matrices with dyadic entries is below `Y`: the Kronecker powers of the
matrices restrict the powers of `Y` to those of `X`, and their entries are products of `n`
entries of the original matrices, of height at most `n` times the original height. In particular
the comparison is reflexive.

## Main definitions

* `TauCeti.CoordTensor.DyadicLE X Y`: the two-error comparison of `X` and `Y`.

## Main results

* `TauCeti.CoordTensor.exists_coeff_npowRec_eq_kroneckerPi_mulVec`: if `X` is the restriction of
  `Y` by matrices with dyadic entries of height at most `h`, then `X ^ n` is the restriction of
  `Y ^ n` by matrices with dyadic entries of height at most `n h`.
* `TauCeti.CoordTensor.dyadicLE_of_coeff_eq_kroneckerPi_mulVec`: a restriction by matrices with
  dyadic entries is below in the comparison.
* `TauCeti.CoordTensor.dyadicLE_refl`: the comparison is reflexive.

## References

* OpenAI, *Arithmetic tensor geometry*, 2026, Definition 5.1, where the comparison carries a
  subscript `M` and uses a restriction of `2 ^ (ε n)` direct copies of `Y ^ n` instead of a sum
  of restrictions.
-/

public section

open Filter Matrix
open scoped Kronecker

namespace TauCeti.CoordTensor

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The two-error comparison of tensors `X` and `Y` over `ℚ`: for every `ε > 0` and every integer
`c ≥ 1` there is `C` such that, for all large `n`, `X ^ n` is `(c n)`-close, entry by entry, to a
sum of at most `2 ^ (ε n)` restrictions of `Y ^ n` by matrices with dyadic entries of height at
most `C n`, one matrix for each party. Powers are the Kronecker powers `npowRec n`. -/
def DyadicLE (X Y : CoordTensor ℚ J) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 1 ≤ c → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∃ (m : ℕ) (A : Fin m → ∀ p,
        Matrix (Fin ((npowRec n X).dim p)) (Fin ((npowRec n Y).dim p)) ℚ),
      (m : ℝ) ≤ 2 ^ (ε * n) ∧ (∀ k p i j, (A k p i j).IsDyadicOfHeight (C * n)) ∧
      ∀ x, IsPClose (c * n) ((npowRec n X).coeff x)
        (∑ k, (kroneckerPi (A k) *ᵥ (npowRec n Y).coeff) x)

/-- The defining property of the two-error comparison. -/
theorem dyadicLE_iff {X Y : CoordTensor ℚ J} :
    DyadicLE X Y ↔ ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 1 ≤ c → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ (m : ℕ) (A : Fin m → ∀ p,
          Matrix (Fin ((npowRec n X).dim p)) (Fin ((npowRec n Y).dim p)) ℚ),
        (m : ℝ) ≤ 2 ^ (ε * n) ∧ (∀ k p i j, (A k p i j).IsDyadicOfHeight (C * n)) ∧
        ∀ x, IsPClose (c * n) ((npowRec n X).coeff x)
          (∑ k, (kroneckerPi (A k) *ᵥ (npowRec n Y).coeff) x) :=
  Iff.rfl

/-- If `X` is the restriction of `Y` by matrices `A p` with dyadic entries of height at most `h`,
then the Kronecker power `X ^ n` is the restriction of `Y ^ n` by matrices with dyadic entries of
height at most `n h`, namely the Kronecker powers of the `A p`. -/
theorem exists_coeff_npowRec_eq_kroneckerPi_mulVec {X Y : CoordTensor ℚ J} {h : ℝ}
    {A : ∀ p, Matrix (Fin (X.dim p)) (Fin (Y.dim p)) ℚ}
    (hA : ∀ p i j, (A p i j).IsDyadicOfHeight h) (hXY : X.coeff = kroneckerPi A *ᵥ Y.coeff)
    (n : ℕ) :
    ∃ B : ∀ p, Matrix (Fin ((npowRec n X).dim p)) (Fin ((npowRec n Y).dim p)) ℚ,
      (∀ p i j, (B p i j).IsDyadicOfHeight (n * h)) ∧
        (npowRec n X).coeff = kroneckerPi B *ᵥ (npowRec n Y).coeff := by
  induction n with
  | zero =>
    -- The zeroth powers are both the unit tensor `1`, restricted to each other by identities.
    rw [npowRec.eq_1, npowRec.eq_1]
    refine ⟨fun _ => 1, fun p i j => ?_, by rw [kroneckerPi_one, one_mulVec]⟩
    dsimp only
    rw [Nat.cast_zero, zero_mul, Matrix.one_apply]
    split_ifs
    exacts [Rat.isDyadicOfHeight_one le_rfl, Rat.isDyadicOfHeight_zero le_rfl]
  | succ n ih =>
    -- `X ^ (n + 1) = X ^ n * X` is restricted to `Y ^ (n + 1) = Y ^ n * Y` by the Kronecker
    -- products of the matrices of the previous step with the `A p`.
    obtain ⟨B, hB, hBXY⟩ := ih
    rw [npowRec.eq_2, npowRec.eq_2]
    refine ⟨fun p => reindex finProdFinEquiv finProdFinEquiv (B p ⊗ₖ A p), fun p i j => ?_,
      coeff_mul_eq_kroneckerPi_mulVec hBXY hXY⟩
    simp only [reindex_apply, submatrix_apply, kroneckerMap_apply]
    rw [Nat.cast_succ, add_one_mul]
    exact (hB _ _ _).mul (hA _ _ _)

/-- A restriction of `Y` by matrices with dyadic entries is below `Y` in the comparison, with one
restriction at every power. -/
theorem dyadicLE_of_coeff_eq_kroneckerPi_mulVec {X Y : CoordTensor ℚ J}
    {A : ∀ p, Matrix (Fin (X.dim p)) (Fin (Y.dim p)) ℚ} (hA : ∀ p i j, (A p i j : ℝ).IsDyadic)
    (hXY : X.coeff = kroneckerPi A *ᵥ Y.coeff) : DyadicLE X Y := by
  have hfin (p : J) (i : Fin (X.dim p)) (j : Fin (Y.dim p)) :=
    Rat.isDyadic_cast_iff_exists_isDyadicOfHeight.1 (hA p i j)
  choose H hH using hfin
  obtain ⟨h, hh⟩ := Finite.exists_le fun x : (p : J) × Fin (X.dim p) × Fin (Y.dim p) =>
    H x.1 x.2.1 x.2.2
  intro ε _ c _
  refine ⟨h, Eventually.of_forall fun n => ?_⟩
  obtain ⟨B, hB, hBXY⟩ := exists_coeff_npowRec_eq_kroneckerPi_mulVec
    (fun p i j => (hH p i j).mono (hh ⟨p, i, j⟩)) hXY n
  refine ⟨1, fun _ => B, ?_, fun _ p i j => by rw [mul_comm]; exact hB p i j, fun x => ?_⟩
  · rw [Nat.cast_one]
    exact Real.one_le_rpow one_le_two (by positivity)
  · -- The single restriction is exact, so the goal closes by `IsPClose.refl`.
    rw [Fin.sum_univ_one, ← hBXY]

/-- The two-error comparison is reflexive. -/
@[refl]
theorem dyadicLE_refl (X : CoordTensor ℚ J) : DyadicLE X X :=
  dyadicLE_of_coeff_eq_kroneckerPi_mulVec (A := fun p => (1 : Matrix (Fin (X.dim p)) _ ℚ))
    (fun _ i j => by rw [Matrix.one_apply]; split_ifs <;> simp)
    (by rw [kroneckerPi_one, one_mulVec])

end TauCeti.CoordTensor
