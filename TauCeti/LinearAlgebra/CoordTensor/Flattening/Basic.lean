/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.CoordTensor.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Kronecker

/-!
# Flattenings of coordinate tensors

For a finite set of parties `S`, the matrix `t.flattening S` has one row for each tuple of
indices on `S` and one column for each tuple on the remaining parties. Its rank over a
semiring is `t.flatRank S`.

`TauCeti.CoordTensor.submatrix_flattening` describes the square submatrix selected by a
family of full index tuples. Each tuple selects a row on `S` and a column off `S`.

## Main results

* `TauCeti.CoordTensor.flattening_mul`, `TauCeti.CoordTensor.flatRank_mul_le`: the flattening of a
  Kronecker product `s * t` is the Kronecker product of the flattenings, read through the
  indices of `s * t`, so the flattening rank is submultiplicative.
* `TauCeti.CoordTensor.flatRank_npowRec_le`: the flattening rank of the Kronecker power
  `npowRec n t` is at most the `n`-th power of that of `t`.
* `TauCeti.CoordTensor.exists_submatrix_flattening_npowRec_eq_kroneckerPi`: the Kronecker power
  of the flattening of `t` is a submatrix of the flattening of `npowRec n t`.
* `TauCeti.CoordTensor.flattening_eq_kroneckerPi_mul_mul_transpose`: the flattening of a
  restriction `kroneckerPi A *ᵥ t.coeff` is `(⊗_{p ∈ S} A p) * t.flattening S * (⊗_{p ∉ S} A p)ᵀ`.
* `TauCeti.CoordTensor.restrictLE.flatRank_le`,
  `TauCeti.CoordTensor.flatRank_le_card_mul_of_coeff_eq_sum`: the flattening rank does not
  increase under restriction, and a sum of `m` restrictions of `t` has flattening rank at most
  `m` times that of `t`.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti.CoordTensor

variable {F ι : Type*}

/-- The flattening of `t` at `S` has a row for each tuple of indices on `S` and a column
for each tuple on the remaining parties. -/
def flattening (t : CoordTensor F ι) (S : Finset ι) [DecidablePred (· ∈ S)] :
    Matrix (∀ p : {p // p ∈ S}, Fin (t.dim p)) (∀ p : {p // p ∉ S}, Fin (t.dim p)) F :=
  Matrix.of fun x y =>
    t.coeff ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p))).symm (x, y))

/-- The entry in row `x` and column `y` is the coordinate at the combined index. -/
@[simp]
theorem flattening_apply (t : CoordTensor F ι) (S : Finset ι) [DecidablePred (· ∈ S)]
    (x : ∀ p : {p // p ∈ S}, Fin (t.dim p)) (y : ∀ p : {p // p ∉ S}, Fin (t.dim p)) :
    t.flattening S x y =
      t.coeff ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p))).symm (x, y)) := by
  rw [flattening, Matrix.of_apply]

/-- Restricting the rows and columns to the two parts of each tuple in `x` gives the
matrix whose `(i, j)` entry takes its indices from `x i` on `S` and from `x j` elsewhere. -/
theorem submatrix_flattening {κ : Type*} (t : CoordTensor F ι) (S : Finset ι)
    [DecidablePred (· ∈ S)] (x : κ → ∀ p, Fin (t.dim p)) :
    (t.flattening S).submatrix (fun i p => x i p) (fun j p => x j p) =
      Matrix.of fun i j => t.coeff fun p => if p ∈ S then x i p else x j p := by
  ext i j
  rw [Matrix.submatrix_apply, flattening_apply, Matrix.of_apply]
  apply congrArg t.coeff
  funext p
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_ite]

/-- The flattening rank of `t` at `S` is the matrix rank across the cut given by `S`. -/
noncomputable def flatRank [Semiring F] (t : CoordTensor F ι) (S : Finset ι)
    [DecidablePred (· ∈ S)] : ℕ :=
  (t.flattening S).rank

/-- Express the flattening rank as the rank of the flattening matrix. -/
theorem flatRank_def [Semiring F] (t : CoordTensor F ι) (S : Finset ι)
    [DecidablePred (· ∈ S)] :
    t.flatRank S = (t.flattening S).rank :=
  (rfl)

section Mul

variable (S : Finset ι) [DecidablePred (· ∈ S)]

/-- The flattening of a Kronecker product is the Kronecker product of the flattenings, with each
index of `s * t` read as a pair by `Fin.divNat` and `Fin.modNat`. -/
theorem flattening_mul [Mul F] (s t : CoordTensor F ι) :
    (s * t).flattening S = (s.flattening S ⊗ₖ t.flattening S).submatrix
      (fun x => (fun p => (x p).divNat, fun p => (x p).modNat))
      (fun y => (fun p => (y p).divNat, fun p => (y p).modNat)) := by
  ext x y
  simp only [flattening_apply, coeff_mul, submatrix_apply, kroneckerMap_apply]
  congr 1 <;> congr 1 <;> funext p <;> by_cases hp : p ∈ S <;>
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, hp]

/-- The flattening rank of a Kronecker product is at most the product of the flattening ranks. -/
theorem flatRank_mul_le [Field F] [Finite ι] (s t : CoordTensor F ι) :
    (s * t).flatRank S ≤ s.flatRank S * t.flatRank S := by
  rw [flatRank_def, flattening_mul]
  exact (rank_submatrix_le_of_finite_width _ _ _).trans (rank_kronecker_le _ _)

/-- The flattening rank of the Kronecker power `npowRec n t` is at most the `n`-th power of the
flattening rank of `t`. -/
theorem flatRank_npowRec_le [Field F] [Finite ι] (t : CoordTensor F ι) (n : ℕ) :
    (npowRec n t).flatRank S ≤ t.flatRank S ^ n := by
  induction n with
  | zero =>
    -- The unit tensor has a single column at every cut.
    classical
    have := Fintype.ofFinite ι
    rw [npowRec, pow_zero, flatRank_def]
    simpa only [dim_one, Fintype.card_pi, Fintype.card_fin, Finset.prod_const_one] using
      ((1 : CoordTensor F ι).flattening S).rank_le_card_width
  | succ n ih =>
    rw [npowRec, pow_succ]
    exact (flatRank_mul_le S _ _).trans (Nat.mul_le_mul_right _ ih)

/-- The Kronecker power `⊗_{i < n} t.flattening S` of the flattening of `t` is a submatrix of the
flattening of the Kronecker power `npowRec n t`. -/
theorem exists_submatrix_flattening_npowRec_eq_kroneckerPi [CommMonoid F] (t : CoordTensor F ι)
    (n : ℕ) :
    ∃ (ρ : (Fin n → ∀ p : {p // p ∈ S}, Fin (t.dim p)) →
          ∀ p : {p // p ∈ S}, Fin ((npowRec n t).dim p))
      (γ : (Fin n → ∀ p : {p // p ∉ S}, Fin (t.dim p)) →
          ∀ p : {p // p ∉ S}, Fin ((npowRec n t).dim p)),
      ((npowRec n t).flattening S).submatrix ρ γ = kroneckerPi fun _ : Fin n => t.flattening S := by
  induction n with
  | zero =>
    -- Both sides are the matrix with all entries `1`.
    refine ⟨fun _ _ => ⟨0, Nat.one_pos⟩, fun _ _ => ⟨0, Nat.one_pos⟩, ?_⟩
    ext x y
    simp [kroneckerPi_apply, npowRec]
  | succ n ih =>
    -- Split off the last factor: `npowRec (n + 1) t = npowRec n t * t`.
    obtain ⟨ρ, γ, h⟩ := ih
    rw [show npowRec (n + 1) t = npowRec n t * t from rfl]
    refine ⟨fun x p => finProdFinEquiv (ρ (Fin.init x) p, x (Fin.last n) p),
      fun y p => finProdFinEquiv (γ (Fin.init y) p, y (Fin.last n) p), ?_⟩
    ext x y
    have hxy := congrFun (congrFun h (Fin.init x)) (Fin.init y)
    simp only [submatrix_apply, kroneckerPi_apply, Fin.init_def] at hxy
    have hpair {a b : ℕ} (i : Fin a) (j : Fin b) :
        (finProdFinEquiv (i, j)).divNat = i ∧ (finProdFinEquiv (i, j)).modNat = j := by
      have hij := finProdFinEquiv.symm_apply_apply (i, j)
      rwa [finProdFinEquiv_symm_apply, Prod.mk.injEq] at hij
    simp only [flattening_mul, submatrix_apply, kroneckerMap_apply, hpair, kroneckerPi_apply,
      Fin.prod_univ_castSucc, hxy, Fin.init_def]

end Mul

section Restriction

variable [Fintype ι] [DecidableEq ι] (S : Finset ι) [DecidablePred (· ∈ S)]

/-- **Flattening a restriction.** If `s` is the restriction of `t` by matrices `A p`, its
flattening at `S` is `(⊗_{p ∈ S} A p) * t.flattening S * (⊗_{p ∉ S} A p)ᵀ`. -/
theorem flattening_eq_kroneckerPi_mul_mul_transpose [CommSemiring F] {s t : CoordTensor F ι}
    {A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F} (h : s.coeff = kroneckerPi A *ᵥ t.coeff) :
    s.flattening S = kroneckerPi (fun p : {p // p ∈ S} => A p) * t.flattening S *
      (kroneckerPi fun p : {p // p ∉ S} => A p)ᵀ := by
  ext x y
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p))
  simp only [Matrix.mul_apply, transpose_apply, kroneckerPi_apply, flattening_apply, h, mulVec,
    dotProduct, Finset.sum_mul]
  conv_lhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S), mul_right_comm]
  -- On each side of the cut, the glued index restricts to its own half.
  congr 2
  · -- The two sides use different `Fintype` instances on the subtype `S`.
    congr 1
    · exact congrArg _ (Subsingleton.elim _ _)
    · funext q
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, q.property]
  · funext q
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, q.property]

/-- The flattening rank does not increase under restriction. -/
theorem flatRank_le_of_coeff_eq_kroneckerPi_mulVec [Field F] {s t : CoordTensor F ι}
    {A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F} (h : s.coeff = kroneckerPi A *ᵥ t.coeff) :
    s.flatRank S ≤ t.flatRank S := by
  rw [flatRank_def, flatRank_def, flattening_eq_kroneckerPi_mul_mul_transpose S h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- **Flattening is monotone**: the flattening rank of a restriction of `t` is at most that of
`t`. -/
theorem restrictLE.flatRank_le [Field F] {s t : CoordTensor F ι} (h : s.restrictLE t) :
    s.flatRank S ≤ t.flatRank S :=
  flatRank_le_of_coeff_eq_kroneckerPi_mulVec S (restrictLE_iff.1 h).choose_spec

/-- A tensor whose coordinates are a sum of `|κ|` restrictions of `t` has flattening rank at most
`|κ|` times that of `t`. -/
theorem flatRank_le_card_mul_of_coeff_eq_sum [Field F] {κ : Type*} [Fintype κ]
    {s t : CoordTensor F ι} {A : κ → ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F}
    (h : s.coeff = ∑ k, kroneckerPi (A k) *ᵥ t.coeff) :
    s.flatRank S ≤ Fintype.card κ * t.flatRank S := by
  -- The flattening of `s` is the sum of the flattenings of the summands.
  have hsum : s.flattening S = ∑ k, kroneckerPi (fun p : {p // p ∈ S} => A k p) *
      t.flattening S * (kroneckerPi fun p : {p // p ∉ S} => A k p)ᵀ := by
    ext x y
    rw [Matrix.sum_apply]
    refine (?_ : _ = ∑ k,
      (CoordTensor.mk s.dim (kroneckerPi (A k) *ᵥ t.coeff)).flattening S x y).trans
        (Finset.sum_congr rfl fun k _ => ?_)
    · simp only [flattening_apply, h, Finset.sum_apply]
    · rw [flattening_eq_kroneckerPi_mul_mul_transpose S (s := CoordTensor.mk s.dim _) rfl]
  rw [flatRank_def, hsum]
  refine (Finset.le_sum_of_subadditive
    (fun M : Matrix (∀ p : {p // p ∈ S}, Fin (s.dim p)) (∀ p : {p // p ∉ S}, Fin (s.dim p)) F =>
      M.rank) rank_zero.le (fun M N => rank_add_le M N) Finset.univ _).trans ?_
  calc ∑ k, (kroneckerPi (fun p : {p // p ∈ S} => A k p) * t.flattening S *
          (kroneckerPi fun p : {p // p ∉ S} => A k p)ᵀ).rank
      ≤ ∑ _k : κ, t.flatRank S :=
        Finset.sum_le_sum fun k _ => (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    _ = Fintype.card κ * t.flatRank S := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Restriction

end TauCeti.CoordTensor
