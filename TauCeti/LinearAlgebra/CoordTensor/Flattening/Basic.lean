/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.CoordTensor.Basic
public import TauCeti.LinearAlgebra.CoordTensor.Pad
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.ERank
import TauCeti.LinearAlgebra.Matrix.Rank.Kronecker
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Flattenings of coordinate tensors

For a finite set of parties `S`, the matrix `t.flattening S` has one row for each tuple of
indices on `S` and one column for each tuple on the remaining parties. Its rank over a
semiring is `t.flatRank S`.

`TauCeti.CoordTensor.submatrix_flattening` describes the square submatrix selected by a
family of full index tuples. Each tuple selects a row on `S` and a column off `S`.

Over a domain with the strong rank condition, the flattening rank vanishes exactly at tensors with
zero coordinates (`TauCeti.CoordTensor.flatRank_eq_zero_iff`). When every party lies in `S`, or none
does, the flattening has a single column or a single row, so the flattening rank is at most `1`
(`TauCeti.CoordTensor.flatRank_le_one_of_forall_mem`,
`TauCeti.CoordTensor.flatRank_le_one_of_forall_notMem`,
`TauCeti.CoordTensor.flatRank_filter_le_one_of_forall`).

## Main results

* `TauCeti.CoordTensor.flattening_map`, `TauCeti.CoordTensor.flatRank_map`: a map applied to the
  coordinates is applied to the entries of the flattening, and a homomorphism of fields does not
  change the flattening rank.
* `TauCeti.CoordTensor.flattening_apply_restrict`: every coordinate is an entry of the flattening.
* `TauCeti.CoordTensor.flattening_mul`, `TauCeti.CoordTensor.exists_flattening_mul_eq_submatrix`:
  the flattening of a Kronecker product `s * t` is the Kronecker product of the flattenings, read
  through the indices of `s * t`.
* `TauCeti.CoordTensor.flatRank_one`, `TauCeti.CoordTensor.flatRank_mul`: the unit tensor has
  flattening rank `1`, and over a field the flattening rank is multiplicative under the Kronecker
  product.
* `TauCeti.CoordTensor.flattening_smul`, `TauCeti.CoordTensor.flattening_mk_sum`: the flattening
  of a scaled tensor and of an ordinary sum.
* `TauCeti.CoordTensor.flatRank_smul`: scaling every coordinate by a non-zero-divisor does not
  change the flattening rank.
* `TauCeti.CoordTensor.flattening_pad`, `TauCeti.CoordTensor.flatRank_pad`: padding with parties
  of dimension `1` reindexes the flattening across a cut that restricts to the given cut, so it
  does not change the flattening rank.
* `TauCeti.CoordTensor.flatRank_npowRec`: the flattening rank of the Kronecker power
  `npowRec n t` is the `n`-th power of that of `t`.
* `TauCeti.CoordTensor.exists_submatrix_flattening_npowRec_eq_kroneckerPi`: the Kronecker power
  of the flattening of `t` is a submatrix of the flattening of `npowRec n t`.
* `TauCeti.CoordTensor.flattening_eq_kroneckerPi_mul_mul_transpose`: the flattening of a
  restriction `kroneckerPi A *ᵥ t.coeff` is `(⊗_{p ∈ S} A p) * t.flattening S * (⊗_{p ∉ S} A p)ᵀ`.
* `TauCeti.CoordTensor.restrictLE.flatRank_le`,
  `TauCeti.CoordTensor.flatRank_le_card_mul_of_coeff_eq_sum`: the flattening rank does not
  increase under restriction, and a sum of `m` restrictions of `t` has flattening rank at most
  `m` times that of `t`.
* `TauCeti.CoordTensor.flatRank_eq_of_antisymmRel`: equivalent tensors have the same flattening
  ranks.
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

/-- Applying `f` to the coordinates of `t` applies it to the entries of its flattenings. -/
@[simp]
theorem flattening_map {G : Type*} (t : CoordTensor F ι) (f : F → G) (S : Finset ι)
    [DecidablePred (· ∈ S)] : (t.map f).flattening S = (t.flattening S).map f := by
  ext x y
  simp only [flattening_apply, coeff_map, Matrix.map_apply, dim_map]

/-- Every coordinate of `t` is an entry of its flattening: the entry at the two parts of an index
tuple `x` is the coordinate at `x`. -/
theorem flattening_apply_restrict (t : CoordTensor F ι) (S : Finset ι) [DecidablePred (· ∈ S)]
    (x : ∀ p, Fin (t.dim p)) : t.flattening S (fun p => x p) (fun p => x p) = t.coeff x := by
  rw [flattening_apply]
  exact congrArg t.coeff (Equiv.symm_apply_apply
    (Equiv.piEquivPiSubtypeProd (· ∈ S) fun p => Fin (t.dim p)) x)

/-- The flattening of `t` at `S` is zero exactly when all the coordinates of `t` vanish. -/
@[simp]
theorem flattening_eq_zero_iff [Zero F] {t : CoordTensor F ι} {S : Finset ι}
    [DecidablePred (· ∈ S)] : t.flattening S = 0 ↔ t.coeff = 0 := by
  constructor
  · intro h
    funext x
    rw [← flattening_apply_restrict t S x, h, Matrix.zero_apply, Pi.zero_apply]
  · intro h
    ext x y
    rw [flattening_apply, h, Pi.zero_apply, Matrix.zero_apply]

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

/-- Over a domain with the strong rank condition, such as a commutative domain or a field, the
flattening rank of `t` at `S` is `0` exactly when all the coordinates of `t` vanish. -/
@[simp]
theorem flatRank_eq_zero_iff [Ring F] [IsDomain F] [StrongRankCondition F]
    {t : CoordTensor F ι} {S : Finset ι} [DecidablePred (· ∈ S)] :
    t.flatRank S = 0 ↔ t.coeff = 0 := by
  -- The flattening has finitely many rows, as `S` is finite, so its rank in `ℕ∞` is finite.
  rw [flatRank_def, Matrix.rank_eq_zero_iff_of_eRank_ne_top
    (Matrix.eRank_ne_top_of_finite_height _), flattening_eq_zero_iff]

/-- A homomorphism of fields applied to the coordinates does not change the flattening rank. -/
@[simp]
theorem flatRank_map [Finite ι] {G : Type*} [Field F] [Field G] (t : CoordTensor F ι) (f : F →+* G)
    (S : Finset ι) [DecidablePred (· ∈ S)] : (t.map f).flatRank S = t.flatRank S := by
  rw [flatRank_def, flatRank_def, flattening_map, rank_map]

/-- When every party lies in `S`, the flattening of `t` at `S` has a single column, so its rank is
at most `1`. -/
theorem flatRank_le_one_of_forall_mem [Semiring F] [StrongRankCondition F]
    (t : CoordTensor F ι) {S : Finset ι} [DecidablePred (· ∈ S)] (h : ∀ p, p ∈ S) :
    t.flatRank S ≤ 1 := by
  have : IsEmpty {p // p ∉ S} := ⟨fun p => p.property (h p)⟩
  rw [flatRank_def]
  exact (Matrix.rank_le_card_width _).trans_eq Fintype.card_unique

/-- When no party lies in `S`, the flattening of `t` at `S` has a single row, so its rank is at
most `1`. -/
theorem flatRank_le_one_of_forall_notMem [Semiring F] [StrongRankCondition F]
    (t : CoordTensor F ι) {S : Finset ι} [DecidablePred (· ∈ S)] (h : ∀ p, p ∉ S) :
    t.flatRank S ≤ 1 := by
  have : IsEmpty {p // p ∈ S} := ⟨fun p => h p p.property⟩
  rw [flatRank_def]
  exact (Matrix.rank_le_card_height _).trans_eq Fintype.card_unique

/-- For a tensor on a finite set `S` of parties lying in `A` or in its complement, the flattening
across the parties lying in `A` has a single column or a single row, so its rank is at most `1`. -/
theorem flatRank_filter_le_one_of_forall [Semiring F] [StrongRankCondition F] {S : Finset ι}
    {A : Set ι} [DecidablePred fun s : S => (s : ι) ∈ A]
    [DecidablePred (· ∈ Finset.univ.filter fun s : S => (s : ι) ∈ A)]
    (h : (∀ s ∈ S, s ∈ A) ∨ ∀ s ∈ S, s ∉ A) (T : CoordTensor F S) :
    T.flatRank (Finset.univ.filter fun s : S => (s : ι) ∈ A) ≤ 1 :=
  h.elim (fun h => flatRank_le_one_of_forall_mem T fun s => by simpa using h s s.property)
    fun h => flatRank_le_one_of_forall_notMem T fun s => by simpa using h s s.property

/-- The unit tensor has flattening rank `1` at every cut: its flattening is the `1 × 1` matrix with
entry `1`. -/
@[simp]
theorem flatRank_one [Semiring F] [StrongRankCondition F] (S : Finset ι) [DecidablePred (· ∈ S)] :
    (1 : CoordTensor F ι).flatRank S = 1 := by
  -- Every party has dimension `1`, so there is a single row and a single column.
  let e (P : ι → Prop) : (∀ p : Subtype P, Fin ((1 : CoordTensor F ι).dim p)) ≃ Unit :=
    { toFun _ := ()
      invFun _ _ := ⟨0, Nat.one_pos⟩
      left_inv x := funext fun p => Fin.ext (Nat.lt_one_iff.1 (x p).isLt).symm
      right_inv _ := rfl }
  have key : (1 : CoordTensor F ι).flattening S = (1 : Matrix Unit Unit F).submatrix
      (e (· ∈ S)) (e (· ∉ S)) := by
    ext x y
    simp
  rw [flatRank_def, key, rank_submatrix, rank_one, Fintype.card_unit]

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

/-- The flattening of a Kronecker product is the Kronecker product of the flattenings, with its
rows and columns reindexed along bijections: each index of `s * t` is read as a pair. -/
theorem exists_flattening_mul_eq_submatrix [Mul F] (s t : CoordTensor F ι) :
    ∃ (e : (∀ p : {p // p ∈ S}, Fin ((s * t).dim p)) ≃
        (∀ p : {p // p ∈ S}, Fin (s.dim p)) × ∀ p : {p // p ∈ S}, Fin (t.dim p))
      (f : (∀ p : {p // p ∉ S}, Fin ((s * t).dim p)) ≃
        (∀ p : {p // p ∉ S}, Fin (s.dim p)) × ∀ p : {p // p ∉ S}, Fin (t.dim p)),
      (s * t).flattening S = (s.flattening S ⊗ₖ t.flattening S).submatrix e f := by
  -- The index of `s * t` at a party has the type `Fin (s.dim p * t.dim p)` by definition
  -- (`dim_mul`), on which `finProdFinEquiv.symm` reads a pair.
  let e (P : ι → Prop) : (∀ p : Subtype P, Fin ((s * t).dim p)) ≃
      (∀ p : Subtype P, Fin (s.dim p)) × ∀ p : Subtype P, Fin (t.dim p) :=
    (Equiv.piCongrRight fun _ => finProdFinEquiv.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  -- The inverse of `finProdFinEquiv` reads an index by `Fin.divNat` and `Fin.modNat`, so the
  -- reindexing maps of `flattening_mul` are `e (· ∈ S)` and `e (· ∉ S)`.
  have he (P : ι → Prop) :
      ⇑(e P) = fun x => (fun p => (x p).divNat, fun p => (x p).modNat) := by
    funext x
    ext p <;> simp [e]
  exact ⟨e (· ∈ S), e (· ∉ S), by rw [flattening_mul, he, he]⟩

/-- **Flattening ranks are multiplicative.** Over a field, the flattening rank of a Kronecker
product is the product of the flattening ranks. -/
@[simp]
theorem flatRank_mul [Field F] [Finite ι] (s t : CoordTensor F ι) :
    (s * t).flatRank S = s.flatRank S * t.flatRank S := by
  obtain ⟨e, f, h⟩ := exists_flattening_mul_eq_submatrix S s t
  rw [flatRank_def, flatRank_def, flatRank_def, h, rank_submatrix, rank_kronecker]

/-- The flattening rank of the Kronecker power `npowRec n t` is the `n`-th power of the
flattening rank of `t`. -/
theorem flatRank_npowRec [Field F] [Finite ι] (t : CoordTensor F ι) (n : ℕ) :
    (npowRec n t).flatRank S = t.flatRank S ^ n := by
  induction n with
  | zero => rw [npowRec, pow_zero, flatRank_one]
  | succ n ih => rw [npowRec, pow_succ, flatRank_mul, ih]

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
    rw [npowRec]
    refine ⟨fun x p => finProdFinEquiv (ρ (Fin.init x) p, x (Fin.last n) p),
      fun y p => finProdFinEquiv (γ (Fin.init y) p, y (Fin.last n) p), ?_⟩
    ext x y
    have hxy := congrFun (congrFun h (Fin.init x)) (Fin.init y)
    simp only [submatrix_apply, kroneckerPi_apply, Fin.init_def] at hxy
    simp only [flattening_mul, submatrix_apply, kroneckerMap_apply, kroneckerPi_apply,
      Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv, Fin.prod_univ_castSucc, hxy,
      Fin.init_def]

end Mul

/-- Scaling every coordinate of `t` by `c` scales its flattening by `c`. -/
@[simp]
theorem flattening_smul [Mul F] (t : CoordTensor F ι) (S : Finset ι) [DecidablePred (· ∈ S)]
    (c : F) : (⟨t.dim, c • t.coeff⟩ : CoordTensor F ι).flattening S = c • t.flattening S := by
  ext x y
  simp

/-- The flattening of an ordinary sum of coordinate arrays of one format is the sum of their
flattenings. -/
theorem flattening_mk_sum [AddCommMonoid F] {d : ι → ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → (∀ p, Fin (d p)) → F) (S : Finset ι) [DecidablePred (· ∈ S)] :
    (⟨d, ∑ i ∈ s, f i⟩ : CoordTensor F ι).flattening S =
      ∑ i ∈ s, (⟨d, f i⟩ : CoordTensor F ι).flattening S := by
  -- Read the rows and columns of every flattening through the format `d`.
  let M : κ → Matrix (∀ p : {p // p ∈ S}, Fin (d p)) (∀ p : {p // p ∉ S}, Fin (d p)) F :=
    fun i => (⟨d, f i⟩ : CoordTensor F ι).flattening S
  change _ = ∑ i ∈ s, M i
  ext x y
  rw [flattening_apply, Matrix.sum_apply]
  dsimp only
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (flattening_apply (⟨d, f i⟩ : CoordTensor F ι) S x y).symm

/-- Scaling every coordinate of `t` by a non-zero-divisor `c` does not change the flattening
rank. -/
theorem flatRank_smul [CommRing F] [Finite ι] (t : CoordTensor F ι)
    (S : Finset ι) [DecidablePred (· ∈ S)] {c : F} (hc : c ∈ nonZeroDivisors F) :
    (⟨t.dim, c • t.coeff⟩ : CoordTensor F ι).flatRank S = t.flatRank S := by
  rw [flatRank_def, flatRank_def, flattening_smul, rank_smul_of_mem_nonZeroDivisors _ hc]

section Pad

variable {X : Type*} [DecidableEq X] {S S' : Finset X}

/-- **Flattening a padded tensor.** For `S ⊆ S'`, the flattening of `pad h T` across a cut `C'` of
`S'` is the flattening of `T` across the cut `C` of `S` that `C'` restricts to, with its rows and
columns reindexed by `padSubtypeEquiv`: the parties of `S' \ S` have dimension `1`. -/
theorem flattening_pad (h : S ⊆ S') (T : CoordTensor F S)
    {C : Finset S} {C' : Finset S'} [DecidablePred (· ∈ C)] [DecidablePred (· ∈ C')]
    (hC : ∀ s : S, s ∈ C ↔ ⟨s, h s.property⟩ ∈ C') :
    (pad h T).flattening C' =
      (T.flattening C).submatrix (padSubtypeEquiv h T (· ∈ C) (· ∈ C') hC)
        (padSubtypeEquiv h T (· ∉ C) (· ∉ C') fun s => not_congr (hC s)) := by
  ext x y
  rw [flattening_apply, submatrix_apply, flattening_apply, coeff_pad]
  refine congrArg T.coeff (funext fun s => Fin.ext ?_)
  by_cases hs : s ∈ C
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hs, (hC s).1 hs]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hs, mt (hC s).2 hs]

/-- **Padding preserves flattening ranks.** For `S ⊆ S'`, the flattening rank of `pad h T` across a
cut `C'` of `S'` is the flattening rank of `T` across the cut `C` of `S` that `C'` restricts to:
the parties of `S' \ S` have dimension `1`. -/
theorem flatRank_pad [Semiring F] (h : S ⊆ S') (T : CoordTensor F S)
    {C : Finset S} {C' : Finset S'} [DecidablePred (· ∈ C)] [DecidablePred (· ∈ C')]
    (hC : ∀ s : S, s ∈ C ↔ ⟨s, h s.property⟩ ∈ C') :
    (pad h T).flatRank C' = T.flatRank C := by
  rw [flatRank_def, flatRank_def, flattening_pad h T hC, rank_submatrix]

end Pad

section Restriction

variable [Fintype ι] [DecidableEq ι] (S : Finset ι) [DecidablePred (· ∈ S)]

/-- **Flattening a restriction.** If `s` is the restriction of `t` by matrices `A p`, its
flattening at `S` is `(⊗_{p ∈ S} A p) * t.flattening S * (⊗_{p ∉ S} A p)ᵀ`. -/
theorem flattening_eq_kroneckerPi_mul_mul_transpose [CommSemiring F] {s t : CoordTensor F ι}
    {A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F} (h : s.coeff = kroneckerPi A *ᵥ t.coeff) :
    s.flattening S = kroneckerPi (fun p : {p // p ∈ S} => A p) * t.flattening S *
      (kroneckerPi fun p : {p // p ∉ S} => A p)ᵀ := by
  ext x y
  -- `v` is the index tuple glued from `x` and `y`.
  set v := (Equiv.piEquivPiSubtypeProd (· ∈ S) fun p => Fin (s.dim p)).symm (x, y) with hv
  have hx : (fun p : {p // p ∈ S} => v p) = x := by
    funext p
    simp [hv, Equiv.piEquivPiSubtypeProd_symm_apply, p.property]
  have hy : (fun p : {p // p ∉ S} => v p) = y := by
    funext p
    simp [hv, Equiv.piEquivPiSubtypeProd_symm_apply, p.property]
  have ht : t.coeff = fun u => t.flattening S (fun p => u p) fun p => u p :=
    funext fun u => (flattening_apply_restrict t S u).symm
  rw [flattening_apply, ← hv, h, ht]
  -- `Equiv.sumCompl (· ∈ S)` sends both `.inl p` and `.inr p` to `p` by definition.
  refine (kroneckerPi_mulVec_comp_sum A (Equiv.sumCompl (· ∈ S)) (t.flattening S) v).trans ?_
  exact congrArg₂ (kroneckerPi (fun p : {p // p ∈ S} => A p) * t.flattening S *
    (kroneckerPi fun p : {p // p ∉ S} => A p)ᵀ) hx hy

/-- The flattening rank does not increase under restriction. -/
theorem flatRank_le_of_coeff_eq_kroneckerPi_mulVec [CommSemiring F] [StrongRankCondition F]
    {s t : CoordTensor F ι} {A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F}
    (h : s.coeff = kroneckerPi A *ᵥ t.coeff) :
    s.flatRank S ≤ t.flatRank S := by
  rw [flatRank_def, flatRank_def, flattening_eq_kroneckerPi_mul_mul_transpose S h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- **Flattening is monotone**: the flattening rank of a restriction of `t` is at most that of
`t`. -/
theorem restrictLE.flatRank_le [CommSemiring F] [StrongRankCondition F] {s t : CoordTensor F ι}
    (h : s.restrictLE t) : s.flatRank S ≤ t.flatRank S :=
  flatRank_le_of_coeff_eq_kroneckerPi_mulVec S (restrictLE_iff.1 h).choose_spec

/-- Equivalent tensors, restrictions of each other, have the same flattening ranks. -/
theorem flatRank_eq_of_antisymmRel [CommSemiring F] [StrongRankCondition F] {s t : CoordTensor F ι}
    (h : AntisymmRel restrictLE s t) : s.flatRank S = t.flatRank S :=
  (restrictLE.flatRank_le S h.1).antisymm (restrictLE.flatRank_le S h.2)

/-- A tensor whose coordinates are a sum of `|κ|` restrictions of `t` has flattening rank at most
`|κ|` times that of `t`. -/
theorem flatRank_le_card_mul_of_coeff_eq_sum [Field F] {κ : Type*} [Fintype κ]
    {s t : CoordTensor F ι} {A : κ → ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F}
    (h : s.coeff = ∑ k, kroneckerPi (A k) *ᵥ t.coeff) :
    s.flatRank S ≤ Fintype.card κ * t.flatRank S := by
  -- The flattening of `s` is the sum of the flattenings of the summands.
  have hsum : s.flattening S = ∑ k, kroneckerPi (fun p : {p // p ∈ S} => A k p) *
      t.flattening S * (kroneckerPi fun p : {p // p ∉ S} => A k p)ᵀ := by
    obtain ⟨d, c⟩ := s
    dsimp only at A h ⊢
    rw [h, flattening_mk_sum]
    exact Finset.sum_congr rfl fun k _ => flattening_eq_kroneckerPi_mul_mul_transpose S rfl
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
