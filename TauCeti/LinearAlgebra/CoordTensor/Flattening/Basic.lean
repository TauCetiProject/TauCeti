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
`TauCeti.CoordTensor.flatRank_le_one_of_forall_notMem`).

## Main results

* `TauCeti.CoordTensor.flattening_mul`, `TauCeti.CoordTensor.flatRank_mul_le`: the flattening of a
  Kronecker product `s * t` is the Kronecker product of the flattenings, read through the
  indices of `s * t`, so the flattening rank is submultiplicative.
* `TauCeti.CoordTensor.flatRank_mul`: over a field, the flattening rank is multiplicative under
  the Kronecker product.
* `TauCeti.CoordTensor.flatRank_smul`: scaling every coordinate by a non-zero-divisor does not
  change the flattening rank.
* `TauCeti.CoordTensor.flatRank_pad`: padding with parties of dimension `1` does not change the
  flattening rank across a cut that restricts to the given cut.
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

/-- The flattening of `t` at `S` is zero exactly when all the coordinates of `t` vanish. -/
@[simp]
theorem flattening_eq_zero_iff [Zero F] {t : CoordTensor F ι} {S : Finset ι}
    [DecidablePred (· ∈ S)] : t.flattening S = 0 ↔ t.coeff = 0 := by
  constructor
  · intro h
    funext x
    have hx := congrFun (congrFun h
      (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p)) x).1)
      (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p)) x).2
    rwa [flattening_apply, Prod.mk.eta, Equiv.symm_apply_apply] at hx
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

/-- **Flattening ranks are multiplicative.** Over a field, the flattening rank of a Kronecker
product is the product of the flattening ranks. -/
@[simp]
theorem flatRank_mul [Field F] [Finite ι] (s t : CoordTensor F ι) :
    (s * t).flatRank S = s.flatRank S * t.flatRank S := by
  -- Reading each index of `s * t` as a pair is a bijection on the rows and on the columns.
  let e (P : ι → Prop) : (∀ p : Subtype P, Fin (s.dim p * t.dim p)) ≃
      (∀ p : Subtype P, Fin (s.dim p)) × ∀ p : Subtype P, Fin (t.dim p) :=
    (Equiv.piCongrRight fun _ => finProdFinEquiv.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  -- The inverse of `finProdFinEquiv` reads an index by `Fin.divNat` and `Fin.modNat`, so the
  -- reindexing maps of `flattening_mul` are `e (· ∈ S)` and `e (· ∉ S)`.
  have he (P : ι → Prop) :
      ⇑(e P) = fun x => (fun p => (x p).divNat, fun p => (x p).modNat) := by
    funext x
    ext p <;> simp [e]
  rw [flatRank_def, flatRank_def, flatRank_def, ← rank_kronecker, flattening_mul,
    ← rank_submatrix _ (e (· ∈ S)) (e (· ∉ S)), he, he]
  -- The two sides differ only in the row and column types `Fin ((s * t).dim p)` and
  -- `Fin (s.dim p * t.dim p)`, which agree by definition (`dim_mul`).
  rfl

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

/-- Scaling every coordinate of `t` by a non-zero-divisor `c` does not change the flattening
rank. -/
theorem flatRank_smul [CommRing F] [Finite ι] (t : CoordTensor F ι)
    (S : Finset ι) [DecidablePred (· ∈ S)] {c : F} (hc : c ∈ nonZeroDivisors F) :
    (⟨t.dim, c • t.coeff⟩ : CoordTensor F ι).flatRank S = t.flatRank S := by
  have h : (⟨t.dim, c • t.coeff⟩ : CoordTensor F ι).flattening S = c • t.flattening S := by
    ext x y
    simp
  rw [flatRank_def, flatRank_def, h, rank_smul_of_mem_nonZeroDivisors _ hc]

section Pad

variable {X : Type*} [DecidableEq X] {S S' : Finset X}

/-- **Padding preserves flattening ranks.** For `S ⊆ S'`, the flattening rank of `pad h T` across a
cut `C'` of `S'` is the flattening rank of `T` across the cut `C` of `S` that `C'` restricts to:
the parties of `S' \ S` have dimension `1`. -/
theorem flatRank_pad [Semiring F] [StrongRankCondition F] (h : S ⊆ S') (T : CoordTensor F S)
    {C : Finset S} {C' : Finset S'} [DecidablePred (· ∈ C)] [DecidablePred (· ∈ C')]
    (hC : ∀ s : S, s ∈ C ↔ ⟨s, h s.property⟩ ∈ C') :
    (pad h T).flatRank C' = T.flatRank C := by
  -- Restricting the rows and the columns of the flattening of `pad h T` to the parties of `S`
  -- gives maps `r` and `c` onto the rows and the columns of the flattening of `T`, with right
  -- inverses `r'` and `c'` that put the only index `0` at the parties of `S' \ S`.
  let r (x : ∀ p : {p // p ∈ C'}, Fin ((pad h T).dim p)) (q : {q // q ∈ C}) : Fin (T.dim q) :=
    Fin.cast (dim_pad_of_mem h T q.val.property)
      (x ⟨⟨q.val, h q.val.property⟩, (hC q.val).1 q.property⟩)
  let c (y : ∀ p : {p // p ∉ C'}, Fin ((pad h T).dim p)) (q : {q // q ∉ C}) : Fin (T.dim q) :=
    Fin.cast (dim_pad_of_mem h T q.val.property)
      (y ⟨⟨q.val, h q.val.property⟩, fun hq => q.property ((hC q.val).2 hq)⟩)
  let r' (x : ∀ q : {q // q ∈ C}, Fin (T.dim q)) (p : {p // p ∈ C'}) : Fin ((pad h T).dim p) :=
    if hp : (p.val : X) ∈ S then
      Fin.cast (dim_pad_of_mem h T hp).symm (x ⟨⟨p.val, hp⟩, (hC _).2 p.property⟩)
    else Fin.cast (dim_pad_of_notMem h T hp).symm 0
  let c' (y : ∀ q : {q // q ∉ C}, Fin (T.dim q)) (p : {p // p ∉ C'}) : Fin ((pad h T).dim p) :=
    if hp : (p.val : X) ∈ S then
      Fin.cast (dim_pad_of_mem h T hp).symm (y ⟨⟨p.val, hp⟩, fun hq => p.property ((hC _).1 hq)⟩)
    else Fin.cast (dim_pad_of_notMem h T hp).symm 0
  have hr (x) : r (r' x) = x := by
    funext q
    simp [r, r', q.val.property]
  have hc (y) : c (c' y) = y := by
    funext q
    simp [c, c', q.val.property]
  have key : (pad h T).flattening C' = (T.flattening C).submatrix r c := by
    ext x y
    rw [flattening_apply, submatrix_apply, flattening_apply, coeff_pad]
    refine congrArg T.coeff (funext fun s => Fin.ext ?_)
    by_cases hs : s ∈ C
    · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hs, (hC s).1 hs, r]
    · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hs, mt (hC s).2 hs, c]
  have key' : T.flattening C = ((pad h T).flattening C').submatrix r' c' := by
    rw [key, submatrix_submatrix]
    ext x y
    simp [hr, hc]
  refine le_antisymm ?_ ?_
  · rw [flatRank_def, flatRank_def, key]
    exact rank_submatrix_le_of_finite_width _ _ _
  · rw [flatRank_def, flatRank_def, key']
    exact rank_submatrix_le_of_finite_width _ _ _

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
