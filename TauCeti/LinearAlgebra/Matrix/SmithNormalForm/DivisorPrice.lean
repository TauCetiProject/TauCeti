/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.SoftMaximum.WithBot
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.AbsoluteValue.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Determinant.Valuation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Soft maxima of the elementary divisors of a matrix

Let `v` be a nonarchimedean absolute value on a field `K`, with valuation ring `O_v`. Every matrix
`M` over `K`, with rows and columns indexed by finite types, has elementary divisors `d₁, d₂, …`
over `O_v` (`Matrix.exists_isRectDiag_eq_mul_mul_of_isNonarchimedean`). For a real `g`,
`Matrix.divisorPrice v g M` is the soft maximum `soft_g(log₂ v(d₁), log₂ v(d₂), …)`
(`TauCeti.softMax`), the zero divisors contributing `-∞`; for `g > 0` it is
`g · log₂ ∑_i v(d_i) ^ (1 / g)`, and for `g ≤ 0` it is `log₂ v(d₁)`, the logarithm of the largest
absolute value of an entry of `M`.

The value does not depend on the choice of the elementary divisors: it may be computed from any
factorization `M = B * A * C` with `A = B' * M * C'`, where `B`, `B'`, `C`, `C'` have entries in
`O_v` and `A` has at most one nonzero entry in each row and each column
(`Matrix.divisorPrice_eq_softMax`), the entries of `A` playing the role of the divisors. Indeed, for
`ε ≥ 0` the number of entries of `A` of absolute value larger than `ε` is the least rank of a matrix
whose entries are all within `ε` of those of `M`. This count only decreases when `M` is multiplied
on either side by matrices over `O_v`, so the soft maximum does as well
(`Matrix.divisorPrice_mul_mul_le`). The function `M ↦ divisorPrice v g M` therefore behaves like a
price of matrices:

* it is `⊥` exactly at the zero matrix (`Matrix.divisorPrice_eq_bot_iff`);
* scaling by `c ≠ 0` adds `log₂ v(c)` (`Matrix.divisorPrice_smul`);
* it is additive under the Kronecker product, whose elementary divisors are the products of those
  of its factors (`Matrix.divisorPrice_kronecker`);
* for matrices with pairwise disjoint sets of nonzero rows and pairwise disjoint sets of nonzero
  columns, the value of the sum is the soft maximum of the values of the summands
  (`Matrix.divisorPrice_sum_of_pairwise_disjoint`);
* with a single column or a single row, it is the logarithm of the largest absolute value of an
  entry (`Matrix.divisorPrice_of_subsingleton_right`, `Matrix.divisorPrice_of_subsingleton_left`);
* for `g ≥ 0` and a nonzero matrix with entries in `O_v`, it is at most `g · log₂ rank M`
  (`Matrix.divisorPrice_le_mul_logb_rank`).

These are the laws of the samples of the cut prices of tensors at a finite place: the sample of a
tensor is the value of `divisorPrice` at its flattening across the cut.

## Main definitions

* `Matrix.divisorPrice`: the soft maximum of the logarithms of the absolute values of the
  elementary divisors.

## Main results

* `Matrix.divisorPrice_eq_softMax`: the value through any factorization by matrices over `O_v`
  with a middle factor having at most one nonzero entry in each row and column.
* `Matrix.divisorPrice_mul_mul_le`: monotonicity under multiplication by matrices over `O_v`.
* `Matrix.divisorPrice_submatrix`: invariance under reindexing the rows and columns.
* `Matrix.divisorPrice_transpose`: invariance under transposition.
* `Matrix.divisorPrice_of_nonpos`: for `g ≤ 0`, the logarithm of the largest absolute value of an
  entry.
* `Matrix.divisorPrice_eq_bot_iff`, `Matrix.divisorPrice_smul`, `Matrix.divisorPrice_kronecker`,
  `Matrix.divisorPrice_sum_of_pairwise_disjoint`, `Matrix.divisorPrice_of_subsingleton_right`,
  `Matrix.divisorPrice_of_subsingleton_left`, `Matrix.divisorPrice_le_mul_logb_rank`: the laws
  listed above.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. Section A1 states
  the value of a local price at a matrix through its elementary divisors.
-/

public section

noncomputable section

open Finset TauCeti
open scoped Kronecker

namespace Matrix

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

/-- `log₂ v(x)` in `ℝ ∪ {-∞}`, with the value `⊥` at `0`. -/
private def logbAbv (v : AbsoluteValue K ℝ) (x : K) : WithBot ℝ :=
  if v x = 0 then ⊥ else ((Real.logb 2 (v x) : ℝ) : WithBot ℝ)

private theorem logbAbv_eq_bot_iff {x : K} : logbAbv v x = ⊥ ↔ x = 0 := by
  by_cases hx : x = 0 <;> simp [logbAbv, hx]

private theorem logbAbv_of_ne_zero {x : K} (hx : x ≠ 0) :
    logbAbv v x = ((Real.logb 2 (v x) : ℝ) : WithBot ℝ) := by
  simp [logbAbv, hx]

private theorem logbAbv_mul (x y : K) : logbAbv v (x * y) = logbAbv v x + logbAbv v y := by
  by_cases hx : x = 0
  · simp [logbAbv, hx]
  by_cases hy : y = 0
  · simp [logbAbv, hy]
  rw [logbAbv_of_ne_zero hx, logbAbv_of_ne_zero hy, logbAbv_of_ne_zero (mul_ne_zero hx hy),
    map_mul, Real.logb_mul (v.ne_zero hx) (v.ne_zero hy), WithBot.coe_add]

/-- A real threshold `t` lies below `log₂ v(x)` exactly when `2 ^ t < v(x)`. -/
private theorem coe_lt_logbAbv_iff (t : ℝ) (x : K) :
    (t : WithBot ℝ) < logbAbv v x ↔ (2 : ℝ) ^ t < v x := by
  by_cases hx : x = 0
  · simp [logbAbv, hx, (Real.rpow_pos_of_pos two_pos t).not_gt]
  · rw [logbAbv_of_ne_zero hx, WithBot.coe_lt_coe, Real.lt_logb_iff_rpow_lt one_lt_two (v.pos hx)]

private theorem logbAbv_le_logbAbv {x y : K} (h : v x ≤ v y) : logbAbv v x ≤ logbAbv v y := by
  by_cases hx : x = 0
  · simp [logbAbv, hx]
  have hy : y ≠ 0 := fun hy => hx (v.eq_zero.1 (le_antisymm (by simpa [hy] using h) (v.nonneg x)))
  rw [logbAbv_of_ne_zero hx, logbAbv_of_ne_zero hy, WithBot.coe_le_coe]
  exact Real.logb_le_logb_of_le one_lt_two (v.pos hx) h

/-- The product of two elements of absolute value at most `1` has absolute value at most `1`. -/
private theorem abv_mul_le_one {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg b) ha).trans hb

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

section Witness

/-- **A lower bound on ranks of approximations.** If `X * M * Y` is the diagonal matrix of `d`, with
`X` and `Y` over the valuation ring of the nonarchimedean absolute value `v` and every `d t` of
absolute value larger than `ε ≥ 0`, then every matrix whose entries are within `ε` of those of `M`
has rank at least the number of indices `t`. -/
private theorem card_le_rank_of_mul_mul_eq_diagonal (hv : IsNonarchimedean v) {τ : Type*}
    [Fintype τ] [DecidableEq τ] {M Z : Matrix ι κ K} {X : Matrix τ ι K} {Y : Matrix κ τ K}
    {d : τ → K} {ε : ℝ} (hε : 0 ≤ ε) (hX : ∀ t i, v (X t i) ≤ 1) (hY : ∀ j t, v (Y j t) ≤ 1)
    (hXY : X * M * Y = diagonal d) (hd : ∀ t, ε < v (d t)) (hZ : ∀ i j, v (M i j - Z i j) ≤ ε) :
    Fintype.card τ ≤ Z.rank := by
  let : LinearOrder τ := LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
  set N := X * Z * Y
  -- `N` is entrywise within `ε` of the diagonal matrix of `d`.
  have hN (t u : τ) : v (diagonal d t u - N t u) ≤ ε := by
    rw [← Matrix.sub_apply, ← hXY, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact abv_mul_mul_apply_le_of_isNonarchimedean hv hε (hX t) (fun i j => hZ i j) fun j => hY j u
  have hdiag (t : τ) : v (N t t) = v (d t) := by
    have h := hN t t
    rw [diagonal_apply_eq] at h
    have hlt : v (N t t - d t) < v (d t) := by rw [v.map_sub]; exact h.trans_lt (hd t)
    simpa using IsNonarchimedean.add_eq_left_of_lt (fun a => v.map_neg a) hlt hv
  have hoff (t u : τ) (htu : t ≠ u) : v (N t u) < v (N t t) := by
    have h := hN t u
    rw [diagonal_apply_ne _ htu, zero_sub, v.map_neg] at h
    exact hdiag t ▸ h.trans_lt (hd t)
  -- Through the valuation of the valuation ring, `N` has a dominant diagonal, so it is invertible.
  set w := (v.valuationSubring hv).valuation
  have hw {x y : K} (h : v x < v y) : w x < w y :=
    (lt_iff_lt_of_le_iff_le (v.valuation_valuationSubring_le_iff hv)).2 h
  have hdet : N.det ≠ 0 := det_ne_zero_of_valuation_row N w
    (fun t => w.ne_zero_iff.2 (v.pos_iff.1 (hε.trans_lt ((hd t).trans_eq (hdiag t).symm))))
    (fun t u hut => (hw (hoff t u hut.ne')).le) fun t u htu => hw (hoff t u htu.ne)
  calc Fintype.card τ = N.rank := (rank_of_isUnit N ((isUnit_iff_isUnit_det N).2
        (isUnit_iff_ne_zero.2 hdet))).symm
    _ ≤ (X * Z).rank := rank_mul_le_left _ _
    _ ≤ Z.rank := rank_mul_le_right _ _

omit [Fintype ι] [Fintype κ] in
/-- With at most `#s` nonzero entries, all at positions in `s`, a matrix has rank at most `#s`. -/
private theorem rank_le_card_of_forall_ne_zero_mem [Finite κ] {A : Matrix ι κ K}
    (s : Finset (ι × κ)) (hs : ∀ i j, A i j ≠ 0 → (i, j) ∈ s) : A.rank ≤ #s := by
  classical
  refine (A.rank_le_card_of_support_subset (s.image Prod.fst) fun i hi => ?_).trans card_image_le
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  exact mem_image.2 ⟨(i, j), hs i j hj, rfl⟩

omit [Fintype ι] [Fintype κ] in
/-- The rank of a finite sum of matrices is at most the sum of their ranks. -/
private theorem rank_sum_le [Finite κ] {τ : Type*} (s : Finset τ) (M : τ → Matrix ι κ K) :
    (∑ t ∈ s, M t).rank ≤ ∑ t ∈ s, (M t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [sum_insert ht, sum_insert ht]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The ultrametric inequality for a finite sum, with a bound `ε ≥ 0` on every summand. -/
private theorem abv_sum_le (hv : IsNonarchimedean v) {τ : Type*} {s : Finset τ} {f : τ → K}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t ∈ s, v (f t) ≤ ε) : v (∑ t ∈ s, f t) ≤ ε := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hε
  exact (hv.apply_sum_le_sup hs).trans (sup'_le hs _ h)

end Witness

section Form

/-- `A` is a form of `M` over the valuation ring of `v`: `M = B * A * C` and `A = B' * M * C'` with
`B`, `B'`, `C`, `C'` over the valuation ring, and `A` has at most one nonzero entry in each row and
each column. The entries of `A` are then the elementary divisors of `M`, up to units. -/
private structure IsForm (v : AbsoluteValue K ℝ) (M A : Matrix ι κ K) : Prop where
  row : ∀ i j j', A i j ≠ 0 → A i j' ≠ 0 → j = j'
  col : ∀ i i' j, A i j ≠ 0 → A i' j ≠ 0 → i = i'
  exists_eq : ∃ (B B' : Matrix ι ι K) (C C' : Matrix κ κ K), (∀ i j, v (B i j) ≤ 1) ∧
    (∀ i j, v (B' i j) ≤ 1) ∧ (∀ i j, v (C i j) ≤ 1) ∧ (∀ i j, v (C' i j) ≤ 1) ∧
    M = B * A * C ∧ B' * M * C' = A

/-- An approximation of `M` of rank at most the number of entries of a form `A` of absolute value
larger than `ε`: drop the other entries of `A`. -/
private theorem IsForm.exists_rank_le {M A : Matrix ι κ K} (hA : IsForm v M A)
    (hv : IsNonarchimedean v) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ Z : Matrix ι κ K, Z.rank ≤ #{p : ι × κ | ε < v (A p.1 p.2)} ∧
      ∀ i j, v (M i j - Z i j) ≤ ε := by
  classical
  obtain ⟨B, -, C, -, hB, -, hC, -, hM, -⟩ := hA.exists_eq
  let A' : Matrix ι κ K := of fun i j => if ε < v (A i j) then A i j else 0
  refine ⟨B * A' * C, (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    (rank_le_card_of_forall_ne_zero_mem _ fun i j hij => ?_)), fun i j => ?_⟩
  · simp only [A', of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hij
    simpa using hij.1
  · rw [hM, ← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine abv_mul_mul_apply_le_of_isNonarchimedean hv hε (hB i) (fun k l => ?_) fun l => hC l j
    simp only [A', Matrix.sub_apply, of_apply]
    split_ifs with h
    · simpa using hε
    · simpa using le_of_not_gt h

/-- The diagonal of a form `A`, on its entries of absolute value larger than `ε ≥ 0`, is the
diagonal matrix `X * M * Y` for `X` and `Y` over the valuation ring. -/
private theorem IsForm.exists_mul_mul_eq_diagonal [DecidableEq ι] [DecidableEq κ]
    {M A : Matrix ι κ K} (hA : IsForm v M A) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (X : Matrix {p : ι × κ // ε < v (A p.1 p.2)} ι K)
      (Y : Matrix κ {p : ι × κ // ε < v (A p.1 p.2)} K),
      (∀ t i, v (X t i) ≤ 1) ∧ (∀ j t, v (Y j t) ≤ 1) ∧
        X * M * Y = diagonal fun p => A p.val.1 p.val.2 := by
  obtain ⟨-, B', -, C', -, hB', -, hC', -, hA'⟩ := hA.exists_eq
  refine ⟨B'.submatrix (fun p => p.val.1) id, C'.submatrix id fun p => p.val.2,
    fun t i => hB' _ _, fun j t => hC' _ _, ?_⟩
  ext p q
  have h : (B'.submatrix (fun p : {p : ι × κ // ε < v (A p.1 p.2)} => p.val.1) id * M *
      C'.submatrix id fun p => p.val.2) p q = (B' * M * C') p.val.1 q.val.2 :=
    -- the two sides are the same sums, as `submatrix` only reindexes the entries
    rfl
  rw [hA'] at h
  rw [h, diagonal_apply]
  split_ifs with hpq
  · rw [hpq]
  · -- An entry of `A` in the row of `p` and the column of `q` would force `p = q`.
    by_contra hne
    exact hpq (Subtype.ext (Prod.ext (hA.col _ _ _ hne (v.pos_iff.1 (hε.trans_lt q.property)))
      (hA.row _ _ _ hne (v.pos_iff.1 (hε.trans_lt p.property))).symm))

/-- **Comparison of counts.** If `A` is a form of `M` and `A'` a form of `X * M * Y`, with `X` and
`Y` over the valuation ring, then for `ε ≥ 0` at most as many entries of `A'` as of `A` have
absolute value larger than `ε`. -/
private theorem IsForm.card_lt_le {M A : Matrix ι κ K} (hA : IsForm v M A)
    {M' A' : Matrix ι' κ' K} (hA' : IsForm v M' A') (hv : IsNonarchimedean v)
    {X : Matrix ι' ι K} {Y : Matrix κ κ' K} (hX : ∀ i j, v (X i j) ≤ 1) (hY : ∀ i j, v (Y i j) ≤ 1)
    (hM : M' = X * M * Y) {ε : ℝ} (hε : 0 ≤ ε) :
    #{p : ι' × κ' | ε < v (A' p.1 p.2)} ≤ #{p : ι × κ | ε < v (A p.1 p.2)} := by
  classical
  obtain ⟨Z, hZ, hMZ⟩ := hA.exists_rank_le hv hε
  obtain ⟨X', Y', hX', hY', hXY⟩ := hA'.exists_mul_mul_eq_diagonal hε
  rw [← Fintype.card_subtype]
  refine (card_le_rank_of_mul_mul_eq_diagonal hv hε hX' hY' hXY (fun p => p.property)
    (Z := X * Z * Y) fun i j => ?_).trans ((rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans hZ))
  rw [hM, ← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact abv_mul_mul_apply_le_of_isNonarchimedean hv hε (hX i) (fun k l => by
    simpa using hMZ k l) fun l => hY l j

/-- Every matrix over `K` has a form: its elementary divisors over the valuation ring. -/
private theorem exists_isForm (hv : IsNonarchimedean v) (M : Matrix ι κ K) :
    ∃ A, IsForm v M A := by
  classical
  set O := v.valuationSubring hv
  let e := Fintype.equivFin ι
  let f := Fintype.equivFin κ
  obtain ⟨U, D, V, hD, -, hM⟩ :=
    exists_isRectDiag_eq_mul_mul_of_isNonarchimedean hv (M.submatrix e.symm f.symm)
  have hint {n : ℕ} (W : GL (Fin n) O) (i j : Fin n) :
      v ((GeneralLinearGroup.map O.subtype W).val i j) ≤ 1 := by
    rw [GeneralLinearGroup.map_apply]
    exact (v.mem_valuationSubring_iff hv).1 (W.val i j).property
  have hD' : (GeneralLinearGroup.map O.subtype U⁻¹).val * M.submatrix e.symm f.symm *
      (GeneralLinearGroup.map O.subtype V⁻¹).val = D := by
    rw [hM, map_inv, map_inv]
    exact (GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq _ _).2 rfl
  set U₀ := (GeneralLinearGroup.map O.subtype U).val
  set V₀ := (GeneralLinearGroup.map O.subtype V).val
  set U₁ := (GeneralLinearGroup.map O.subtype U⁻¹).val
  set V₁ := (GeneralLinearGroup.map O.subtype V⁻¹).val
  refine ⟨D.submatrix e f, fun i j j' hj hj' => ?_, fun i i' j hi hi' => ?_,
    U₀.submatrix e e, U₁.submatrix e e, V₀.submatrix f f, V₁.submatrix f f,
    fun i j => hint U _ _, fun i j => hint U⁻¹ _ _, fun i j => hint V _ _,
    fun i j => hint V⁻¹ _ _, ?_, ?_⟩
  · exact f.injective (Fin.ext ((not_imp_comm.1 (@hD _ _) hj).symm.trans (not_imp_comm.1
      (@hD _ _) hj')))
  · exact e.injective (Fin.ext ((not_imp_comm.1 (@hD _ _) hi).trans (not_imp_comm.1
      (@hD _ _) hi').symm))
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, ← hM]
    simp
  · conv_lhs => rw [show M = (M.submatrix e.symm f.symm).submatrix e f by simp]
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hD']

/-- The counts of the entries above a threshold agree for any two forms of one matrix. -/
private theorem IsForm.card_lt_eq {M A A' : Matrix ι κ K} (hA : IsForm v M A) (hA' : IsForm v M A')
    (hv : IsNonarchimedean v) {ε : ℝ} (hε : 0 ≤ ε) :
    #{p : ι × κ | ε < v (A' p.1 p.2)} = #{p : ι × κ | ε < v (A p.1 p.2)} := by
  classical
  have h1 : ∀ i j, v ((1 : Matrix ι ι K) i j) ≤ 1 := fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h1' : ∀ i j, v ((1 : Matrix κ κ K) i j) ≤ 1 := fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  exact le_antisymm (hA.card_lt_le hA' hv h1 h1' (by simp) hε)
    (hA'.card_lt_le hA hv h1 h1' (by simp) hε)

end Form

/-- The soft maximum `soft_g(log₂ v(d₁), log₂ v(d₂), …)` of the logarithms of the absolute values of
the elementary divisors `d₁, d₂, …` of `M` over the valuation ring of the nonarchimedean absolute
value `v`, a zero divisor contributing `-∞`. For `g > 0` it is `g · log₂ ∑_i v(d_i) ^ (1 / g)`. It
is `⊥` exactly at the zero matrix. The definition is meant for a nonarchimedean `v`; for other
absolute values its value carries no meaning. -/
def divisorPrice (v : AbsoluteValue K ℝ) (g : ℝ) (M : Matrix ι κ K) : WithBot ℝ := by
  classical exact
    if h : ∃ A, IsForm v M A then softMax g fun p : ι × κ => logbAbv v (h.choose p.1 p.2) else ⊥

variable {g : ℝ}

/-- The value through a form, as a soft maximum over all its entries. -/
private theorem IsForm.divisorPrice_eq {M A : Matrix ι κ K} (hA : IsForm v M A)
    (hv : IsNonarchimedean v) :
    divisorPrice v g M = softMax g fun p : ι × κ => logbAbv v (A p.1 p.2) := by
  unfold divisorPrice
  split_ifs with h
  · refine softMax_eq_softMax_of_card_lt_eq fun t => ?_
    simp only [coe_lt_logbAbv_iff]
    exact hA.card_lt_eq h.choose_spec hv (Real.rpow_pos_of_pos two_pos t).le
  · exact absurd ⟨A, hA⟩ h

/-- **The value through a factorization.** If `M = B * A * C` and `A = B' * M * C'`, with `B`,
`B'`, `C`, `C'` over the valuation ring of the nonarchimedean absolute value `v`, and `A` has at
most one nonzero entry in each row and each column, then `divisorPrice v g M` is the soft maximum
of `log₂ v(a)` over the entries `a` of `A`, the zero entries contributing `-∞`. -/
theorem divisorPrice_eq_softMax (hv : IsNonarchimedean v) {M A : Matrix ι κ K}
    (hrow : ∀ i j j', A i j ≠ 0 → A i j' ≠ 0 → j = j')
    (hcol : ∀ i i' j, A i j ≠ 0 → A i' j ≠ 0 → i = i') {B B' : Matrix ι ι K} {C C' : Matrix κ κ K}
    (hB : ∀ i j, v (B i j) ≤ 1) (hB' : ∀ i j, v (B' i j) ≤ 1) (hC : ∀ i j, v (C i j) ≤ 1)
    (hC' : ∀ i j, v (C' i j) ≤ 1) (hM : M = B * A * C) (hA : B' * M * C' = A) :
    divisorPrice v g M = softMax g fun p : ι × κ =>
      if v (A p.1 p.2) = 0 then ⊥ else ((Real.logb 2 (v (A p.1 p.2)) : ℝ) : WithBot ℝ) :=
  IsForm.divisorPrice_eq ⟨hrow, hcol, B, B', C, C', hB, hB', hC, hC', hM, hA⟩ hv

/-- **Monotonicity under integral multiplication.** Multiplying a matrix on either side by
matrices over the valuation ring of the nonarchimedean absolute value `v`, of any sizes, does not
increase `divisorPrice`. -/
theorem divisorPrice_mul_mul_le (hv : IsNonarchimedean v) (M : Matrix ι κ K) {X : Matrix ι' ι K}
    {Y : Matrix κ κ' K} (hX : ∀ i j, v (X i j) ≤ 1) (hY : ∀ i j, v (Y i j) ≤ 1) :
    divisorPrice v g (X * M * Y) ≤ divisorPrice v g M := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨A', hA'⟩ := exists_isForm hv (X * M * Y)
  rw [hA.divisorPrice_eq hv, hA'.divisorPrice_eq hv]
  refine softMax_le_softMax_of_card_lt_le fun t => ?_
  simp only [coe_lt_logbAbv_iff]
  exact hA.card_lt_le hA' hv hX hY rfl (Real.rpow_pos_of_pos two_pos t).le

/-- Reindexing the rows and the columns along bijections does not change `divisorPrice`. -/
@[simp]
theorem divisorPrice_submatrix (hv : IsNonarchimedean v) (M : Matrix ι κ K) (e : ι' ≃ ι)
    (f : κ' ≃ κ) : divisorPrice v g (M.submatrix e f) = divisorPrice v g M := by
  classical
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hA'⟩ := hA.exists_eq
  have hform : IsForm v (M.submatrix e f) (A.submatrix e f) :=
    ⟨fun i j j' hj hj' => f.injective (hA.row _ _ _ hj hj'),
      fun i i' j hi hi' => e.injective (hA.col _ _ _ hi hi'), B.submatrix e e, B'.submatrix e e,
      C.submatrix f f, C'.submatrix f f, fun i j => hB _ _, fun i j => hB' _ _,
      fun i j => hC _ _, fun i j => hC' _ _,
      by rw [hM, submatrix_mul_equiv, submatrix_mul_equiv],
      by rw [submatrix_mul_equiv, submatrix_mul_equiv, hA']⟩
  rw [hform.divisorPrice_eq hv, hA.divisorPrice_eq hv]
  exact softMax_comp_equiv (e.prodCongr f) fun p => logbAbv v (A p.1 p.2)

/-- `divisorPrice` is `⊥` exactly at the zero matrix. -/
@[simp]
theorem divisorPrice_eq_bot_iff (hv : IsNonarchimedean v) {M : Matrix ι κ K} :
    divisorPrice v g M = ⊥ ↔ M = 0 := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', -, -, -, -, hM, hA'⟩ := hA.exists_eq
  rw [hA.divisorPrice_eq hv, softMax_eq_bot_iff]
  simp only [logbAbv_eq_bot_iff, Prod.forall]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hM, show A = 0 from Matrix.ext h, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← hA', h, Matrix.mul_zero, Matrix.zero_mul]
    exact fun _ _ => rfl

/-- `divisorPrice` of the zero matrix is `⊥`. -/
@[simp]
theorem divisorPrice_zero (hv : IsNonarchimedean v) :
    divisorPrice v g (0 : Matrix ι κ K) = ⊥ :=
  (divisorPrice_eq_bot_iff hv).2 rfl

/-- **Scaling.** Multiplying a matrix by `c ≠ 0` adds `log₂ v(c)` to `divisorPrice`. -/
theorem divisorPrice_smul (hv : IsNonarchimedean v) (M : Matrix ι κ K) {c : K} (hc : c ≠ 0) :
    divisorPrice v g (c • M) = ((Real.logb 2 (v c) : ℝ) : WithBot ℝ) + divisorPrice v g M := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hA'⟩ := hA.exists_eq
  have hform : IsForm v (c • M) (c • A) :=
    ⟨fun i j j' hj hj' => hA.row i j j' (right_ne_zero_of_mul hj) (right_ne_zero_of_mul hj'),
      fun i i' j hi hi' => hA.col i i' j (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hi'),
      B, B', C, C', hB, hB', hC, hC', by rw [hM, Matrix.mul_smul, Matrix.smul_mul],
      by rw [Matrix.mul_smul, Matrix.smul_mul, hA']⟩
  rw [hform.divisorPrice_eq hv, hA.divisorPrice_eq hv, add_comm, ← logbAbv_of_ne_zero hc,
    ← softMax_add_const]
  simp only [Matrix.smul_apply, smul_eq_mul, logbAbv_mul, add_comm (logbAbv v c)]

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
private theorem abv_kronecker_apply_le_one {m n : Type*} {P : Matrix ι κ K} {Q : Matrix m n K}
    (hP : ∀ i j, v (P i j) ≤ 1) (hQ : ∀ i j, v (Q i j) ≤ 1) (i : ι × m) (j : κ × n) :
    v ((P ⊗ₖ Q) i j) ≤ 1 := by
  exact abv_mul_le_one (hP _ _) (hQ _ _)

/-- **Kronecker products.** `divisorPrice` is additive under the Kronecker product: the elementary
divisors of `M ⊗ₖ M'` are the products of those of `M` and of `M'`. -/
theorem divisorPrice_kronecker (hv : IsNonarchimedean v) (M : Matrix ι κ K)
    (M' : Matrix ι' κ' K) :
    divisorPrice v g (M ⊗ₖ M') = divisorPrice v g M + divisorPrice v g M' := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hAM⟩ := hA.exists_eq
  obtain ⟨A₁, hA₁⟩ := exists_isForm hv M'
  obtain ⟨B₁, B₁', C₁, C₁', hB₁, hB₁', hC₁, hC₁', hM₁, hAM₁⟩ := hA₁.exists_eq
  have hform : IsForm v (M ⊗ₖ M') (A ⊗ₖ A₁) :=
    ⟨fun i j j' hj hj' => Prod.ext (hA.row _ _ _ (left_ne_zero_of_mul hj)
        (left_ne_zero_of_mul hj')) (hA₁.row _ _ _ (right_ne_zero_of_mul hj)
        (right_ne_zero_of_mul hj')),
      fun i i' j hi hi' => Prod.ext (hA.col _ _ _ (left_ne_zero_of_mul hi)
        (left_ne_zero_of_mul hi')) (hA₁.col _ _ _ (right_ne_zero_of_mul hi)
        (right_ne_zero_of_mul hi')),
      B ⊗ₖ B₁, B' ⊗ₖ B₁', C ⊗ₖ C₁, C' ⊗ₖ C₁', abv_kronecker_apply_le_one hB hB₁,
      abv_kronecker_apply_le_one hB' hB₁', abv_kronecker_apply_le_one hC hC₁,
      abv_kronecker_apply_le_one hC' hC₁',
      by rw [hM, hM₁, mul_kronecker_mul, mul_kronecker_mul],
      by rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAM, hAM₁]⟩
  rw [hform.divisorPrice_eq hv, hA.divisorPrice_eq hv, hA₁.divisorPrice_eq hv,
    ← softMax_add_prod, ← softMax_comp_equiv (Equiv.prodProdProdComm ι κ ι' κ')]
  simp only [kroneckerMap_apply, logbAbv_mul, Function.comp_def, Equiv.prodProdProdComm_apply]

/-- The sum of approximations of the summands approximates the sum: for `ε ≥ 0`, the number of
entries of absolute value larger than `ε` of a form of a sum is at most the sum of these numbers for
forms of the summands. -/
private theorem IsForm.card_lt_le_sum (hv : IsNonarchimedean v) {τ : Type*} [Fintype τ]
    {M A : τ → Matrix ι κ K} (hA : ∀ t, IsForm v (M t) (A t)) {A₀ : Matrix ι κ K}
    (hA₀ : IsForm v (∑ t, M t) A₀) {ε : ℝ} (hε : 0 ≤ ε) :
    #{p : ι × κ | ε < v (A₀ p.1 p.2)} ≤ ∑ t, #{p : ι × κ | ε < v (A t p.1 p.2)} := by
  classical
  choose Z hZ hMZ using fun t => (hA t).exists_rank_le hv hε
  obtain ⟨X, Y, hX, hY, hXY⟩ := hA₀.exists_mul_mul_eq_diagonal hε
  rw [← Fintype.card_subtype]
  refine (card_le_rank_of_mul_mul_eq_diagonal hv hε hX hY hXY (fun p => p.property)
    (Z := ∑ t, Z t) fun i j => ?_).trans ((rank_sum_le _ _).trans (sum_le_sum fun t _ => hZ t))
  rw [Matrix.sum_apply, Matrix.sum_apply, ← sum_sub_distrib]
  exact abv_sum_le hv hε fun t _ => hMZ t i j

omit [Fintype κ] in
/-- Multiplying on the left by the projection onto the nonzero rows of `M t` keeps `M t` and kills
every matrix whose nonzero rows avoid those of `M t`. -/
private theorem diagonal_indicator_mul_of_pairwise_disjoint [DecidableEq ι] {τ : Type*}
    {M : τ → Matrix ι κ K}
    (hrow : Pairwise (Function.onFun Disjoint fun t => Function.support (M t).row)) (t u : τ)
    [Decidable (t = u)] :
    diagonal ((Function.support (M t).row).indicator 1) * M u = if t = u then M u else 0 := by
  ext i j
  rw [diagonal_mul]
  by_cases hi : i ∈ Function.support (M t).row
  · rw [Set.indicator_of_mem hi, Pi.one_apply, one_mul]
    split_ifs with htu
    · rfl
    · rw [Matrix.zero_apply]
      by_contra hij
      exact Set.disjoint_left.1 (hrow htu) hi (Function.ne_iff.2 ⟨j, hij⟩)
  · rw [Set.indicator_of_notMem hi, zero_mul]
    split_ifs with htu
    · subst htu
      exact (congrFun (Function.notMem_support.1 hi) j).symm
    · rfl

omit [Fintype ι] [Fintype κ] in
private theorem abv_indicator_one_le_one {α : Type*} (S : Set α) (a : α) :
    v (S.indicator 1 a) ≤ 1 := by
  by_cases ha : a ∈ S <;> simp [ha]

/-- For summands with pairwise disjoint sets of nonzero rows and of nonzero columns, the diagonals
of forms of the summands, cut down to their own rows and columns, make a diagonal of the sum: for
`ε ≥ 0`, the number of entries of absolute value larger than `ε` of a form of the sum is at least
the sum of these numbers for forms of the summands. -/
private theorem IsForm.sum_card_lt_le (hv : IsNonarchimedean v) {τ : Type*} [Fintype τ]
    {M A : τ → Matrix ι κ K}
    (hrow : Pairwise (Function.onFun Disjoint fun t => Function.support (M t).row))
    (hcol : Pairwise (Function.onFun Disjoint fun t => Function.support (M t).col))
    (hA : ∀ t, IsForm v (M t) (A t)) {A₀ : Matrix ι κ K} (hA₀ : IsForm v (∑ t, M t) A₀) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∑ t, #{p : ι × κ | ε < v (A t p.1 p.2)} ≤ #{p : ι × κ | ε < v (A₀ p.1 p.2)} := by
  classical
  obtain ⟨Z, hZ, hMZ⟩ := hA₀.exists_rank_le hv hε
  choose X Y hX hY hXY using fun t => (hA t).exists_mul_mul_eq_diagonal hε
  let P (t : τ) : Matrix ι ι K := diagonal ((Function.support (M t).row).indicator 1)
  let Q (t : τ) : Matrix κ κ K := diagonal ((Function.support (M t).col).indicator 1)
  have hPMQ (t s : τ) : ∑ u, P t * M u * Q s = if t = s then M t else 0 := by
    have hPM (u : τ) : P t * M u = if t = u then M u else 0 :=
      diagonal_indicator_mul_of_pairwise_disjoint hrow t u
    have hMQ : M t * Q s = if s = t then M t else 0 := by
      have h := diagonal_indicator_mul_of_pairwise_disjoint (M := fun t => (M t)ᵀ) hcol s t
      rw [← transpose_transpose (M t * Q s), transpose_mul, diagonal_transpose]
      exact (congrArg transpose h).trans (by split_ifs <;> rfl)
    rw [sum_eq_single t (fun u _ hu => by rw [hPM, ite_eq_right hu.symm, Matrix.zero_mul])
      (fun h => absurd (mem_univ t) h), hPM, ite_eq_left rfl, hMQ]
    exact if_congr eq_comm rfl rfl
  -- The rows of the `X t * P t` and the columns of the `Q t * Y t` together.
  let X' : Matrix (Σ t, {p : ι × κ // ε < v (A t p.1 p.2)}) ι K :=
    of fun x i => (X x.1 * P x.1) x.2 i
  let Y' : Matrix κ (Σ t, {p : ι × κ // ε < v (A t p.1 p.2)}) K :=
    of fun j x => (Q x.1 * Y x.1) j x.2
  have hX' (x i) : v (X' x i) ≤ 1 := by
    simp only [X', of_apply, P, mul_diagonal]
    exact abv_mul_le_one (hX _ _ _) (abv_indicator_one_le_one _ _)
  have hY' (j x) : v (Y' j x) ≤ 1 := by
    simp only [Y', of_apply, Q, diagonal_mul]
    exact abv_mul_le_one (abv_indicator_one_le_one _ _) (hY _ _ _)
  have hXY' : X' * (∑ t, M t) * Y' = diagonal fun x => A x.1 x.2.val.1 x.2.val.2 := by
    ext ⟨t, p⟩ ⟨s, q⟩
    have h : (X' * (∑ u, M u) * Y') ⟨t, p⟩ ⟨s, q⟩ =
        (X t * P t * (∑ u, M u) * (Q s * Y s)) p q := rfl
    have h' : X t * P t * (∑ u, M u) * (Q s * Y s) = X t * (∑ u, P t * M u * Q s) * Y s := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    rw [h, h', hPMQ]
    by_cases hts : t = s
    · subst hts
      rw [ite_eq_left rfl, hXY t]
      simp [diagonal_apply]
    · rw [ite_eq_right hts, Matrix.mul_zero, Matrix.zero_mul,
        diagonal_apply_ne _ (fun h => hts (Sigma.mk.inj_iff.1 h).1)]
      rfl
  simp_rw [← Fintype.card_subtype]
  rw [← Fintype.card_sigma]
  exact (card_le_rank_of_mul_mul_eq_diagonal hv hε hX' hY' hXY' (fun x => x.2.property)
    hMZ).trans (hZ.trans_eq (Fintype.card_subtype _).symm)

/-- **Disjoint blocks.** If the matrices `M t` have pairwise disjoint sets of nonzero rows and
pairwise disjoint sets of nonzero columns, then `divisorPrice` of their sum is the soft maximum of
their values: the elementary divisors of the sum are those of the summands together. -/
theorem divisorPrice_sum_of_pairwise_disjoint (hv : IsNonarchimedean v) {τ : Type*} [Fintype τ]
    (M : τ → Matrix ι κ K)
    (hrow : Pairwise (Function.onFun Disjoint fun t => Function.support (M t).row))
    (hcol : Pairwise (Function.onFun Disjoint fun t => Function.support (M t).col)) :
    divisorPrice v g (∑ t, M t) = softMax g fun t => divisorPrice v g (M t) := by
  classical
  choose A hA using fun t => exists_isForm hv (M t)
  obtain ⟨A₀, hA₀⟩ := exists_isForm hv (∑ t, M t)
  simp_rw [hA₀.divisorPrice_eq hv, (hA _).divisorPrice_eq hv]
  rw [← softMax_sigma g fun x : (Σ _ : τ, ι × κ) => logbAbv v (A x.1 x.2.1 x.2.2)]
  refine softMax_eq_softMax_of_card_lt_eq fun r => ?_
  simp only [coe_lt_logbAbv_iff]
  have hε : 0 ≤ (2 : ℝ) ^ r := (Real.rpow_pos_of_pos two_pos r).le
  -- The count over all the summands is the sum of their counts.
  have hcard : #{x : Σ _ : τ, ι × κ | (2 : ℝ) ^ r < v (A x.1 x.2.1 x.2.2)} =
      ∑ t, #{p : ι × κ | (2 : ℝ) ^ r < v (A t p.1 p.2)} := by
    simp only [card_filter]
    exact Fintype.sum_sigma _
  rw [hcard]
  exact le_antisymm (IsForm.card_lt_le_sum hv hA hA₀ hε)
    (IsForm.sum_card_lt_le hv hrow hcol hA hA₀ hε)

/-- Transposing does not change `divisorPrice`. -/
@[simp]
theorem divisorPrice_transpose (hv : IsNonarchimedean v) (M : Matrix ι κ K) :
    divisorPrice v g Mᵀ = divisorPrice v g M := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hA'⟩ := hA.exists_eq
  have hform : IsForm v Mᵀ Aᵀ :=
    ⟨fun j i i' hi hi' => hA.col i i' j hi hi', fun j j' i hj hj' => hA.row i j j' hj hj',
      Cᵀ, C'ᵀ, Bᵀ, B'ᵀ, fun i j => hC j i, fun i j => hC' j i, fun i j => hB j i,
      fun i j => hB' j i, by rw [hM, transpose_mul, transpose_mul, Matrix.mul_assoc],
      by rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, hA']⟩
  rw [hform.divisorPrice_eq hv, hA.divisorPrice_eq hv]
  exact softMax_comp_equiv (Equiv.prodComm κ ι) fun p => logbAbv v (A p.1 p.2)

/-- The largest `log₂ v(x)` over the entries `x` of `P * N * Q`, for `P` and `Q` over the valuation
ring, is at most the largest over the entries of `N`. -/
private theorem sup_logbAbv_mul_mul_le (hv : IsNonarchimedean v) {P : Matrix ι' ι K}
    {N : Matrix ι κ K} {Q : Matrix κ κ' K} (hP : ∀ i j, v (P i j) ≤ 1)
    (hQ : ∀ i j, v (Q i j) ≤ 1) :
    univ.sup (fun p : ι' × κ' => logbAbv v ((P * N * Q) p.1 p.2)) ≤
      univ.sup fun p : ι × κ => logbAbv v (N p.1 p.2) := by
  refine Finset.sup_le fun p _ => ?_
  rcases isEmpty_or_nonempty (ι × κ) with h | h
  · -- without entries, `N` and so `P * N * Q` vanish
    have hN : N = 0 := Matrix.ext fun i j => (h.false (i, j)).elim
    simp [hN, logbAbv]
  obtain ⟨q, -, hq⟩ := univ.exists_max_image (fun q : ι × κ => v (N q.1 q.2)) univ_nonempty
  refine (logbAbv_le_logbAbv ?_).trans (le_sup (f := fun p : ι × κ => logbAbv v (N p.1 p.2))
    (mem_univ q))
  exact abv_mul_mul_apply_le_of_isNonarchimedean hv (v.nonneg _) (hP p.1)
    (fun i j => hq (i, j) (mem_univ _)) fun j => hQ j p.2

/-- The largest `log₂ v(x)` over the entries of a form is the largest over the entries of the
matrix. -/
private theorem IsForm.sup_logbAbv_eq {M A : Matrix ι κ K} (hA : IsForm v M A)
    (hv : IsNonarchimedean v) :
    univ.sup (fun p : ι × κ => logbAbv v (A p.1 p.2)) =
      univ.sup fun p : ι × κ => logbAbv v (M p.1 p.2) := by
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hA'⟩ := hA.exists_eq
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← hA']
    exact sup_logbAbv_mul_mul_le hv hB' hC'
  · conv_lhs => rw [hM]
    exact sup_logbAbv_mul_mul_le hv hB hC

/-- **The largest divisor.** For `g ≤ 0`, `divisorPrice v g M` is `log₂` of the largest absolute
value of an entry of `M`, and `⊥` for the zero matrix. -/
theorem divisorPrice_of_nonpos (hv : IsNonarchimedean v) (hg : g ≤ 0) (M : Matrix ι κ K) :
    divisorPrice v g M = univ.sup fun p : ι × κ =>
      if v (M p.1 p.2) = 0 then ⊥ else ((Real.logb 2 (v (M p.1 p.2)) : ℝ) : WithBot ℝ) := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  rw [hA.divisorPrice_eq hv, softMax_of_nonpos hg]
  exact hA.sup_logbAbv_eq hv

/-- **A single column.** For a matrix with at most one column, `divisorPrice v g M` is `log₂` of
the largest absolute value of an entry of `M`, and `⊥` for the zero matrix. -/
theorem divisorPrice_of_subsingleton_right [Subsingleton κ] (hv : IsNonarchimedean v)
    (M : Matrix ι κ K) :
    divisorPrice v g M = univ.sup fun p : ι × κ =>
      if v (M p.1 p.2) = 0 then ⊥ else ((Real.logb 2 (v (M p.1 p.2)) : ℝ) : WithBot ℝ) := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  rw [hA.divisorPrice_eq hv, softMax_eq_sup_of_subsingleton fun p hp q hq => ?_]
  · exact hA.sup_logbAbv_eq hv
  -- a form with one column has at most one nonzero entry
  have hp' : A p.1 p.2 ≠ 0 := mt logbAbv_eq_bot_iff.2 hp
  have hq' : A q.1 q.2 ≠ 0 := mt logbAbv_eq_bot_iff.2 hq
  have h2 : p.2 = q.2 := Subsingleton.elim _ _
  exact Prod.ext (hA.col _ _ _ hp' (h2 ▸ hq')) h2

/-- **A single row.** For a matrix with at most one row, `divisorPrice v g M` is `log₂` of the
largest absolute value of an entry of `M`, and `⊥` for the zero matrix. -/
theorem divisorPrice_of_subsingleton_left [Subsingleton ι] (hv : IsNonarchimedean v)
    (M : Matrix ι κ K) :
    divisorPrice v g M = univ.sup fun p : ι × κ =>
      if v (M p.1 p.2) = 0 then ⊥ else ((Real.logb 2 (v (M p.1 p.2)) : ℝ) : WithBot ℝ) := by
  rw [← divisorPrice_transpose hv, divisorPrice_of_subsingleton_right hv, ← softMax_zero,
    ← softMax_zero]
  exact softMax_comp_equiv (Equiv.prodComm κ ι) fun p : ι × κ =>
    if v (M p.1 p.2) = 0 then ⊥ else ((Real.logb 2 (v (M p.1 p.2)) : ℝ) : WithBot ℝ)

/-- **The rank bound.** For `g ≥ 0` and a matrix with entries in the valuation ring,
`divisorPrice v g M ≤ g · log₂ rank M`. -/
theorem divisorPrice_le_mul_logb_rank (hv : IsNonarchimedean v) (hg : 0 ≤ g) {M : Matrix ι κ K}
    (hM : ∀ i j, v (M i j) ≤ 1) :
    divisorPrice v g M ≤ ((g * Real.logb 2 M.rank : ℝ) : WithBot ℝ) := by
  classical
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', -, hB', -, hC', hMA, hA'⟩ := hA.exists_eq
  -- the rank of `M` is the number of nonzero entries of `A`
  have hrank : M.rank = #{p : ι × κ | A p.1 p.2 ≠ 0} := by
    refine le_antisymm ?_ ?_
    · rw [hMA]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
        (rank_le_card_of_forall_ne_zero_mem _ fun i j hij => by simpa using hij))
    · obtain ⟨X, Y, hX, hY, hXY⟩ := hA.exists_mul_mul_eq_diagonal le_rfl
      have h := card_le_rank_of_mul_mul_eq_diagonal hv le_rfl hX hY hXY (fun p => p.property)
        (Z := M) fun i j => by simp
      simpa only [Fintype.card_subtype, v.pos_iff] using h
  have hA1 (p : ι × κ) : v (A p.1 p.2) ≤ 1 := by
    rw [← hA']
    exact abv_mul_mul_apply_le_of_isNonarchimedean hv zero_le_one (hB' p.1)
      (fun i j => hM i j) fun j => hC' j p.2
  rw [hA.divisorPrice_eq hv, ← softMax_subtype (fun p : ι × κ => A p.1 p.2 ≠ 0)
    fun p hp => logbAbv_eq_bot_iff.2 (not_not.1 hp)]
  refine (softMax_le_sup_add_mul_logb_card hg _).trans ?_
  rw [Fintype.card_subtype, ← hrank]
  have hsup : univ.sup (fun p : {p : ι × κ // A p.1 p.2 ≠ 0} => logbAbv v (A p.val.1 p.val.2)) ≤
      0 := Finset.sup_le fun p _ => by
    rw [logbAbv_of_ne_zero p.property]
    exact WithBot.coe_le_coe.2 (Real.logb_nonpos one_lt_two (v.nonneg _) (hA1 p.val))
  calc _ ≤ (0 : WithBot ℝ) + ((g * Real.logb 2 M.rank : ℝ) : WithBot ℝ) := by gcongr
    _ = _ := zero_add _

end Matrix
