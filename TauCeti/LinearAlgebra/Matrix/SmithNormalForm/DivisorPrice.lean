/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.AbsoluteValue.LogTwo
public import TauCeti.Analysis.SpecialFunctions.Log.SoftMaximum.WithBot
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.Rank.Matching
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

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
whose entries are all within `ε` of those of `M`
(`Matrix.card_lt_abv_le_rank_of_mul_mul_eq_diagonal`, `Matrix.exists_rank_le_card_lt_abv`). This
count only decreases when `M` is multiplied on either side by matrices over `O_v`, so the soft
maximum does as well (`Matrix.divisorPrice_mul_mul_le`). The function `M ↦ divisorPrice v g M`
therefore behaves like a price of matrices:

* it is `⊥` exactly at the zero matrix (`Matrix.divisorPrice_eq_bot_iff`);
* scaling by `c` adds `log₂ v(c)` (`Matrix.divisorPrice_smul`);
* it is additive under the Kronecker product, whose elementary divisors are the products of those
  of its factors (`Matrix.divisorPrice_kronecker`);
* for a block diagonal matrix it is the soft maximum of the values of the blocks
  (`Matrix.divisorPrice_blockDiagonal'`), and the same holds for a sum of matrices with pairwise
  disjoint sets of nonzero rows and pairwise disjoint sets of nonzero columns
  (`Matrix.divisorPrice_sum_of_pairwise_disjoint`);
* for a matrix of rank at most `1`, such as a single column or a single row, it is the logarithm of
  the largest absolute value of an entry (`Matrix.divisorPrice_of_rank_le_one`);
* for `g ≥ 0` it is at most the logarithm of the largest absolute value of an entry plus
  `g · log₂ rank M` (`Matrix.divisorPrice_le_sup_add_mul_logb_rank`), so at most `g · log₂ rank M`
  for a matrix with entries in `O_v` (`Matrix.divisorPrice_le_mul_logb_rank`);
* if `M` has a nonzero `k × k` minor `μ`, it is at least `g · log₂ k + log₂ v(μ) / k`
  (`Matrix.mul_logb_add_logb_abv_det_submatrix_div_le_divisorPrice`): the product of the absolute
  values of the `k` leading elementary divisors is at least `v(μ)`, and a soft maximum is at least
  the mean plus `g · log₂` of the number of entries.

These are the laws of the samples of the cut prices of tensors at a finite place: the sample of a
tensor is the value of `divisorPrice` at its flattening across the cut.

## Main definitions

* `Matrix.divisorPrice`: the soft maximum of the logarithms of the absolute values of the
  elementary divisors. By convention it is `⊥` when `v` is not nonarchimedean
  (`Matrix.divisorPrice_of_not_isNonarchimedean`).

## Main results

* `Matrix.divisorPrice_eq_softMax_rectDiag`, `Matrix.divisorPrice_diagonal`: the value on the
  elementary divisors, and for a diagonal matrix.
* `Matrix.divisorPrice_eq_softMax`: the value through any factorization by matrices over `O_v`
  with a middle factor having at most one nonzero entry in each row and column.
* `Matrix.divisorPrice_mul_mul_le`: monotonicity under multiplication by matrices over `O_v`.
* `Matrix.divisorPrice_submatrix`: invariance under reindexing the rows and columns.
* `Matrix.divisorPrice_transpose`: invariance under transposition.
* `Matrix.divisorPrice_of_nonpos`: for `g ≤ 0`, the logarithm of the largest absolute value of an
  entry.
* `Matrix.sup_logTwo_le_divisorPrice`, `Matrix.divisorPrice_mono_left`: the logarithm of the largest
  absolute value of an entry is a lower bound, and the value is monotone in `g`.
* `Matrix.mul_logb_add_logb_abv_det_submatrix_div_le_divisorPrice`: the lower bound by a nonzero
  minor.
* The laws listed above.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. The paragraph
  before Theorem A.1, p. 6, gives the geometric value of a matrix, and the paragraph after it, p. 7,
  the value of the matrix `diag(1, p ^ m)` at a finite place. That paper uses natural logarithms.
-/

public section

noncomputable section

open Finset TauCeti
open scoped Kronecker

namespace Matrix

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

section Form

variable {ι κ ι' κ' α β α' β' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

/-- `A` is a form of `M` over the valuation ring of `v`: `M = B * A * C` and `A = B' * M * C'` with
`B`, `B'`, `C`, `C'` over the valuation ring, and `A` has at most one nonzero entry in each row and
each column. The entries of `A` are then the elementary divisors of `M`, up to units. -/
private structure IsForm (v : AbsoluteValue K ℝ) (M : Matrix ι κ K) (A : Matrix α β K) :
    Prop where
  row : ∀ i j j', A i j ≠ 0 → A i j' ≠ 0 → j = j'
  col : ∀ i i' j, A i j ≠ 0 → A i' j ≠ 0 → i = i'
  exists_eq : ∃ (B : Matrix ι α K) (B' : Matrix α ι K) (C : Matrix β κ K) (C' : Matrix κ β K),
    (∀ i j, v (B i j) ≤ 1) ∧ (∀ i j, v (B' i j) ≤ 1) ∧ (∀ i j, v (C i j) ≤ 1) ∧
    (∀ i j, v (C' i j) ≤ 1) ∧ M = B * A * C ∧ B' * M * C' = A

/-- The diagonal of a form `A`, on its nonzero entries, is the diagonal matrix `X * M * Y` for `X`
and `Y` over the valuation ring. -/
private theorem IsForm.exists_mul_mul_eq_diagonal [DecidableEq α] [DecidableEq β]
    {M : Matrix ι κ K} {A : Matrix α β K} (hA : IsForm v M A) :
    ∃ (X : Matrix {p : α × β // A p.1 p.2 ≠ 0} ι K) (Y : Matrix κ {p : α × β // A p.1 p.2 ≠ 0} K),
      (∀ t i, v (X t i) ≤ 1) ∧ (∀ j t, v (Y j t) ≤ 1) ∧
        X * M * Y = diagonal fun p => A p.val.1 p.val.2 := by
  obtain ⟨-, B', -, C', -, hB', -, hC', -, hA'⟩ := hA.exists_eq
  refine ⟨B'.submatrix (fun p => p.val.1) id, C'.submatrix id fun p => p.val.2,
    fun t i => by rw [submatrix_apply]; exact hB' _ _,
    fun j t => by rw [submatrix_apply]; exact hC' _ _, ?_⟩
  rw [submatrix_mul_mul_submatrix, hA']
  ext p q
  rw [submatrix_apply, diagonal_apply]
  split_ifs with hpq
  · rw [hpq]
  · -- An entry of `A` in the row of `p` and the column of `q` would force `p = q`.
    by_contra hne
    exact hpq (Subtype.ext (Prod.ext (hA.col _ _ _ hne q.property)
      (hA.row _ _ _ hne p.property).symm))

/-- Every matrix `Z` whose entries are within `ε ≥ 0` of those of `M` has rank at least the number
of entries of a form of `M` of absolute value larger than `ε`. -/
private theorem IsForm.card_lt_le_rank {M : Matrix ι κ K} {A : Matrix α β K} (hA : IsForm v M A)
    (hv : IsNonarchimedean v) {ε : ℝ} (hε : 0 ≤ ε) {Z : Matrix ι κ K}
    (hZ : ∀ i j, v (M i j - Z i j) ≤ ε) : #{p : α × β | ε < v (A p.1 p.2)} ≤ Z.rank := by
  classical
  obtain ⟨X, Y, hX, hY, hXY⟩ := hA.exists_mul_mul_eq_diagonal
  refine (card_le_card_of_surjOn Subtype.val fun p hp => ?_).trans
    (card_lt_abv_le_rank_of_mul_mul_eq_diagonal hv hX hY hXY hε hZ)
  have hp' : ε < v (A p.1 p.2) := by simpa using hp
  exact ⟨⟨p, v.pos_iff.1 (hε.trans_lt hp')⟩, by simpa using hp', rfl⟩

/-- **Comparison of counts.** If `A` is a form of `M` and `A'` a form of `X * M * Y`, with `X` and
`Y` over the valuation ring, then for `ε ≥ 0` at most as many entries of `A'` as of `A` have
absolute value larger than `ε`. -/
private theorem IsForm.card_lt_le {M : Matrix ι κ K} {A : Matrix α β K} (hA : IsForm v M A)
    {X : Matrix ι' ι K} {Y : Matrix κ κ' K} {A' : Matrix α' β' K} (hA' : IsForm v (X * M * Y) A')
    (hv : IsNonarchimedean v) (hX : ∀ i j, v (X i j) ≤ 1) (hY : ∀ i j, v (Y i j) ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    #{p : α' × β' | ε < v (A' p.1 p.2)} ≤ #{p : α × β | ε < v (A p.1 p.2)} := by
  obtain ⟨B, -, C, -, hB, -, hC, -, hM, -⟩ := hA.exists_eq
  obtain ⟨Z, hZ, hMZ⟩ := exists_rank_le_card_lt_abv hv A hB hC hε
  rw [← hM] at hMZ
  exact (hA'.card_lt_le_rank hv hε fun i j =>
    abv_mul_mul_apply_sub_mul_mul_apply_le_of_isNonarchimedean hv hε (hX i) hMZ
      fun l => hY l j).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hZ))

/-- The rank of a matrix is the number of nonzero entries of a form. -/
private theorem IsForm.rank_eq_card_ne_zero [DecidableEq K] {M : Matrix ι κ K} {A : Matrix α β K}
    (hA : IsForm v M A) : M.rank = #{p : α × β | A p.1 p.2 ≠ 0} := by
  obtain ⟨B, B', C, C', -, -, -, -, hM, hA'⟩ := hA.exists_eq
  rw [← rank_eq_card_of_ne_zero_iff_mem (A := A)
    (fun p hp q hq h => Prod.ext h (hA.row p.1 p.2 q.2 (by simpa using hp) (by simpa [h] using hq)))
    (fun p hp q hq h => Prod.ext (hA.col p.1 q.1 p.2 (by simpa using hp) (by simpa [h] using hq)) h)
    fun i j => by simp]
  -- each of `M` and `A` is a product with the other as a factor
  refine le_antisymm ?_ ?_
  · rw [hM]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · rw [← hA']
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- A rectangular diagonal matrix `D` is a form of `U * D * V` for `U` and `V` invertible over the
valuation ring. -/
private theorem isForm_of_eq_mul_mul (hv : IsNonarchimedean v) {m n : ℕ}
    {M D : Matrix (Fin m) (Fin n) K} (hD : D.IsRectDiag) {U : GL (Fin m) (v.valuationSubring hv)}
    {V : GL (Fin n) (v.valuationSubring hv)}
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val) : IsForm v M D := by
  refine ⟨fun i j j' hj hj' => Fin.ext ?_, fun i i' j hi hi' => Fin.ext ?_, _, _, _, _,
    abv_map_valuationSubring_subtype_apply_le_one hv U,
    abv_map_valuationSubring_subtype_apply_le_one hv U⁻¹,
    abv_map_valuationSubring_subtype_apply_le_one hv V,
    abv_map_valuationSubring_subtype_apply_le_one hv V⁻¹, h, ?_⟩
  · exact (not_imp_comm.1 (@hD i j) hj).symm.trans (not_imp_comm.1 (@hD i j') hj')
  · exact (not_imp_comm.1 (@hD i j) hi).trans (not_imp_comm.1 (@hD i' j) hi').symm
  · rw [map_inv, map_inv]
    exact (GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq _ _).2 h.symm

/-- A form of a matrix is a form of every reindexing of it. -/
private theorem IsForm.submatrix {M : Matrix ι κ K} {A : Matrix α β K} (hA : IsForm v M A)
    (e : ι' ≃ ι) (f : κ' ≃ κ) : IsForm v (M.submatrix e f) A := by
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hA'⟩ := hA.exists_eq
  refine ⟨hA.row, hA.col, B.submatrix e id, B'.submatrix id e, C.submatrix id f, C'.submatrix f id,
    fun i j => by rw [submatrix_apply]; exact hB _ _,
    fun i j => by rw [submatrix_apply]; exact hB' _ _,
    fun i j => by rw [submatrix_apply]; exact hC _ _,
    fun i j => by rw [submatrix_apply]; exact hC' _ _, ?_, ?_⟩
  · rw [submatrix_mul_mul_submatrix, hM]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, hA', submatrix_id_id]

/-- Every matrix over `K` has a form: its elementary divisors over the valuation ring. -/
private theorem exists_isForm (hv : IsNonarchimedean v) (M : Matrix ι κ K) :
    ∃ A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) K, IsForm v M A := by
  let e := Fintype.equivFin ι
  let f := Fintype.equivFin κ
  obtain ⟨U, D, V, hD, -, hM⟩ :=
    exists_isRectDiag_eq_mul_mul_of_isNonarchimedean hv (M.submatrix e.symm f.symm)
  exact ⟨D, by simpa using (isForm_of_eq_mul_mul hv hD hM).submatrix e f⟩

end Form

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

open scoped Classical in
/-- The soft maximum `soft_g(log₂ v(d₁), log₂ v(d₂), …)` of the logarithms of the absolute values of
the elementary divisors `d₁, d₂, …` of `M` over the valuation ring of the nonarchimedean absolute
value `v`, a zero divisor contributing `-∞`. For `g > 0` it is `g · log₂ ∑_i v(d_i) ^ (1 / g)`. It
is then `⊥` exactly at the zero matrix. For an absolute value that is not nonarchimedean the value
is `⊥` by convention, so that most of the laws below need no hypothesis on `v`. -/
def divisorPrice (v : AbsoluteValue K ℝ) (g : ℝ) (M : Matrix ι κ K) : WithBot ℝ :=
  if hv : IsNonarchimedean v then
    softMax g fun p : Fin (Fintype.card ι) × Fin (Fintype.card κ) =>
      v.logTwo ((exists_isForm hv M).choose p.1 p.2)
  else ⊥

variable {g : ℝ}

/-- By convention, `divisorPrice` is `⊥` for an absolute value that is not nonarchimedean. -/
theorem divisorPrice_of_not_isNonarchimedean (hv : ¬ IsNonarchimedean v) (M : Matrix ι κ K) :
    divisorPrice v g M = ⊥ := by
  simp [divisorPrice, hv]

/-- Multiplying by matrices over the valuation ring does not increase the soft maximum over the
entries of a form. -/
private theorem IsForm.softMax_le {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] {M : Matrix ι κ K} {A : Matrix α β K} (hA : IsForm v M A) {X : Matrix ι' ι K}
    {Y : Matrix κ κ' K} {A' : Matrix α' β' K} (hA' : IsForm v (X * M * Y) A')
    (hv : IsNonarchimedean v) (hX : ∀ i j, v (X i j) ≤ 1) (hY : ∀ i j, v (Y i j) ≤ 1) :
    softMax g (fun p : α' × β' => v.logTwo (A' p.1 p.2)) ≤
      softMax g fun p : α × β => v.logTwo (A p.1 p.2) := by
  refine softMax_le_softMax_of_card_lt_le fun t => ?_
  simp only [AbsoluteValue.coe_lt_logTwo_iff]
  exact hA.card_lt_le hA' hv hX hY (Real.rpow_pos_of_pos two_pos t).le

/-- The value through a form, as a soft maximum over all its entries. -/
private theorem IsForm.divisorPrice_eq {α β : Type*} [Fintype α] [Fintype β] {M : Matrix ι κ K}
    {A : Matrix α β K} (hA : IsForm v M A) (hv : IsNonarchimedean v) :
    divisorPrice v g M = softMax g fun p : α × β => v.logTwo (A p.1 p.2) := by
  classical
  rw [divisorPrice, dite_eq_left hv]
  have h1 := abv_one_apply_le_one (m := ι) v
  have h1' := abv_one_apply_le_one (m := κ) v
  have hM : (1 : Matrix ι ι K) * M * (1 : Matrix κ κ K) = M := by simp
  have hA' := (exists_isForm hv M).choose_spec
  -- both are forms of `1 * M * 1` as well
  have hA₁ : IsForm v ((1 : Matrix ι ι K) * M * (1 : Matrix κ κ K)) A := by rwa [hM]
  have hA₁' : IsForm v ((1 : Matrix ι ι K) * M * (1 : Matrix κ κ K))
      (exists_isForm hv M).choose := by rwa [hM]
  exact le_antisymm (hA.softMax_le hA₁' hv h1 h1') (hA'.softMax_le hA₁ hv h1 h1')

/-- **The value through a factorization.** If `M = B * A * C` and `A = B' * M * C'`, with `B`,
`B'`, `C`, `C'` over the valuation ring of the nonarchimedean absolute value `v`, and `A` has at
most one nonzero entry in each row and each column, then `divisorPrice v g M` is the soft maximum
of `log₂ v(a)` over the entries `a` of `A`, the zero entries contributing `-∞`. The matrix `A` may
have another size than `M`. -/
theorem divisorPrice_eq_softMax (hv : IsNonarchimedean v) {M : Matrix ι κ K} {A : Matrix ι' κ' K}
    (hrow : ∀ i j j', A i j ≠ 0 → A i j' ≠ 0 → j = j')
    (hcol : ∀ i i' j, A i j ≠ 0 → A i' j ≠ 0 → i = i') {B : Matrix ι ι' K} {B' : Matrix ι' ι K}
    {C : Matrix κ' κ K} {C' : Matrix κ κ' K} (hB : ∀ i j, v (B i j) ≤ 1)
    (hB' : ∀ i j, v (B' i j) ≤ 1) (hC : ∀ i j, v (C i j) ≤ 1) (hC' : ∀ i j, v (C' i j) ≤ 1)
    (hM : M = B * A * C) (hA : B' * M * C' = A) :
    divisorPrice v g M = softMax g fun p : ι' × κ' => v.logTwo (A p.1 p.2) :=
  IsForm.divisorPrice_eq ⟨hrow, hcol, B, B', C, C', hB, hB', hC, hC', hM, hA⟩ hv

/-- **The value on the elementary divisors.** If `M = U * D * V` with `U` and `V` invertible over
the valuation ring and `D` rectangular diagonal, then `divisorPrice v g M` is the soft maximum of
`log₂ v(d)` over the diagonal entries `d` of `D`. -/
theorem divisorPrice_eq_softMax_rectDiag (hv : IsNonarchimedean v) {m n : ℕ}
    {M D : Matrix (Fin m) (Fin n) K} (hD : D.IsRectDiag) {U : GL (Fin m) (v.valuationSubring hv)}
    {V : GL (Fin n) (v.valuationSubring hv)}
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val) :
    divisorPrice v g M = softMax g fun i => v.logTwo (D.rectDiag i) := by
  -- both sides are the soft maximum over the positions on the diagonal
  let e (i : {i : Fin m // (i : ℕ) < n}) : Fin m × Fin n := (i.val, ⟨i.val, i.property⟩)
  have he : Function.Injective e := fun i j hij => Subtype.ext (Prod.ext_iff.1 hij).1
  rw [(isForm_of_eq_mul_mul hv hD h).divisorPrice_eq hv,
    ← softMax_subtype (fun i : Fin m => (i : ℕ) < n) fun i hi => by
      rw [rectDiag_of_not_lt D hi, AbsoluteValue.logTwo_zero],
    ← softMax_comp_of_injective he fun p hp => ?_]
  · refine congrArg _ (funext fun i => ?_)
    rw [Function.comp_apply, rectDiag_of_lt D i.property]
  · refine AbsoluteValue.logTwo_eq_bot_iff.2 (hD fun hp' => hp ?_)
    exact ⟨⟨p.1, hp' ▸ p.2.isLt⟩, Prod.ext rfl (Fin.ext hp')⟩

/-- `divisorPrice` of a diagonal matrix is the soft maximum of `log₂ v(d)` over its diagonal
entries `d`. -/
@[simp]
theorem divisorPrice_diagonal [DecidableEq ι] (hv : IsNonarchimedean v) (d : ι → K) :
    divisorPrice v g (diagonal d) = softMax g fun i => v.logTwo (d i) := by
  have hne {i j : ι} (h : diagonal d i j ≠ 0) : i = j := not_imp_comm.1 (diagonal_apply_ne d) h
  have h1 := abv_one_apply_le_one (m := ι) v
  have hform : IsForm v (diagonal d) (diagonal d) :=
    ⟨fun i j j' hj hj' => (hne hj).symm.trans (hne hj'),
      fun i i' j hi hi' => (hne hi).trans (hne hi').symm, 1, 1, 1, 1, h1, h1, h1, h1, by simp,
      by simp⟩
  rw [hform.divisorPrice_eq hv, ← softMax_comp_of_injective (e := fun i : ι => (i, i))
    (fun i j hij => (Prod.ext_iff.1 hij).1) fun p hp => ?_]
  · simp only [Function.comp_def, diagonal_apply_eq]
  · exact AbsoluteValue.logTwo_eq_bot_iff.2
      (diagonal_apply_ne d fun h => hp ⟨p.1, Prod.ext rfl h⟩)

/-- **Monotonicity under integral multiplication.** Multiplying a matrix on either side by
matrices with entries of absolute value at most `1`, of any sizes, does not increase
`divisorPrice`. -/
theorem divisorPrice_mul_mul_le (M : Matrix ι κ K) {X : Matrix ι' ι K}
    {Y : Matrix κ κ' K} (hX : ∀ i j, v (X i j) ≤ 1) (hY : ∀ i j, v (Y i j) ≤ 1) :
    divisorPrice v g (X * M * Y) ≤ divisorPrice v g M := by
  by_cases hv : IsNonarchimedean v
  swap
  · simp [divisorPrice_of_not_isNonarchimedean hv]
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨A', hA'⟩ := exists_isForm hv (X * M * Y)
  rw [hA.divisorPrice_eq hv, hA'.divisorPrice_eq hv]
  exact hA.softMax_le hA' hv hX hY

/-- Reindexing the rows and the columns along bijections does not change `divisorPrice`. -/
@[simp]
theorem divisorPrice_submatrix (M : Matrix ι κ K) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    divisorPrice v g (M.submatrix e f) = divisorPrice v g M := by
  by_cases hv : IsNonarchimedean v
  swap
  · simp [divisorPrice_of_not_isNonarchimedean hv]
  obtain ⟨A, hA⟩ := exists_isForm hv M
  rw [(hA.submatrix e f).divisorPrice_eq hv, hA.divisorPrice_eq hv]

/-- `divisorPrice` is `⊥` exactly at the zero matrix. -/
@[simp]
theorem divisorPrice_eq_bot_iff (hv : IsNonarchimedean v) {M : Matrix ι κ K} :
    divisorPrice v g M = ⊥ ↔ M = 0 := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', -, -, -, -, hM, hA'⟩ := hA.exists_eq
  rw [hA.divisorPrice_eq hv, softMax_eq_bot_iff]
  simp only [AbsoluteValue.logTwo_eq_bot_iff, Prod.forall]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hM, show A = 0 from Matrix.ext h, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← hA', h, Matrix.mul_zero, Matrix.zero_mul]
    exact Matrix.zero_apply

/-- `divisorPrice` of the zero matrix is `⊥`. -/
@[simp]
theorem divisorPrice_zero : divisorPrice v g (0 : Matrix ι κ K) = ⊥ := by
  by_cases hv : IsNonarchimedean v
  · exact (divisorPrice_eq_bot_iff hv).2 rfl
  · exact divisorPrice_of_not_isNonarchimedean hv 0

/-- **Scaling.** Multiplying a matrix by `c` adds `log₂ v(c)` to `divisorPrice`. -/
@[simp]
theorem divisorPrice_smul (M : Matrix ι κ K) (c : K) :
    divisorPrice v g (c • M) = v.logTwo c + divisorPrice v g M := by
  by_cases hv : IsNonarchimedean v
  swap
  · simp [divisorPrice_of_not_isNonarchimedean hv]
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hA'⟩ := hA.exists_eq
  have hform : IsForm v (c • M) (c • A) :=
    ⟨fun i j j' hj hj' => by
        rw [Matrix.smul_apply] at hj hj'
        exact hA.row i j j' (right_ne_zero_of_smul hj) (right_ne_zero_of_smul hj'),
      fun i i' j hi hi' => by
        rw [Matrix.smul_apply] at hi hi'
        exact hA.col i i' j (right_ne_zero_of_smul hi) (right_ne_zero_of_smul hi'),
      B, B', C, C', hB, hB', hC, hC', by rw [hM, Matrix.mul_smul, Matrix.smul_mul],
      by rw [Matrix.mul_smul, Matrix.smul_mul, hA']⟩
  rw [hform.divisorPrice_eq hv, hA.divisorPrice_eq hv, add_comm, ← softMax_add_const]
  simp only [Matrix.smul_apply, smul_eq_mul, AbsoluteValue.logTwo_mul, add_comm (v.logTwo c)]

/-- **Kronecker products.** `divisorPrice` is additive under the Kronecker product: the elementary
divisors of `M ⊗ₖ M'` are the products of those of `M` and of `M'`. -/
@[simp]
theorem divisorPrice_kronecker (M : Matrix ι κ K) (M' : Matrix ι' κ' K) :
    divisorPrice v g (M ⊗ₖ M') = divisorPrice v g M + divisorPrice v g M' := by
  by_cases hv : IsNonarchimedean v
  swap
  · simp [divisorPrice_of_not_isNonarchimedean hv]
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hAM⟩ := hA.exists_eq
  obtain ⟨A₁, hA₁⟩ := exists_isForm hv M'
  obtain ⟨B₁, B₁', C₁, C₁', hB₁, hB₁', hC₁, hC₁', hM₁, hAM₁⟩ := hA₁.exists_eq
  have hform : IsForm v (M ⊗ₖ M') (A ⊗ₖ A₁) :=
    ⟨fun i j j' hj hj' => by
        rw [kroneckerMap_apply] at hj hj'
        exact Prod.ext (hA.row _ _ _ (left_ne_zero_of_mul hj) (left_ne_zero_of_mul hj'))
          (hA₁.row _ _ _ (right_ne_zero_of_mul hj) (right_ne_zero_of_mul hj')),
      fun i i' j hi hi' => by
        rw [kroneckerMap_apply] at hi hi'
        exact Prod.ext (hA.col _ _ _ (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hi'))
          (hA₁.col _ _ _ (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hi')),
      B ⊗ₖ B₁, B' ⊗ₖ B₁', C ⊗ₖ C₁, C' ⊗ₖ C₁',
      fun _ _ => (abv_kronecker_apply_le (hB _ _) (hB₁ _ _)).trans_eq (mul_one 1),
      fun _ _ => (abv_kronecker_apply_le (hB' _ _) (hB₁' _ _)).trans_eq (mul_one 1),
      fun _ _ => (abv_kronecker_apply_le (hC _ _) (hC₁ _ _)).trans_eq (mul_one 1),
      fun _ _ => (abv_kronecker_apply_le (hC' _ _) (hC₁' _ _)).trans_eq (mul_one 1),
      by rw [hM, hM₁, mul_kronecker_mul, mul_kronecker_mul],
      by rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAM, hAM₁]⟩
  rw [hform.divisorPrice_eq hv, hA.divisorPrice_eq hv, hA₁.divisorPrice_eq hv,
    ← softMax_add_prod, ← softMax_comp_equiv (Equiv.prodProdProdComm _ _ _ _)]
  simp only [kroneckerMap_apply, AbsoluteValue.logTwo_mul, Function.comp_def,
    Equiv.prodProdProdComm_apply]

/-- **Direct sums.** `divisorPrice` of a block diagonal matrix is the soft maximum of the values of
its blocks: its elementary divisors are those of the blocks together. -/
@[simp]
theorem divisorPrice_blockDiagonal' {τ : Type*} [Fintype τ] [DecidableEq τ] {m n : τ → Type*}
    [∀ t, Fintype (m t)] [∀ t, Fintype (n t)] (M : ∀ t, Matrix (m t) (n t) K) :
    divisorPrice v g (blockDiagonal' M) = softMax g fun t => divisorPrice v g (M t) := by
  by_cases hv : IsNonarchimedean v
  swap
  · simp only [divisorPrice_of_not_isNonarchimedean hv]
    exact (softMax_eq_bot_iff.2 fun _ => rfl).symm
  choose A hA using fun t => exists_isForm hv (M t)
  choose B B' C C' hB hB' hC hC' hM hA' using fun t => (hA t).exists_eq
  have hne {x y} (h : blockDiagonal' A x y ≠ 0) : x.1 = y.1 :=
    not_imp_comm.1 (blockDiagonal'_apply_ne A x.2 y.2) h
  have hform : IsForm v (blockDiagonal' M) (blockDiagonal' A) := by
    refine ⟨?_, ?_, blockDiagonal' B, blockDiagonal' B', blockDiagonal' C, blockDiagonal' C',
      abv_blockDiagonal'_apply_le zero_le_one hB, abv_blockDiagonal'_apply_le zero_le_one hB',
      abv_blockDiagonal'_apply_le zero_le_one hC, abv_blockDiagonal'_apply_le zero_le_one hC',
      ?_, ?_⟩
    · rintro ⟨t, i⟩ ⟨s, j⟩ ⟨s', j'⟩ hj hj'
      obtain rfl : t = s := hne hj
      obtain rfl : t = s' := hne hj'
      rw [blockDiagonal'_apply_eq] at hj hj'
      rw [(hA t).row i j j' hj hj']
    · rintro ⟨t, i⟩ ⟨t', i'⟩ ⟨s, j⟩ hi hi'
      obtain rfl : t = s := hne hi
      obtain rfl : t' = t := hne hi'
      rw [blockDiagonal'_apply_eq] at hi hi'
      rw [(hA t').col i i' j hi hi']
    · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
      exact congrArg blockDiagonal' (funext hM)
    · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
      exact congrArg blockDiagonal' (funext hA')
  -- the entries of `blockDiagonal' A` outside the blocks vanish
  let e (x : Σ t, Fin (Fintype.card (m t)) × Fin (Fintype.card (n t))) :
      (Σ t, Fin (Fintype.card (m t))) × (Σ t, Fin (Fintype.card (n t))) :=
    (⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩)
  have he : Function.Injective e := by
    rintro ⟨t, i, j⟩ ⟨s, i', j'⟩ h
    simp only [e, Prod.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨⟨rfl, hi⟩, -, hj⟩ := h
    rw [eq_of_heq hi, eq_of_heq hj]
  simp_rw [hform.divisorPrice_eq hv, (hA _).divisorPrice_eq hv]
  rw [← softMax_comp_of_injective he fun p hp => ?_, softMax_sigma]
  · simp only [Function.comp_def, e, blockDiagonal'_apply_eq]
  · refine AbsoluteValue.logTwo_eq_bot_iff.2 (by_contra fun h => hp ?_)
    obtain ⟨⟨t, i⟩, ⟨s, j⟩⟩ := p
    obtain rfl : t = s := hne h
    exact ⟨⟨t, i, j⟩, rfl⟩

/-- **Disjoint blocks.** If the matrices `M t` have pairwise disjoint sets of nonzero rows and
pairwise disjoint sets of nonzero columns, then `divisorPrice` of their sum is the soft maximum of
their values: the elementary divisors of the sum are those of the summands together. -/
theorem divisorPrice_sum_of_pairwise_disjoint {τ : Type*} [Fintype τ] (M : τ → Matrix ι κ K)
    (hrow : Pairwise (Function.onFun Disjoint fun t => Function.support (M t).row))
    (hcol : Pairwise (Function.onFun Disjoint fun t => Function.support (M t).col)) :
    divisorPrice v g (∑ t, M t) = softMax g fun t => divisorPrice v g (M t) := by
  classical
  have hb (t s : τ) (i : ι) (j : κ) :
      blockDiagonal' M ⟨t, i⟩ ⟨s, j⟩ = if t = s then M t i j else 0 := by
    rw [← blockDiagonal'_eq_blockDiagonal, blockDiagonal_apply]
  have hrow0 {t u : τ} (htu : t ≠ u) {i : ι} (hi : (M t).row i ≠ 0) (j : κ) : M u i j = 0 := by
    have h := congrFun (Function.notMem_support.1 (Set.disjoint_left.1 (hrow htu) hi)) j
    rwa [row_apply, Pi.zero_apply] at h
  have hcol0 {t u : τ} (htu : t ≠ u) {j : κ} (hj : (M t).col j ≠ 0) (i : ι) : M u i j = 0 := by
    have h := congrFun (Function.notMem_support.1 (Set.disjoint_left.1 (hcol htu) hj)) i
    rwa [col_apply, Pi.zero_apply] at h
  rw [← divisorPrice_blockDiagonal']
  refine le_antisymm ?_ ?_
  · -- adding up the block rows and the block columns gives the sum
    let X : Matrix ι (Σ _ : τ, ι) K := of fun i x => if i = x.2 then 1 else 0
    let Y : Matrix (Σ _ : τ, κ) κ K := of fun y j => if y.2 = j then 1 else 0
    have hXY : X * blockDiagonal' M * Y = ∑ t, M t := by
      ext i j
      simp [X, Y, Matrix.mul_apply, Fintype.sum_sigma, hb, Matrix.sum_apply]
    rw [← hXY]
    exact divisorPrice_mul_mul_le _ (fun i x => by simp only [X, of_apply]; split_ifs <;> simp)
      fun y j => by simp only [Y, of_apply]; split_ifs <;> simp
  · -- the block `(t, t)` keeps the nonzero rows and columns of `M t`, and the others vanish
    let X : Matrix (Σ _ : τ, ι) ι K := of fun x i => if x.2 = i ∧ (M x.1).row i ≠ 0 then 1 else 0
    let Y : Matrix κ (Σ _ : τ, κ) K := of fun j y => if j = y.2 ∧ (M y.1).col j ≠ 0 then 1 else 0
    have hXY : X * (∑ t, M t) * Y = blockDiagonal' M := by
      ext ⟨t, i⟩ ⟨s, j⟩
      have h : (X * (∑ t, M t) * Y) ⟨t, i⟩ ⟨s, j⟩ =
          if (M t).row i ≠ 0 ∧ (M s).col j ≠ 0 then ∑ u, M u i j else 0 := by
        simp only [X, Y, Matrix.mul_apply, of_apply, ite_and, Matrix.sum_apply]
        by_cases hi : (M t).row i = 0 <;> by_cases hj : (M s).col j = 0 <;> simp [hi, hj]
      rw [h, hb]
      split_ifs with hij hts hts
      · exact Fintype.sum_eq_single t fun u hu => hrow0 hu.symm hij.1 j
      · exact sum_eq_zero fun u _ => by
          by_cases htu : t = u
          · exact htu ▸ hcol0 (Ne.symm hts) hij.2 i
          · exact hrow0 htu hij.1 j
      · subst hts
        by_contra hne
        refine hij ⟨fun hi => hne ?_, fun hj => hne ?_⟩
        · simpa using (congrFun hi j).symm
        · simpa using (congrFun hj i).symm
      · rfl
    rw [← hXY]
    exact divisorPrice_mul_mul_le _ (fun x i => by simp only [X, of_apply]; split_ifs <;> simp)
      fun j y => by simp only [Y, of_apply]; split_ifs <;> simp

/-- Transposing does not change `divisorPrice`. -/
@[simp]
theorem divisorPrice_transpose (M : Matrix ι κ K) :
    divisorPrice v g Mᵀ = divisorPrice v g M := by
  by_cases hv : IsNonarchimedean v
  swap
  · simp [divisorPrice_of_not_isNonarchimedean hv]
  obtain ⟨A, hA⟩ := exists_isForm hv M
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hA'⟩ := hA.exists_eq
  have hform : IsForm v Mᵀ Aᵀ :=
    ⟨fun j i i' hi hi' => by
        rw [transpose_apply] at hi hi'
        exact hA.col i i' j hi hi',
      fun j j' i hj hj' => by
        rw [transpose_apply] at hj hj'
        exact hA.row i j j' hj hj',
      Cᵀ, C'ᵀ, Bᵀ, B'ᵀ, fun i j => by rw [transpose_apply]; exact hC j i,
      fun i j => by rw [transpose_apply]; exact hC' j i,
      fun i j => by rw [transpose_apply]; exact hB j i,
      fun i j => by rw [transpose_apply]; exact hB' j i,
      by rw [hM, transpose_mul, transpose_mul, Matrix.mul_assoc],
      by rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, hA']⟩
  rw [hform.divisorPrice_eq hv, hA.divisorPrice_eq hv]
  simpa only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    transpose_apply] using softMax_comp_equiv (Equiv.prodComm _ _) fun p => v.logTwo (A p.1 p.2)

/-- The largest `log₂ v(x)` over the entries of a form is the largest over the entries of the
matrix. -/
private theorem IsForm.sup_logTwo_eq {α β : Type*} [Fintype α] [Fintype β] {M : Matrix ι κ K}
    {A : Matrix α β K} (hA : IsForm v M A) (hv : IsNonarchimedean v) :
    univ.sup (fun p : α × β => v.logTwo (A p.1 p.2)) =
      univ.sup fun p : ι × κ => v.logTwo (M p.1 p.2) := by
  obtain ⟨B, B', C, C', hB, hB', hC, hC', hM, hA'⟩ := hA.exists_eq
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← hA']
    exact sup_logTwo_mul_mul_le_of_isNonarchimedean hv hB' hC'
  · conv_lhs => rw [hM]
    exact sup_logTwo_mul_mul_le_of_isNonarchimedean hv hB hC

/-- **The largest divisor.** For `g ≤ 0`, `divisorPrice v g M` is `log₂` of the largest absolute
value of an entry of `M`, and `⊥` for the zero matrix. -/
theorem divisorPrice_of_nonpos (hv : IsNonarchimedean v) (hg : g ≤ 0) (M : Matrix ι κ K) :
    divisorPrice v g M = univ.sup fun p : ι × κ => v.logTwo (M p.1 p.2) := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  rw [hA.divisorPrice_eq hv, softMax_of_nonpos hg, hA.sup_logTwo_eq hv]

/-- `log₂` of the largest absolute value of an entry of `M` is at most `divisorPrice v g M`. -/
theorem sup_logTwo_le_divisorPrice (hv : IsNonarchimedean v) (g : ℝ) (M : Matrix ι κ K) :
    univ.sup (fun p : ι × κ => v.logTwo (M p.1 p.2)) ≤ divisorPrice v g M := by
  obtain ⟨A, hA⟩ := exists_isForm hv M
  rw [hA.divisorPrice_eq hv, ← hA.sup_logTwo_eq hv]
  exact sup_le_softMax g _

/-- `log₂` of the absolute value of an entry of `M` is at most `divisorPrice v g M`. -/
theorem logTwo_apply_le_divisorPrice (hv : IsNonarchimedean v) (g : ℝ) (M : Matrix ι κ K) (i : ι)
    (j : κ) : v.logTwo (M i j) ≤ divisorPrice v g M :=
  (le_sup (f := fun p : ι × κ => v.logTwo (M p.1 p.2)) (mem_univ (i, j))).trans
    (sup_logTwo_le_divisorPrice hv g M)

/-- `divisorPrice v g M` is monotone in `g`. -/
theorem divisorPrice_mono_left (M : Matrix ι κ K) : Monotone fun g => divisorPrice v g M := by
  intro g g' hg
  by_cases hv : IsNonarchimedean v
  swap
  · simp [divisorPrice_of_not_isNonarchimedean hv]
  obtain ⟨A, hA⟩ := exists_isForm hv M
  simp only [hA.divisorPrice_eq hv]
  exact softMax_mono_left _ hg

/-- **Rank at most one.** For a matrix of rank at most `1`, `divisorPrice v g M` is `log₂` of the
largest absolute value of an entry of `M`, and `⊥` for the zero matrix. -/
theorem divisorPrice_of_rank_le_one (hv : IsNonarchimedean v) {M : Matrix ι κ K}
    (hM : M.rank ≤ 1) :
    divisorPrice v g M = univ.sup fun p : ι × κ => v.logTwo (M p.1 p.2) := by
  classical
  obtain ⟨A, hA⟩ := exists_isForm hv M
  rw [hA.rank_eq_card_ne_zero] at hM
  rw [hA.divisorPrice_eq hv, softMax_eq_sup_of_subsingleton fun p hp q hq => ?_,
    hA.sup_logTwo_eq hv]
  exact card_le_one.1 hM p (by simpa using hp) q (by simpa using hq)

/-- **A single column.** For a matrix with at most one column, `divisorPrice v g M` is `log₂` of
the largest absolute value of an entry of `M`, and `⊥` for the zero matrix. -/
theorem divisorPrice_of_subsingleton_right [Subsingleton κ] (hv : IsNonarchimedean v)
    (M : Matrix ι κ K) :
    divisorPrice v g M = univ.sup fun p : ι × κ => v.logTwo (M p.1 p.2) :=
  divisorPrice_of_rank_le_one hv (M.rank_le_card_width.trans
    (Fintype.card_le_one_iff_subsingleton.2 inferInstance))

/-- **A single row.** For a matrix with at most one row, `divisorPrice v g M` is `log₂` of the
largest absolute value of an entry of `M`, and `⊥` for the zero matrix. -/
theorem divisorPrice_of_subsingleton_left [Subsingleton ι] (hv : IsNonarchimedean v)
    (M : Matrix ι κ K) :
    divisorPrice v g M = univ.sup fun p : ι × κ => v.logTwo (M p.1 p.2) :=
  divisorPrice_of_rank_le_one hv (M.rank_le_card_height.trans
    (Fintype.card_le_one_iff_subsingleton.2 inferInstance))

/-- **The rank bound.** For `g ≥ 0`, `divisorPrice v g M` is at most `log₂` of the largest absolute
value of an entry of `M` plus `g · log₂ rank M`. -/
theorem divisorPrice_le_sup_add_mul_logb_rank (hg : 0 ≤ g) (M : Matrix ι κ K) :
    divisorPrice v g M ≤ univ.sup (fun p : ι × κ => v.logTwo (M p.1 p.2)) +
      ((g * Real.logb 2 M.rank : ℝ) : WithBot ℝ) := by
  classical
  by_cases hv : IsNonarchimedean v
  swap
  · simp [divisorPrice_of_not_isNonarchimedean hv]
  obtain ⟨A, hA⟩ := exists_isForm hv M
  rw [hA.divisorPrice_eq hv, hA.rank_eq_card_ne_zero, ← hA.sup_logTwo_eq hv,
    ← softMax_subtype (fun p : Fin _ × Fin _ => A p.1 p.2 ≠ 0)
      fun p hp => AbsoluteValue.logTwo_eq_bot_iff.2 (not_not.1 hp), ← Fintype.card_subtype]
  refine (softMax_le_sup_add_mul_logb_card hg _).trans (add_le_add_left ?_ _)
  exact Finset.sup_le fun p _ => le_sup (f := fun p => v.logTwo (A p.1 p.2)) (mem_univ p.val)

/-- **The rank bound for integral matrices.** For `g ≥ 0` and a matrix with entries of absolute
value at most `1`, `divisorPrice v g M ≤ g · log₂ rank M`. -/
theorem divisorPrice_le_mul_logb_rank (hg : 0 ≤ g) {M : Matrix ι κ K}
    (hM : ∀ i j, v (M i j) ≤ 1) :
    divisorPrice v g M ≤ ((g * Real.logb 2 M.rank : ℝ) : WithBot ℝ) := by
  refine (divisorPrice_le_sup_add_mul_logb_rank hg M).trans
    ((add_le_add_left (Finset.sup_le fun p _ => ?_) _).trans_eq (zero_add _))
  rw [← AbsoluteValue.logTwo_one (v := v), AbsoluteValue.logTwo_le_logTwo_iff, map_one]
  exact hM p.1 p.2

/-- **The minor bound.** If `M` has a nonzero `k × k` minor `μ` with `k ≠ 0`, then
`divisorPrice v g M` is at least `g · log₂ k + log₂ v(μ) / k`. The `k` leading elementary divisors
are nonzero, the product of their absolute values is at least `v(μ)`
(`Matrix.abv_det_submatrix_le_prod_abv_rectDiag`), and the soft maximum of `k` reals is at least
their mean plus `g · log₂ k` (`TauCeti.mul_logb_card_add_sum_div_card_le_softMax`). -/
theorem mul_logb_add_logb_abv_det_submatrix_div_le_divisorPrice (hv : IsNonarchimedean v) (g : ℝ)
    {M : Matrix ι κ K} {k : ℕ} (hk : k ≠ 0) (f : Fin k → ι) (f' : Fin k → κ)
    (hdet : (M.submatrix f f').det ≠ 0) :
    ((g * Real.logb 2 k + Real.logb 2 (v (M.submatrix f f').det) / k : ℝ) : WithBot ℝ) ≤
      divisorPrice v g M := by
  classical
  -- Reduce to rows and columns indexed by `Fin`.
  suffices H : ∀ {m n : ℕ} (N : Matrix (Fin m) (Fin n) K) (f : Fin k → Fin m) (f' : Fin k → Fin n),
      (N.submatrix f f').det ≠ 0 →
        ((g * Real.logb 2 k + Real.logb 2 (v (N.submatrix f f').det) / k : ℝ) : WithBot ℝ) ≤
          divisorPrice v g N by
    have hM : M.submatrix f f' = (M.submatrix (Fintype.equivFin ι).symm
        (Fintype.equivFin κ).symm).submatrix (Fintype.equivFin ι ∘ f)
          (Fintype.equivFin κ ∘ f') := by
      ext i j
      simp
    rw [← divisorPrice_submatrix M (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm, hM]
    exact H _ _ _ (hM ▸ hdet)
  intro m n N f f' hdet
  obtain ⟨U, D, V, hD, hd, h⟩ := exists_isRectDiag_eq_mul_mul_of_isNonarchimedean hv N
  -- The rows of a nonzero minor are distinct, so `k ≤ m`.
  have hf : Function.Injective f := fun i j hij => by
    by_contra hne
    exact hdet (det_zero_of_row_eq hne (by ext; simp [hij]))
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective f hf
  have h' := h
  rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply] at h'
  have hprod := abv_det_submatrix_le_prod_abv_rectDiag hv hD hd h' hkm f f'
  have hpos : 0 < v (N.submatrix f f').det := v.pos hdet
  -- So the `k` leading divisors are nonzero.
  have hd0 (j : Fin k) : D.rectDiag (Fin.castLE hkm j) ≠ 0 := fun h0 => by
    rw [Finset.prod_eq_zero (mem_univ j) (by rw [h0, map_zero])] at hprod
    exact hpos.not_ge hprod
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  calc ((g * Real.logb 2 k + Real.logb 2 (v (N.submatrix f f').det) / k : ℝ) : WithBot ℝ)
      ≤ ((g * Real.logb 2 (Fintype.card (Fin k)) +
          (∑ j, Real.logb 2 (v (D.rectDiag (Fin.castLE hkm j)))) / Fintype.card (Fin k) : ℝ) :
            WithBot ℝ) := by
        rw [Fintype.card_fin, WithBot.coe_le_coe,
          ← Real.logb_prod _ _ fun j _ => (v.pos (hd0 j)).ne']
        have := Real.logb_le_logb_of_le one_lt_two hpos hprod
        gcongr
    _ ≤ softMax g fun j => ((Real.logb 2 (v (D.rectDiag (Fin.castLE hkm j))) : ℝ) : WithBot ℝ) :=
        mul_logb_card_add_sum_div_card_le_softMax g _
    _ = softMax g ((fun i => v.logTwo (D.rectDiag i)) ∘ Fin.castLE hkm) :=
        congrArg _ (funext fun j => (AbsoluteValue.logTwo_of_ne_zero (hd0 j)).symm)
    _ ≤ softMax g fun i => v.logTwo (D.rectDiag i) :=
        softMax_comp_le_of_injective (Fin.castLE_injective hkm) _
    _ = divisorPrice v g N := (divisorPrice_eq_softMax_rectDiag hv hD h).symm

end Matrix
