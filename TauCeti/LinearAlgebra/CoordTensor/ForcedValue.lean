/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.LocalPrice
public import TauCeti.LinearAlgebra.CoordTensor.OfMatrix
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.DivisorPrice
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Rank
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.AbsoluteValue

/-!
# Forced values of local prices

Let `F` be a local price for a nonarchimedean absolute value `v` on a field `K` at a width function
`W` on a set `X` of sites (`TauCeti.IsLocalPrice`). Its value is forced on diagonal tensors and on
matrices at two sites.

* *Diagonal tensors.* On a nonempty finite set `S` of sites, the diagonal tensor with diagonal
  `c₁, …, c_q` (`TauCeti.CoordTensor.diagonal`) has the value `soft_(W S)(log₂ v(c_j))`, the soft
  maximum `TauCeti.softMax` over the nonzero `c_j` (`TauCeti.IsLocalPrice.apply_diagonal`). Its
  terms `c_j · ⊗_s e_j` form a block family, and each has the value `log₂ v(c_j)`.
* *Matrices.* Let `M = U * D * V` be an `m × n` matrix over `K`, with `U` and `V` invertible over
  the valuation ring `O_v` and `D` rectangular diagonal. Then `M`, as a tensor at two sites
  `a ≠ b` (`TauCeti.CoordTensor.ofMatrix`), has the value `soft_g(log₂ v(d_i))` over the nonzero
  diagonal entries `d_i` of `D`, where `g = W {a, b}` (`TauCeti.IsLocalPrice.apply_ofMatrix`). For
  `g > 0` this is `g · log₂ Σ_i v(d_i)^(1/g)`. The matrices `M` and `D` are integral restrictions of
  each other, through `U`, `V` and their inverses, so every flexible price takes the same value on
  them (`TauCeti.IsFlexiblePrice.apply_ofMatrix_mul_mul`), and `D` is a diagonal tensor in the
  format of `M`. Such a factorization exists for every matrix, with the `d_i` the elementary
  divisors of `M` over `O_v` (`Matrix.exists_isRectDiag_eq_mul_mul_of_isNonarchimedean`). So the
  value is the divisor price `Matrix.divisorPrice v g M`
  (`TauCeti.IsLocalPrice.apply_ofMatrix_eq_divisorPrice`).
* *The trivial absolute value.* Every `log₂ v(d_i)` is then `0`, so a nonzero matrix `M` has the
  value `g · log₂ rank M` (`TauCeti.IsLocalPrice.apply_ofMatrix_of_trivial`), and a nonzero
  diagonal tensor the value `W S · log₂` of the number of its nonzero diagonal entries
  (`TauCeti.IsLocalPrice.apply_diagonal_of_trivial`).

## Main results

* `TauCeti.IsLocalPrice.apply_diagonal`, `TauCeti.IsLocalPrice.apply_diagonal_of_trivial`: the
  values of diagonal tensors.
* `TauCeti.IsLocalPrice.apply_diagonal_lt_of_lt_one`: for `W S > 0` and `v(x) < 1`, the diagonal
  tensor `D_S(1, x)` has a value below `W S`.
* `TauCeti.IsFlexiblePrice.apply_ofMatrix_mul_mul`: a flexible price takes the same value on
  `U * M * V` as on `M`, for `U` and `V` invertible over the valuation ring.
* `TauCeti.IsLocalPrice.apply_ofMatrix_of_isRectDiag`: the value of a rectangular diagonal matrix.
* `TauCeti.IsLocalPrice.apply_ofMatrix`: the value of a matrix through its elementary divisors.
* `TauCeti.IsLocalPrice.apply_ofMatrix_eq_divisorPrice`: the value of a matrix is its divisor price
  `Matrix.divisorPrice v (W {a, b}) M`.
* `TauCeti.IsLocalPrice.apply_ofMatrix_of_trivial`: for the trivial absolute value, a nonzero
  matrix has the value `W {a, b} · log₂ rank M`.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. The value of a
  matrix is in the paragraph before Theorem A.1, p. 6, for the geometric functional, and the value
  of `diag(1, p^m)` at a finite place in the paragraph after it, p. 7. That paper uses natural
  logarithms.
-/

public section

namespace TauCeti

open CoordTensor Matrix

variable {K X : Type*} [Field K] [DecidableEq X] {v : AbsoluteValue K ℝ}
  {F : (S : Finset X) → CoordTensor K S → WithBot ℝ}

/-- **Flexible prices see matrices up to invertible integral matrices.** For `U` and `V` invertible
over the valuation ring `O_v`, a flexible price takes the same value on `U * M * V` as on `M`, as
tensors at two sites `a ≠ b`: each is an integral restriction of the other. -/
theorem IsFlexiblePrice.apply_ofMatrix_mul_mul (hF : IsFlexiblePrice v F) {a b : X} (hab : a ≠ b)
    {m n : ℕ} (U : GL (Fin m) (v.valuationSubring hF.nonarchimedean))
    (V : GL (Fin n) (v.valuationSubring hF.nonarchimedean)) (M : Matrix (Fin m) (Fin n) K) :
    F {a, b} (ofMatrix hab
      ((GeneralLinearGroup.map (v.valuationSubring hF.nonarchimedean).subtype U).val * M *
        (GeneralLinearGroup.map (v.valuationSubring hF.nonarchimedean).subtype V).val)) =
      F {a, b} (ofMatrix hab M) := by
  have hO {k : ℕ} (g : GL (Fin k) (v.valuationSubring hF.nonarchimedean)) (i j : Fin k) :
      v ((GeneralLinearGroup.map (v.valuationSubring hF.nonarchimedean).subtype g).val i j) ≤
        1 := by
    rw [GeneralLinearGroup.map_apply]
    exact (v.mem_valuationSubring_iff hF.nonarchimedean).1 (g i j).property
  refine le_antisymm (hF.mono _ _ _ (isIntegralRestriction_ofMatrix_mul_mul hab (hO U) (hO V) M)) ?_
  have hM : (GeneralLinearGroup.map (v.valuationSubring hF.nonarchimedean).subtype U⁻¹).val *
      ((GeneralLinearGroup.map (v.valuationSubring hF.nonarchimedean).subtype U).val * M *
        (GeneralLinearGroup.map (v.valuationSubring hF.nonarchimedean).subtype V).val) *
      (GeneralLinearGroup.map (v.valuationSubring hF.nonarchimedean).subtype V⁻¹).val = M := by
    rw [map_inv, map_inv]
    exact (GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq _ _).2 rfl
  conv_lhs => rw [← hM]
  exact hF.mono _ _ _ (isIntegralRestriction_ofMatrix_mul_mul hab (hO U⁻¹) (hO V⁻¹) _)

namespace IsLocalPrice

variable {W : Finset X → ℝ} [DecidableEq K]

/-- **Forced values on diagonal tensors.** On a nonempty finite set `S` of sites, a local price
gives the diagonal tensor with diagonal `c` the value `soft_(W S)(log₂ v(c_j))`, the soft maximum
over the nonzero `c_j`. Every nonzero `c_j` is asked to sit at an index tuple `(j, …, j)` of the
format `d`, as it does in the diagonal tensor `D_S(c)` with dimension `q` at every site. -/
theorem apply_diagonal (hF : IsLocalPrice v W F) {S : Finset X} (hS : S.Nonempty) (d : S → ℕ)
    {q : ℕ} (c : Fin q → K) (hc : ∀ j, c j ≠ 0 → ∀ s, (j : ℕ) < d s) :
    F S (diagonal d c) =
      softMax (W S) fun j : {j // c j ≠ 0} => ((Real.logb 2 (v (c j)) : ℝ) : WithBot ℝ) := by
  rw [diagonal_def, hF.map_sum_of_fintype hS d (isBlockFamily_diagonal c),
    ← softMax_subtype (fun j => c j ≠ 0) fun j hj => (hF.eq_bot_iff _ _).2 ?_]
  · exact congrArg _ (funext fun j => hF.toIsFlexiblePrice.apply_of_coeff_eq_ite S _ j.property
      (fun s => ⟨j, hc j j.property s⟩) fun _ => by simp only [Fin.ext_iff])
  · rw [not_not] at hj
    funext x
    simp [hj]

omit [DecidableEq K] in
/-- For `W S > 0` and `v(x) < 1`, a local price gives the diagonal tensor `D_S(1, x)`, with
dimension `2` at every site, a value below `W S`. -/
theorem apply_diagonal_lt_of_lt_one (hF : IsLocalPrice v W F) {S : Finset X} (hW : 0 < W S) {x : K}
    (hx : v x < 1) : F S (diagonal (fun _ => 2) ![1, x]) < (W S : WithBot ℝ) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · -- On the empty set the only entry is `1 + x`, and `v (1 + x) ≤ 1`.
    rw [hF.toIsFlexiblePrice.apply_eq_entrySize_of_subsingleton]
    refine (entrySize_le_iff.2 fun y _ => ?_).trans_lt (WithBot.coe_pos.2 hW)
    rw [WithBot.coe_le_zero]
    refine Real.logb_nonpos one_lt_two (v.nonneg _) ?_
    simpa [coeff_diagonal, Fin.sum_univ_two, hx.le] using hF.nonarchimedean 1 x
  -- Bound `log₂ v(x)`, which is `⊥` for `x = 0`, by a negative real `b`.
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, b < 0 ∧ v.logTwo x ≤ b := by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨-1, neg_one_lt_zero, by simp⟩
    · exact ⟨_, Real.logb_neg one_lt_two (v.pos hx0) hx, (AbsoluteValue.logTwo_of_ne_zero hx0).le⟩
  have hsoft : F S (diagonal (fun _ => 2) ![1, x]) ≤
      softMax (W S) fun j : Fin 2 => ((![0, b] j : ℝ) : WithBot ℝ) := by
    rw [hF.apply_diagonal hS _ _ fun j _ _ => j.isLt]
    calc _ = softMax (W S) fun j : {j // ![1, x] j ≠ 0} => v.logTwo (![1, x] j) :=
          congrArg _ (funext fun j => (AbsoluteValue.logTwo_of_ne_zero j.property).symm)
      _ = softMax (W S) fun j => v.logTwo (![1, x] j) :=
          softMax_subtype (c := fun j => v.logTwo (![1, x] j)) _ fun j hj =>
            AbsoluteValue.logTwo_eq_bot_iff.2 (not_not.1 hj)
      _ ≤ _ := softMax_mono_right _ fun j => by fin_cases j <;> simp [hb]
  refine hsoft.trans_lt ?_
  rw [softMax_coe_of_pos hW, WithBot.coe_lt_coe, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, Real.rpow_zero]
  have hlt : (2 : ℝ) ^ (b / W S) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos hb0 hW)
  calc W S * Real.logb 2 (1 + (2 : ℝ) ^ (b / W S))
      < W S * Real.logb 2 2 := mul_lt_mul_of_pos_left
        (Real.logb_lt_logb one_lt_two (by positivity) (by linarith)) hW
    _ = W S := by rw [Real.logb_self_eq_one one_lt_two, mul_one]

/-- **Forced values on diagonal tensors, for the trivial absolute value.** On a nonempty finite set
`S` of sites, a local price for the trivial absolute value gives a nonzero diagonal tensor the
value `W S · log₂` of the number of its nonzero diagonal entries. -/
theorem apply_diagonal_of_trivial (hF : IsLocalPrice AbsoluteValue.trivial W F)
    {S : Finset X} (hS : S.Nonempty) (d : S → ℕ) {q : ℕ} {c : Fin q → K} (hc0 : c ≠ 0)
    (hc : ∀ j, c j ≠ 0 → ∀ s, (j : ℕ) < d s) :
    F S (diagonal d c) = ((W S * Real.logb 2 (Finset.univ.filter fun j => c j ≠ 0).card : ℝ) :
      WithBot ℝ) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hc0
  have : Nonempty {j // c j ≠ 0} := ⟨⟨j₀, hj₀⟩⟩
  rw [hF.apply_diagonal hS d c hc]
  have h0 (j : {j // c j ≠ 0}) :
      ((Real.logb 2 (AbsoluteValue.trivial (R := K) (S := ℝ) (c j)) : ℝ) : WithBot ℝ) = 0 := by
    rw [AbsoluteValue.trivial_apply j.property, Real.logb_one, WithBot.coe_zero]
  simp only [h0]
  rw [softMax_const (hF.width_nonneg S hS), zero_add, Fintype.card_subtype]

/-- **Forced values on rectangular diagonal matrices.** A local price gives a rectangular diagonal
matrix `D`, as a tensor at two sites `a ≠ b`, the value `soft_g(log₂ v(d_i))`, the soft maximum
over the nonzero diagonal entries `d_i` of `D`, with `g = W {a, b}`. -/
theorem apply_ofMatrix_of_isRectDiag (hF : IsLocalPrice v W F) {a b : X} (hab : a ≠ b) {m n : ℕ}
    {D : Matrix (Fin m) (Fin n) K} (hD : D.IsRectDiag) :
    F {a, b} (ofMatrix hab D) = softMax (W {a, b})
      fun i : {i // D.rectDiag i ≠ 0} => ((Real.logb 2 (v (D.rectDiag i)) : ℝ) : WithBot ℝ) := by
  rw [ofMatrix_eq_diagonal hab hD]
  exact hF.apply_diagonal (Finset.insert_nonempty _ _) _ _ fun _ hi =>
    lt_dim_ofMatrix_of_rectDiag_ne_zero hab hi

/-- **Forced values on matrices.** Let `M = U * D * V` with `U` and `V` invertible over the
valuation ring `O_v` and `D` rectangular diagonal, so that the nonzero diagonal entries `d_i` of
`D` are the elementary divisors of `M` over `O_v`. A local price gives `M`, as a tensor at two
sites `a ≠ b`, the value `soft_g(log₂ v(d_i))`, the soft maximum over the nonzero `d_i`, with
`g = W {a, b}`. -/
theorem apply_ofMatrix (hF : IsLocalPrice v W F) {a b : X} (hab : a ≠ b) {m n : ℕ}
    {U : GL (Fin m) (v.valuationSubring hF.nonarchimedean)}
    {V : GL (Fin n) (v.valuationSubring hF.nonarchimedean)} {M D : Matrix (Fin m) (Fin n) K}
    (hD : D.IsRectDiag)
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hF.nonarchimedean).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hF.nonarchimedean).subtype V).val) :
    F {a, b} (ofMatrix hab M) = softMax (W {a, b})
      fun i : {i // D.rectDiag i ≠ 0} => ((Real.logb 2 (v (D.rectDiag i)) : ℝ) : WithBot ℝ) := by
  rw [h, hF.toIsFlexiblePrice.apply_ofMatrix_mul_mul, hF.apply_ofMatrix_of_isRectDiag hab hD]

omit [DecidableEq K] in
/-- **Forced values on matrices, as divisor prices.** A local price gives a matrix `M`, as a tensor
at two sites `a ≠ b`, the value `Matrix.divisorPrice v g M` with `g = W {a, b}`: the soft maximum
of `log₂ v(d_i)` over the elementary divisors `d_i` of `M` over `O_v`. -/
theorem apply_ofMatrix_eq_divisorPrice (hF : IsLocalPrice v W F) {a b : X} (hab : a ≠ b)
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    F {a, b} (ofMatrix hab M) = M.divisorPrice v (W {a, b}) := by
  classical
  obtain ⟨U, D, V, hD, -, h⟩ := exists_isRectDiag_eq_mul_mul_of_isNonarchimedean hF.nonarchimedean M
  rw [hF.apply_ofMatrix hab hD h, divisorPrice_eq_softMax_rectDiag hF.nonarchimedean hD h,
    ← softMax_subtype (fun i => D.rectDiag i ≠ 0)
      fun i hi => AbsoluteValue.logTwo_eq_bot_iff.2 (not_not.1 hi)]
  exact congrArg _ (funext fun i => (AbsoluteValue.logTwo_of_ne_zero i.property).symm)

/-- **Forced values on matrices, for the trivial absolute value.** A local price for the trivial
absolute value gives a nonzero matrix `M`, as a tensor at two sites `a ≠ b`, the value
`W {a, b} · log₂ rank M`. -/
theorem apply_ofMatrix_of_trivial (hF : IsLocalPrice AbsoluteValue.trivial W F)
    {a b : X} (hab : a ≠ b) {m n : ℕ} {M : Matrix (Fin m) (Fin n) K} (hM : M ≠ 0) :
    F {a, b} (ofMatrix hab M) = ((W {a, b} * Real.logb 2 M.rank : ℝ) : WithBot ℝ) := by
  obtain ⟨U, D, V, hD, -, h⟩ := exists_isRectDiag_eq_mul_mul_of_isNonarchimedean hF.nonarchimedean M
  have hrank : M.rank = D.rank := by
    rw [h, rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units _),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units _)]
  have hD0 : D.rectDiag ≠ 0 := fun h0 => hM (Matrix.rank_eq_zero_iff.1 (by
    rw [hrank, hD.rank_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ hi => hi (congrFun h0 i)))
  rw [hrank, hD.rank_eq_card, h, hF.toIsFlexiblePrice.apply_ofMatrix_mul_mul,
    ofMatrix_eq_diagonal hab hD, hF.apply_diagonal_of_trivial (Finset.insert_nonempty _ _) _ hD0
      fun _ hi => lt_dim_ofMatrix_of_rectDiag_ne_zero hab hi]

end IsLocalPrice

end TauCeti
