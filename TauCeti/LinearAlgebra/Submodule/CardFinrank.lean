/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RingTheory.Polynomial.GaussianBinomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-!
# The number of subspaces of a given dimension over a finite field

For a finite division ring `K` with `q` elements and a finite `K`-vector space `V` of dimension
`n`, the number of `k`-dimensional subspaces of `V` is the Gaussian binomial coefficient
`[n k]_q`, evaluated at the integer `q` (not at its image in `K`). For `k > n` both sides are `0`.

The linearly independent `k`-tuples of `V` are counted by `card_linearIndependent`; sending a
tuple to its span partitions them according to the `k`-dimensional subspace they span, and the
tuples spanning a given subspace `W` are exactly the linearly independent `k`-tuples of `W`
(`Submodule.linearIndependentSpanEqEquiv`). The count follows from the product formula
`TauCeti.gaussianBinomial_mul_prod_pow_sub_pow`.

## Main results

* `TauCeti.card_submodule_finrank_eq_gaussianBinomial`: the number of `k`-dimensional subspaces
  of `V` is `[finrank K V k]_q`.
* `TauCeti.card_submodule_le_finrank_eq_gaussianBinomial`: the number of subspaces of dimension
  `dim U + k` containing a subspace `U` is `[dim V - dim U, k]_q`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 1.7.2.
-/

public section

open Finset Module Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- **The number of `k`-dimensional subspaces** of a finite vector space `V` over a finite
division ring `K` with `q` elements is the Gaussian binomial coefficient `[finrank K V k]_q`. -/
theorem card_submodule_finrank_eq_gaussianBinomial (k : ℕ) :
    Nat.card {W : Submodule K V // finrank K W = k} =
      gaussianBinomial (Fintype.card K) (finrank K V) k := by
  classical
  have := Fintype.ofFinite V
  set q := Fintype.card K
  set n := finrank K V
  rcases lt_or_ge n k with hnk | hkn
  · rw [gaussianBinomial_eq_zero_of_lt _ hnk, Nat.card_eq_zero]
    exact .inl ⟨fun W ↦ (W.val.finrank_le.trans_lt hnk).ne W.property⟩
  let Sub := {W : Submodule K V // finrank K W = k}
  let span' : {s : Fin k → V // LinearIndependent K s} → Sub := fun s ↦
    ⟨span K (Set.range s.val), by rw [finrank_span_eq_card s.property, Fintype.card_fin]⟩
  -- Every subspace in the image is spanned by as many tuples as there are independent
  -- `k`-tuples in a `k`-dimensional space.
  have hfiber (W : Sub) : Nat.card {s // span' s = W} = ∏ i : Fin k, (q ^ k - q ^ i.val) := by
    rw [Nat.card_congr ((Equiv.subtypeEquivRight fun s ↦ Subtype.ext_iff).trans
        (W.val.linearIndependentSpanEqEquiv (W.property.trans (Fintype.card_fin k).symm))),
      card_linearIndependent W.property.ge, W.property]
  have hcount : Nat.card Sub * ∏ i : Fin k, (q ^ k - q ^ i.val) =
      ∏ i : Fin k, (q ^ n - q ^ i.val) := by
    rw [← card_linearIndependent hkn, Nat.card_congr (Equiv.sigmaFiberEquiv span').symm,
      Nat.card_sigma, sum_congr rfl fun W _ ↦ hfiber W]
    simp [Nat.card_eq_fintype_card]
  have hq : 1 < q := Fintype.one_lt_card
  have hpos : 0 < ∏ i : Fin k, (q ^ k - q ^ i.val) :=
    prod_pos fun i _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq i.isLt)
  refine Nat.eq_of_mul_eq_mul_right hpos (hcount.trans ?_)
  -- Compare with the product formula for the Gaussian coefficient in `ℤ`.
  have key := gaussianBinomial_mul_prod_pow_sub_pow (q : ℤ) n k
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range] at key
  have hG : ((gaussianBinomial q n k : ℕ) : ℤ) = gaussianBinomial (q : ℤ) n k :=
    map_gaussianBinomial (Nat.castRingHom ℤ) q n k
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, hG, Nat.cast_prod_pow_sub_pow hq.le, Nat.cast_prod_pow_sub_pow hq.le]
  exact key.symm

/-- **The number of subspaces of a given dimension containing a fixed subspace.** The subspaces of
`V` containing `U` of dimension `dim U + k` correspond to the `k`-dimensional subspaces of `V ⧸ U`
(`Submodule.comapMkQRelIso`), so there are `[dim V - dim U, k]_q` of them. -/
theorem card_submodule_le_finrank_eq_gaussianBinomial (U : Submodule K V) (k : ℕ) :
    Nat.card {W : Submodule K V // U ≤ W ∧ finrank K W = finrank K U + k} =
      gaussianBinomial (Fintype.card K) (finrank K V - finrank K U) k := by
  -- `dim (W'.comap U.mkQ) = dim W' + dim U` for every subspace `W'` of `V ⧸ U`
  have hcomap (W' : Submodule K (V ⧸ U)) :
      finrank K (W'.comap U.mkQ) = finrank K W' + finrank K U := by
    rw [LinearMap.finrank_comap_of_surjective U.mkQ_surjective, ker_mkQ]
  let e : {W' : Submodule K (V ⧸ U) // finrank K W' = k} ≃
      {W : Submodule K V // U ≤ W ∧ finrank K W = finrank K U + k} :=
    { toFun W' := ⟨W'.val.comap U.mkQ, U.le_comap_mkQ W'.val, by rw [hcomap, W'.property, add_comm]⟩
      invFun W := ⟨W.val.map U.mkQ, by
        have h := hcomap (W.val.map U.mkQ)
        rw [comap_map_mkQ, sup_eq_right.mpr W.property.left, W.property.right] at h
        omega⟩
      left_inv W' := Subtype.ext (map_comap_eq_of_surjective U.mkQ_surjective W'.val)
      right_inv W := Subtype.ext (by
        simp only
        rw [comap_map_mkQ, sup_eq_right.mpr W.property.left]) }
  have : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  rw [← Nat.card_congr e, card_submodule_finrank_eq_gaussianBinomial,
    ← finrank_quotient_add_finrank U, Nat.add_sub_cancel]

end TauCeti
