/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.LinearAlgebra.Submodule.CardFinrank
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Counting subspaces by their intersections with a flag

Let `K` be a finite division ring with `q` elements. For subspaces `S ≤ U ≤ Y` of a `K`-vector
space, `Y` finite-dimensional, the subspaces `W ≤ Y` with `W ∩ U = S` and `dim W = dim S + d`
number

`q ^ ((dim U - dim S) d) · [dim Y - dim U, d]_q`,

where `[n, k]_q` is the Gaussian binomial coefficient: the image of `W` in `Y / U` is an arbitrary
`d`-dimensional subspace, and the `W` with a given image are the complements of `U / S` in a space
of dimension `dim U - dim S + d`. Iterating along a decreasing flag `F₀ ≥ F₁ ≥ ⋯ ≥ F_N = 0`, the
number of subspaces `W ≤ F₀` for which `dim (W ∩ Fⱼ) - dim (W ∩ Fⱼ₊₁) = dⱼ` for all `j < N` is

`∏_{j < N} q ^ ((dim Fⱼ₊₁ - ∑_{j < i < N} dᵢ) dⱼ) · [dim Fⱼ - dim Fⱼ₊₁, dⱼ]_q`.

The count is used for the elementary abelian subgroups of a finite abelian `p`-group with a given
quotient type, where the flag is formed by the elements of the socle divisible by the powers of
`p`.

## Main results

* `Submodule.natCard_inf_eq_sup_eq`: the relative complements of `U` in the interval `[S, Y]`.
* `TauCeti.natCard_submodule_inf_eq_finrank_eq`: the subspaces of `Y` of given dimension with given
  intersection with `U`.
* `TauCeti.natCard_submodule_finrank_inf_flag`: the subspaces with given dimensions of the
  intersections with the members of a flag.

## References

* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.4, where the count is
  made for the socle flag of a nilpotent module.
-/

public section

open Finset Module Submodule

namespace Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The relative complements of `U` in the interval `[S, ⊤]`. -/
private theorem natCard_inf_eq_sup_eq_top [FiniteDimensional K V] {S U : Submodule K V}
    (hSU : S ≤ U) :
    Nat.card {W : Submodule K V // U ⊓ W = S ∧ U ⊔ W = ⊤} =
      Nat.card K ^ ((finrank K U - finrank K S) * (finrank K V - finrank K U)) := by
  have hU : (U.map S.mkQ).comap S.mkQ = U := by rw [comap_map_mkQ, sup_eq_right.2 hSU]
  -- the subspaces containing `S` are the subspaces of `V ⧸ S`
  let e : {Q : Submodule K (V ⧸ S) // IsCompl (U.map S.mkQ) Q} ≃
      {W : Submodule K V // U ⊓ W = S ∧ U ⊔ W = ⊤} :=
    ((comapMkQRelIso S).toEquiv.subtypeEquiv
      (q := fun W : Set.Ici S ↦ U ⊓ W.val = S ∧ U ⊔ W.val = ⊤) fun Q ↦ by
        -- the isomorphism is `comap S.mkQ` by definition
        have hcoe : ((comapMkQRelIso S).toEquiv Q).val = Q.comap S.mkQ := rfl
        have hinj := comap_injective_of_surjective S.mkQ_surjective
        have hsup : (U.map S.mkQ ⊔ Q).comap S.mkQ = U ⊔ Q.comap S.mkQ := by
          rw [← map_comap_eq_of_surjective S.mkQ_surjective Q, ← map_sup, comap_map_mkQ,
            comap_map_mkQ, sup_left_comm, ← sup_assoc, sup_comm U S, sup_eq_right.2 hSU]
        rw [hcoe, isCompl_iff, disjoint_iff, codisjoint_iff, ← hinj.eq_iff, comap_inf, hU,
          comap_bot, ker_mkQ, ← hinj.eq_iff (b := ⊤), comap_top, hsup]).trans <|
      Equiv.subtypeSubtypeEquivSubtype (p := (S ≤ ·))
        (q := fun W ↦ U ⊓ W = S ∧ U ⊔ W = ⊤) fun h ↦ h.1.ge.trans inf_le_right
  have hUS : finrank K (U.map S.mkQ) = finrank K U - finrank K S := by
    have := LinearMap.finrank_comap_of_surjective S.mkQ_surjective (U.map S.mkQ)
    rw [hU, ker_mkQ] at this
    omega
  have := S.finrank_quotient_add_finrank
  have := finrank_mono hSU
  rw [← Nat.card_congr e, natCard_isCompl, hUS]
  congr 2
  omega

/-- **The number of relative complements.** For subspaces `S ≤ U ≤ Y` over a division ring with
`q` elements, `Y` finite-dimensional, there are `q ^ ((dim U - dim S) (dim Y - dim U))` subspaces
`W` with `U ⊓ W = S` and `U ⊔ W = Y`. Over an infinite division ring `Nat.card K = 0`, and both
sides vanish unless `U` is `S` or `Y`. -/
theorem natCard_inf_eq_sup_eq {S U Y : Submodule K V} [FiniteDimensional K Y] (hSU : S ≤ U)
    (hUY : U ≤ Y) :
    Nat.card {W : Submodule K V // U ⊓ W = S ∧ U ⊔ W = Y} =
      Nat.card K ^ ((finrank K U - finrank K S) * (finrank K Y - finrank K U)) := by
  have hmap {X : Submodule K V} (hX : X ≤ Y) : (X.submoduleOf Y).map Y.subtype = X := by
    rw [map_subtype_submoduleOf, inf_eq_left.2 hX]
  -- the subspaces of `V` contained in `Y` are the subspaces of `Y`
  let e : {W : Submodule K Y // U.submoduleOf Y ⊓ W = S.submoduleOf Y ∧
        U.submoduleOf Y ⊔ W = ⊤} ≃ {W : Submodule K V // U ⊓ W = S ∧ U ⊔ W = Y} :=
    (Y.mapIic.toEquiv.subtypeEquiv (q := fun W : Set.Iic Y ↦ U ⊓ W.val = S ∧ U ⊔ W.val = Y)
      fun W ↦ by
        have hinj := map_injective_of_injective Y.injective_subtype
        rw [OrderIso.coe_toEquiv, coe_mapIic_apply, ← hinj.eq_iff,
          map_inf _ Y.injective_subtype, hmap hUY, hmap (hSU.trans hUY), ← hinj.eq_iff (b := ⊤),
          map_sup, hmap hUY, map_subtype_top]).trans <|
      Equiv.subtypeSubtypeEquivSubtype (p := (· ≤ Y))
        (q := fun W ↦ U ⊓ W = S ∧ U ⊔ W = Y) fun h ↦ le_sup_right.trans h.2.le
  have h := natCard_inf_eq_sup_eq_top (S := S.submoduleOf Y) (U := U.submoduleOf Y)
    (comap_mono hSU)
  rw [← Nat.card_congr e, h, (submoduleOfEquivOfLe hUY).finrank_eq,
    (submoduleOfEquivOfLe (hSU.trans hUY)).finrank_eq]

end Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]

/-- There are finitely many subspaces of a finite-dimensional space with any given property. -/
private theorem finite_subtype_of_le (Y : Submodule K V) [FiniteDimensional K Y]
    {P : Submodule K V → Prop} (hP : ∀ W, P W → W ≤ Y) : Finite {W // P W} := by
  have : Finite Y := Module.finite_of_finite K
  have : Finite (Submodule K Y) := .of_injective _ SetLike.coe_injective
  have : Finite (Set.Iic Y) := .of_equiv _ Y.mapIic.toEquiv
  exact .of_injective _ (Subtype.impEmbedding P (· ∈ Set.Iic Y) hP).injective

/-- **Subspaces with a given intersection.** For subspaces `S ≤ U ≤ Y` over a finite division ring
with `q` elements, `Y` finite-dimensional, there are `q ^ ((dim U - dim S) d) [dim Y - dim U, d]_q`
subspaces `W` of `Y` of dimension `dim S + d` with `W ⊓ U = S`. -/
theorem natCard_submodule_inf_eq_finrank_eq {S U Y : Submodule K V} [FiniteDimensional K Y]
    (hSU : S ≤ U) (hUY : U ≤ Y) (d : ℕ) :
    Nat.card {W : Submodule K V // W ≤ Y ∧ W ⊓ U = S ∧ finrank K W = finrank K S + d} =
      Nat.card K ^ ((finrank K U - finrank K S) * d) *
        gaussianBinomial (Nat.card K) (finrank K Y - finrank K U) d := by
  have hUfin : FiniteDimensional K U := finiteDimensional_of_le hUY
  -- the sum `Z = U ⊔ W`, of dimension `dim U + d`
  let Sup := {Z : Submodule K V // U ≤ Z ∧ Z ≤ Y ∧ finrank K Z = finrank K U + d}
  have : Finite Sup := finite_subtype_of_le Y fun _ h ↦ h.2.1
  have := Fintype.ofFinite Sup
  have hfin (Z : Sup) : FiniteDimensional K Z.val := finiteDimensional_of_le Z.property.2.1
  have (Z : Sup) : Finite {W : Submodule K V // U ⊓ W = S ∧ U ⊔ W = Z.val} :=
    finite_subtype_of_le Y fun _ h ↦ (le_sup_right.trans h.2.le).trans Z.property.2.1
  have hdim {W : Submodule K V} (hW : W ≤ Y) (hWU : W ⊓ U = S) :
      finrank K ↥(U ⊔ W) + finrank K S = finrank K U + finrank K W := by
    have := finiteDimensional_of_le hW
    rw [← hWU, inf_comm, finrank_sup_add_finrank_inf_eq]
  let e : {W : Submodule K V // W ≤ Y ∧ W ⊓ U = S ∧ finrank K W = finrank K S + d} ≃
      Σ Z : Sup, {W : Submodule K V // U ⊓ W = S ∧ U ⊔ W = Z.val} :=
    { toFun W := ⟨⟨U ⊔ W.val, le_sup_left, sup_le hUY W.property.1, by
          have := hdim W.property.1 W.property.2.1
          have := W.property.2.2
          omega⟩, W.val, by rw [inf_comm, W.property.2.1], rfl⟩
      invFun x := ⟨x.2.val, (le_sup_right.trans x.2.property.2.le).trans x.1.property.2.1,
        by rw [inf_comm, x.2.property.1], by
          have h := hdim ((le_sup_right.trans x.2.property.2.le).trans x.1.property.2.1)
            (by rw [inf_comm, x.2.property.1])
          rw [x.2.property.2, x.1.property.2.2] at h
          omega⟩
      left_inv W := rfl
      right_inv x := Sigma.subtype_ext (Subtype.ext x.2.property.2) rfl }
  have hSup : Nat.card Sup = gaussianBinomial (Nat.card K) (finrank K Y - finrank K U) d := by
    simpa using card_submodule_Icc_finrank_eq_gaussianBinomial hUY (k := finrank K U + d) (by simp)
  rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun Z _ ↦ by
    rw [natCard_inf_eq_sup_eq hSU Z.property.1, Z.property.2.2, Nat.add_sub_cancel_left],
    ← hSup, sum_const, card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

omit [Finite K] in
/-- The jumps of the dimensions along a flag that ends in `⊥` add up to the dimension. -/
private theorem finrank_inf_eq_sum_Ico {F : ℕ → Submodule K V} {N : ℕ} (hN : F N = ⊥)
    {d : ℕ → ℕ} {W : Submodule K V}
    (hW : ∀ j < N, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j) {j : ℕ} (hj : j ≤ N) :
    finrank K ↥(W ⊓ F j) = ∑ i ∈ Ico j N, d i := by
  induction hj using Nat.decreasingInduction with
  | self => rw [hN, inf_bot_eq, finrank_bot, Ico_self, sum_empty]
  | of_succ j hj ih => rw [hW j hj, ih, sum_eq_sum_Ico_succ_bot hj, add_comm]

/-- **Subspaces with given intersections with a flag.** Let `F₀ ≥ F₁ ≥ ⋯ ≥ F_N = 0` be a decreasing
chain of subspaces over a finite division ring with `q` elements, `F₀` finite-dimensional. The
subspaces `W` of `F₀` with `dim (W ∩ Fⱼ) = dim (W ∩ Fⱼ₊₁) + dⱼ` for all `j < N` number
`∏_{j < N} q ^ ((dim Fⱼ₊₁ - ∑_{j < i < N} dᵢ) dⱼ) [dim Fⱼ - dim Fⱼ₊₁, dⱼ]_q`. When the exponent is
truncated, there are no such subspaces and a later factor is `0`. -/
theorem natCard_submodule_finrank_inf_flag {F : ℕ → Submodule K V} (hF : Antitone F)
    [FiniteDimensional K (F 0)] {N : ℕ} (hN : F N = ⊥) (d : ℕ → ℕ) :
    Nat.card {W : Submodule K V // W ≤ F 0 ∧
        ∀ j < N, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j} =
      ∏ j ∈ range N,
        Nat.card K ^ ((finrank K (F (j + 1)) - ∑ i ∈ Ico (j + 1) N, d i) * d j) *
          gaussianBinomial (Nat.card K) (finrank K (F j) - finrank K (F (j + 1))) (d j) := by
  induction N generalizing F d with
  | zero =>
    have : Unique {W : Submodule K V // W ≤ F 0 ∧
        ∀ j < 0, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j} :=
      { default := ⟨⊥, bot_le, by simp⟩
        uniq W := Subtype.ext (le_bot_iff.1 (W.property.1.trans hN.le)) }
    rw [Nat.card_unique, prod_range_zero]
  | succ N ih =>
    have h10 : F 1 ≤ F 0 := hF zero_le_one
    have : FiniteDimensional K (F (0 + 1)) := finiteDimensional_of_le h10
    -- the possible intersections with `F 1`
    let Inf := {S : Submodule K V // S ≤ F (0 + 1) ∧
      ∀ j < N, finrank K ↥(S ⊓ F (j + 1)) = finrank K ↥(S ⊓ F (j + 1 + 1)) + d (j + 1)}
    have : Finite Inf := finite_subtype_of_le (F 0) fun _ h ↦ h.1.trans h10
    have := Fintype.ofFinite Inf
    have (S : Inf) : Finite {W : Submodule K V //
        W ≤ F 0 ∧ W ⊓ F 1 = S.val ∧ finrank K W = finrank K S.val + d 0} :=
      finite_subtype_of_le (F 0) fun _ h ↦ h.1
    have hinf (W : Submodule K V) (j : ℕ) : W ⊓ F 1 ⊓ F (j + 1) = W ⊓ F (j + 1) := by
      rw [inf_assoc, inf_eq_right.2 (hF (Nat.le_add_left 1 j))]
    let e : {W : Submodule K V // W ≤ F 0 ∧
          ∀ j < N + 1, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j} ≃
        Σ S : Inf, {W : Submodule K V //
          W ≤ F 0 ∧ W ⊓ F 1 = S.val ∧ finrank K W = finrank K S.val + d 0} :=
      { toFun W := ⟨⟨W.val ⊓ F 1, inf_le_right, fun j hj ↦ by
            rw [hinf, hinf]
            exact W.property.2 (j + 1) (by omega)⟩, W.val, W.property.1, rfl, by
              have := W.property.2 0 N.succ_pos
              rwa [inf_eq_left.2 W.property.1] at this⟩
        invFun x := ⟨x.2.val, x.2.property.1, fun j hj ↦ by
          cases j with
          | zero => rw [inf_eq_left.2 x.2.property.1, x.2.property.2.1, x.2.property.2.2]
          | succ j =>
            have := x.1.property.2 j (by omega)
            rwa [← x.2.property.2.1, hinf, hinf] at this⟩
        left_inv W := rfl
        right_inv x := Sigma.subtype_ext (Subtype.ext x.2.property.2.1) rfl }
    have hdim (S : Inf) : finrank K S.val = ∑ i ∈ Ico (0 + 1) (N + 1), d i := by
      have := finrank_inf_eq_sum_Ico (F := fun j ↦ F (j + 1)) hN S.property.2 N.zero_le
      rw [inf_eq_left.2 S.property.1] at this
      rw [this, sum_Ico_add']
    rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun S _ ↦ by
      rw [natCard_submodule_inf_eq_finrank_eq S.property.1 h10, hdim], sum_const, card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul,
      ih (F := fun j ↦ F (j + 1)) (fun _ _ h ↦ hF (by omega)) hN fun j ↦ d (j + 1),
      prod_range_succ']
    simp only [sum_Ico_add' d]

end TauCeti
