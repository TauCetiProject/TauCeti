/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import TauCeti.LinearAlgebra.Submodule.Basic
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# The number of subspaces of a given dimension, and of complements, over a finite field

For a finite division ring `K` with `q` elements and a finite `K`-vector space `V` of dimension
`n`, the number of `k`-dimensional subspaces of `V` is the Gaussian binomial coefficient
`[n k]_q`, evaluated at the integer `q` (not at its image in `K`). For `k > n` both sides are `0`.

The linearly independent `k`-tuples of `V` are counted by `card_linearIndependent`; sending a
tuple to its span partitions them according to the `k`-dimensional subspace they span, and the
tuples spanning a given subspace `W` are exactly the linearly independent `k`-tuples of `W`
(`Submodule.linearIndependentSpanEqEquiv`). The count follows from the product formula
`TauCeti.gaussianBinomial_mul_prod_pow_sub_pow`.

A `k`-dimensional subspace `p` of an `n`-dimensional vector space over a division ring with `q`
elements has `q ^ (k (n - k))` complements. The complements correspond to the projections onto `p`
(`Submodule.isComplEquivProj`), and these correspond to the linear maps to `p` from a fixed
complement of `p`, which has dimension `n - k`.

Combining the two counts gives the number of subspaces in a prescribed position with respect to a
fixed subspace `U`. The `d`-dimensional subspaces meeting `U` trivially are the complements of `U`
inside the `(dim U + d)`-dimensional subspaces containing `U`, so there are
`q ^ (dim U d) [dim V - dim U, d]_q` of them. Passing to the quotient by `R' ≤ U`, the subspaces
`R` with `R ⊓ U = R'` and `dim R = dim R' + d` number
`q ^ ((dim U - dim R') d) [dim V - dim U, d]_q`.
Iterating along a descending chain `F 0 ≥ F 1 ≥ ⋯` counts the subspaces of `F 0` with prescribed
dimensions `r i` of their intersections with every `F i`: intersecting with `F 1` maps them onto
the subspaces of `F 1` with the shifted conditions, and the fibres have the size just described.
Applied to the socle of a finite abelian `p`-group with the flag of its intersections with the
subgroups `p^j G`, it counts the elementary abelian subgroups with a prescribed quotient type.

## Main results

* `TauCeti.card_submodule_finrank_eq_gaussianBinomial`: the number of `k`-dimensional subspaces
  of `V` is `[finrank K V k]_q`.
* `TauCeti.sum_submodule_apply_finrank`: a sum over all subspaces of a function of the dimension,
  grouped by dimension, with a form for values in a semiring in
  `TauCeti.sum_submodule_apply_finrank_eq_sum_mul`.
* `TauCeti.card_submodule_le_finrank_eq_gaussianBinomial`: the number of subspaces of dimension
  `dim U + k` containing a subspace `U` is `[dim V - dim U, k]_q`.
* `TauCeti.card_submodule_Icc_finrank_eq_gaussianBinomial`: the number of `k`-dimensional
  subspaces between `W` and `U` is `[dim U - dim W, k - dim W]_q`.
* `Submodule.natCard_isCompl`: a subspace `p` of `E` has `q ^ (dim p (dim E - dim p))`
  complements.
* `TauCeti.card_submodule_disjoint_finrank_eq_pow_mul_gaussianBinomial`: the number of
  `d`-dimensional subspaces meeting `U` trivially is `q ^ (dim U d) [dim V - dim U, d]_q`.
* `TauCeti.card_submodule_le_inf_eq_finrank_eq_pow_mul_gaussianBinomial`: the number of subspaces
  `R ≤ W` with `R ⊓ U = R'` and `dim R = dim R' + d`, for `R' ≤ U ≤ W`.
* `TauCeti.card_submodule_finrank_inf_eq_prod`: the number of subspaces of `F 0` with prescribed
  dimensions of their intersections with the members of a descending chain `F`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 1.7.2.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.4, for the count along
  a flag.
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

/-- **Summation over subspaces by dimension.** For a vector space `V` of dimension `n` with finitely
many subspaces over a division ring `K`, and `q = Nat.card K`, summing `g (dim W)` over the
subspaces `W` of `V` gives `∑_{k ≤ n} [n k]_q • g k`. If `K` is infinite, then `q = 0` and
`n ≤ 1`. -/
theorem sum_submodule_apply_finrank {K V M : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommMonoid M] [Fintype (Submodule K V)] (g : ℕ → M) :
    ∑ W : Submodule K V, g (finrank K W) =
      ∑ k ∈ range (finrank K V + 1), gaussianBinomial (Nat.card K) (finrank K V) k • g k := by
  classical
  rcases finite_or_infinite K with _ | _
  · have := Fintype.ofFinite K
    have : Finite V := finite_of_finite_submodule (K := K)
    rw [← sum_fiberwise_of_maps_to' (t := range (finrank K V + 1))
      (g := fun W : Submodule K V ↦ finrank K W) fun W _ ↦ mem_range_succ_iff.2 W.finrank_le]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_const, Nat.card_eq_fintype_card, ← card_submodule_finrank_eq_gaussianBinomial,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · -- `V` is spanned by one vector `v`, so its subspaces are `⊥` and `⊤`.
    obtain ⟨v, hv⟩ := exists_span_singleton_eq_top_of_finite_submodule K V
    rcases eq_or_ne v 0 with rfl | hv0
    · have : Subsingleton (Submodule K V) :=
        subsingleton_of_bot_eq_top (by rw [← hv, span_zero_singleton])
      have : Subsingleton V := (subsingleton_iff K).1 this
      rw [Fintype.sum_subsingleton _ ⊥]
      simp [finrank_zero_of_subsingleton (R := K) (M := V)]
    · have h1 : finrank K V = 1 := (finrank_eq_one_iff_of_ne_zero v hv0).2 hv
      have : IsSimpleOrder (Submodule K V) := is_simple_module_of_finrank_eq_one (K := K) h1
      rw [Fintype.sum_eq_add ⊥ ⊤ bot_ne_top fun U hU ↦
        ((eq_bot_or_eq_top U).elim hU.1 hU.2).elim]
      simp [h1, sum_range_succ]

/-- `TauCeti.sum_submodule_apply_finrank` for a function `g` with values in a semiring `R`, where
the Gaussian binomial coefficients can be evaluated in `R`:
`∑_W g (dim W) = ∑_{k ≤ n} [n k]_q * g k`. -/
theorem sum_submodule_apply_finrank_eq_sum_mul {K V R : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Semiring R] [Fintype (Submodule K V)] (g : ℕ → R) :
    ∑ W : Submodule K V, g (finrank K W) =
      ∑ k ∈ range (finrank K V + 1), gaussianBinomial (Nat.card K : R) (finrank K V) k * g k := by
  rw [sum_submodule_apply_finrank]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := map_gaussianBinomial (Nat.castRingHom R) (Nat.card K) (finrank K V) k
  simp only [eq_natCast] at h
  rw [nsmul_eq_mul, h]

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
    ((comapMkQRelIso U).toEquiv.subtypeEquiv
      (p := fun W' : Submodule K (V ⧸ U) ↦ finrank K W' = k)
      (q := fun W : Set.Ici U ↦ finrank K W.val = finrank K U + k) fun W' ↦ by
        -- `comapMkQRelIso U W'` is `W'.comap U.mkQ`
        change _ ↔ finrank K (W'.comap U.mkQ) = _
        rw [hcomap]
        omega).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (U ≤ ·) fun W ↦ finrank K W = finrank K U + k)
  have : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  rw [← Nat.card_congr e, card_submodule_finrank_eq_gaussianBinomial,
    ← finrank_quotient_add_finrank U, Nat.add_sub_cancel]

omit [Fintype K] [Finite V] in
/-- **The number of subspaces of a given dimension in an interval.** Between subspaces `W ≤ U` there
are `[dim U - dim W, k - dim W]_q` subspaces of dimension `k ≥ dim W`. -/
theorem card_submodule_Icc_finrank_eq_gaussianBinomial [Finite K]
    {W U : Submodule K V} [FiniteDimensional K U] (hWU : W ≤ U) {k : ℕ} (hk : finrank K W ≤ k) :
    Nat.card {Y : Submodule K V // W ≤ Y ∧ Y ≤ U ∧ finrank K Y = k} =
      gaussianBinomial (Nat.card K) (finrank K U - finrank K W) (k - finrank K W) := by
  have := Fintype.ofFinite K
  have : Finite U := Module.finite_of_finite K
  -- the subspaces of `V` contained in `U` are the subspaces of `U`
  let e : {Y : Submodule K U // W.submoduleOf U ≤ Y ∧
        finrank K Y = finrank K (W.submoduleOf U) + (k - finrank K W)} ≃
      {Y : Submodule K V // W ≤ Y ∧ Y ≤ U ∧ finrank K Y = k} :=
    (U.mapIic.toEquiv.subtypeEquiv
      (q := fun Y : Set.Iic U ↦ W ≤ Y.val ∧ finrank K Y.val = k) fun Y ↦ by
        rw [OrderIso.coe_toEquiv, coe_mapIic_apply, finrank_map_subtype_eq,
          (submoduleOfEquivOfLe hWU).finrank_eq, Nat.add_sub_cancel' hk, submoduleOf,
          ← map_le_map_iff_of_injective U.injective_subtype, map_comap_subtype,
          inf_eq_right.2 hWU]).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ U) fun Y ↦ W ≤ Y ∧ finrank K Y = k).trans <|
      Equiv.subtypeEquivRight fun _ ↦ and_left_comm
  rw [← Nat.card_congr e, card_submodule_le_finrank_eq_gaussianBinomial, Nat.card_eq_fintype_card,
    (submoduleOfEquivOfLe hWU).finrank_eq]

end TauCeti

namespace Submodule

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- **The number of complements of a subspace.** Over a division ring with `q` elements, a subspace
`p` of a finite-dimensional space `E` has `q ^ (dim p (dim E - dim p))` complements. Over an
infinite division ring `Nat.card K = 0`, and both sides vanish unless `p` is `⊥` or `⊤`. -/
theorem natCard_isCompl (p : Submodule K E) :
    Nat.card {q : Submodule K E // IsCompl p q} =
      Nat.card K ^ (finrank K p * (finrank K E - finrank K p)) := by
  obtain ⟨q₀, hq₀⟩ := p.exists_isCompl
  -- a projection onto `p` is determined by its restriction to `q₀`, which is arbitrary
  let e : {f : E →ₗ[K] p // ∀ x : p, f x = x} ≃ (q₀ →ₗ[K] p) :=
    { toFun f := f.val.domRestrict q₀
      invFun g := ⟨LinearMap.ofIsCompl hq₀ .id g, fun x ↦ by simp⟩
      left_inv f := Subtype.ext (LinearMap.ofIsCompl_eq hq₀ (by simp [f.property]) (by simp))
      right_inv g := by ext; simp }
  have hcard : Nat.card (q₀ →ₗ[K] p) = Nat.card K ^ (finrank K p * finrank K q₀) := by
    rw [Nat.card_congr ((finBasis K q₀).constr ℕ).symm.toEquiv, Nat.card_fun, Nat.card_fin,
      Module.natCard_eq_pow_finrank (K := K), pow_mul]
  rw [Nat.card_congr (p.isComplEquivProj.trans e), hcard, ← finrank_add_eq_of_isCompl hq₀,
    Nat.add_sub_cancel_left]

end Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- **The number of subspaces meeting a subspace trivially.** Over a finite division ring with `q`
elements, the `d`-dimensional subspaces `X` of `V` with `U ⊓ X = ⊥` number
`q ^ (dim U d) [dim V - dim U, d]_q`. -/
theorem card_submodule_disjoint_finrank_eq_pow_mul_gaussianBinomial (U : Submodule K V) (d : ℕ) :
    Nat.card {X : Submodule K V // Disjoint U X ∧ finrank K X = d} =
      Fintype.card K ^ (finrank K U * d) *
        gaussianBinomial (Fintype.card K) (finrank K V - finrank K U) d := by
  classical
  let T := {Y : Submodule K V // U ≤ Y ∧ finrank K Y = finrank K U + d}
  let φ : {X : Submodule K V // Disjoint U X ∧ finrank K X = d} → T := fun X ↦
    ⟨U ⊔ X.val, le_sup_left, by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U X.val
      rwa [disjoint_iff.mp X.property.1, finrank_bot, add_zero, X.property.2] at h⟩
  -- the subspaces over `Y` are the complements of `U` inside `Y`
  have hfiber (Y : T) : Nat.card {X // φ X = Y} = Fintype.card K ^ (finrank K U * d) := by
    let e : {X' : Submodule K Y.val // IsCompl (U.comap Y.val.subtype) X'} ≃ {X // φ X = Y} :=
      (Y.val.mapIic.toEquiv.subtypeEquiv
        (q := fun Z : Set.Iic Y.val ↦ Disjoint U Z.val ∧ U ⊔ Z.val = Y.val) fun X' ↦ by
          rw [OrderIso.coe_toEquiv, coe_mapIic_apply]
          conv_lhs => rw [← comap_map_eq_of_injective Y.val.injective_subtype X']
          rw [isCompl_comap_subtype_iff, inf_eq_right.mpr Y.property.1,
            inf_eq_right.mpr (map_subtype_le Y.val X')]
          exact ⟨fun h ↦ ⟨h.1, le_antisymm (sup_le Y.property.1 (map_subtype_le Y.val X')) h.2⟩,
            fun h ↦ ⟨h.1, h.2.ge⟩⟩).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ Y.val)
        fun Z ↦ Disjoint U Z ∧ U ⊔ Z = Y.val).trans <|
      (Equiv.subtypeEquivRight fun Z ↦ ⟨fun h ↦ ⟨⟨h.2.1, by
          have hs := Submodule.finrank_sup_add_finrank_inf_eq U Z
          rw [disjoint_iff.mp h.2.1, finrank_bot, add_zero, h.2.2, Y.property.2] at hs
          omega⟩, h.2.2⟩,
        fun h ↦ ⟨h.2 ▸ le_sup_right, h.1.1, h.2⟩⟩).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun X ↦ Disjoint U X ∧ finrank K X = d)
        fun X ↦ U ⊔ X = Y.val).symm.trans <|
      Equiv.subtypeEquivRight fun X ↦ by rw [Subtype.ext_iff]
    have hUY : finrank K (U.comap Y.val.subtype) = finrank K U :=
      (submoduleOfEquivOfLe Y.property.1).finrank_eq
    rw [← Nat.card_congr e, natCard_isCompl, hUY, Nat.card_eq_fintype_card, Y.property.2,
      Nat.add_sub_cancel_left]
  have := Fintype.ofFinite T
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv φ).symm, Nat.card_sigma,
    Finset.sum_congr rfl fun Y _ ↦ hfiber Y, sum_const, card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, card_submodule_le_finrank_eq_gaussianBinomial, mul_comm]

/-- The case `W = ⊤` of `TauCeti.card_submodule_le_inf_eq_finrank_eq_pow_mul_gaussianBinomial`,
by passing to the quotient by `R'`. -/
private theorem card_submodule_inf_eq_finrank_eq_pow_mul_gaussianBinomial {U R' : Submodule K V}
    (hR' : R' ≤ U) (d : ℕ) :
    Nat.card {R : Submodule K V // R ⊓ U = R' ∧ finrank K R = finrank K R' + d} =
      Fintype.card K ^ ((finrank K U - finrank K R') * d) *
        gaussianBinomial (Fintype.card K) (finrank K V - finrank K U) d := by
  -- `dim (X.comap R'.mkQ) = dim X + dim R'` for every subspace `X` of `V ⧸ R'`
  have hcomap (X : Submodule K (V ⧸ R')) :
      finrank K (X.comap R'.mkQ) = finrank K X + finrank K R' := by
    rw [LinearMap.finrank_comap_of_surjective R'.mkQ_surjective, ker_mkQ]
  have hU : (U.map R'.mkQ).comap R'.mkQ = U := by
    rw [comap_map_mkQ, sup_eq_right.mpr hR']
  have hdimU : finrank K (U.map R'.mkQ) + finrank K R' = finrank K U := by
    rw [← hcomap, hU]
  have hdimV : finrank K (V ⧸ R') + finrank K R' = finrank K V :=
    finrank_quotient_add_finrank R'
  have := Submodule.finrank_mono hR'
  have hUV : finrank K U ≤ finrank K V := U.finrank_le
  -- `R ↦ R ⧸ R'` identifies the subspaces counted with those of `V ⧸ R'` meeting `U ⧸ R'` trivially
  let e : {X : Submodule K (V ⧸ R') // Disjoint (U.map R'.mkQ) X ∧ finrank K X = d} ≃
      {R : Submodule K V // R ⊓ U = R' ∧ finrank K R = finrank K R' + d} :=
    ((comapMkQRelIso R').toEquiv.subtypeEquiv
      (q := fun R : Set.Ici R' ↦ R.val ⊓ U = R' ∧ finrank K R.val = finrank K R' + d) fun X ↦ by
        -- `comapMkQRelIso R' X` is `X.comap R'.mkQ`
        change _ ↔ X.comap R'.mkQ ⊓ U = R' ∧ finrank K (X.comap R'.mkQ) = _
        rw [hcomap, disjoint_iff, ← (comap_injective_of_surjective R'.mkQ_surjective).eq_iff,
          comap_inf, hU, comap_bot, ker_mkQ]
        exact and_congr (by rw [inf_comm]) (by omega)).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter (R' ≤ ·)
      fun R ↦ R ⊓ U = R' ∧ finrank K R = finrank K R' + d).trans <|
    Equiv.subtypeEquivRight fun R ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.1 ▸ inf_le_left, h⟩⟩
  have : Finite (V ⧸ R') := Finite.of_surjective _ R'.mkQ_surjective
  have h1 : finrank K (U.map R'.mkQ) = finrank K U - finrank K R' := by omega
  have h2 : finrank K (V ⧸ R') - (finrank K U - finrank K R') = finrank K V - finrank K U := by
    omega
  rw [← Nat.card_congr e, card_submodule_disjoint_finrank_eq_pow_mul_gaussianBinomial, h1, h2]

/-- **The number of subspaces with a prescribed intersection.** For subspaces `R' ≤ U ≤ W` of a
vector space over a finite division ring with `q` elements, the subspaces `R ≤ W` with
`R ⊓ U = R'` and `dim R = dim R' + d` number `q ^ ((dim U - dim R') d) [dim W - dim U, d]_q`. -/
theorem card_submodule_le_inf_eq_finrank_eq_pow_mul_gaussianBinomial {W U R' : Submodule K V}
    (hR' : R' ≤ U) (hU : U ≤ W) (d : ℕ) :
    Nat.card {R : Submodule K V // R ≤ W ∧ R ⊓ U = R' ∧ finrank K R = finrank K R' + d} =
      Fintype.card K ^ ((finrank K U - finrank K R') * d) *
        gaussianBinomial (Fintype.card K) (finrank K W - finrank K U) d := by
  have hR'W := hR'.trans hU
  -- the subspaces of `V` contained in `W` are the subspaces of `W`
  let e : {Y : Submodule K W // Y ⊓ U.submoduleOf W = R'.submoduleOf W ∧
        finrank K Y = finrank K (R'.submoduleOf W) + d} ≃
      {R : Submodule K V // R ≤ W ∧ R ⊓ U = R' ∧ finrank K R = finrank K R' + d} :=
    (W.mapIic.toEquiv.subtypeEquiv
      (q := fun Y : Set.Iic W ↦ Y.val ⊓ U = R' ∧ finrank K Y.val = finrank K R' + d) fun Y ↦ by
        rw [OrderIso.coe_toEquiv, coe_mapIic_apply, finrank_map_subtype_eq,
          (submoduleOfEquivOfLe hR'W).finrank_eq,
          ← (map_injective_of_injective W.injective_subtype).eq_iff,
          map_inf _ W.injective_subtype, submoduleOf, submoduleOf, map_comap_subtype,
          map_comap_subtype, inf_eq_right.mpr hU, inf_eq_right.mpr hR'W]).trans <|
    Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ W)
      fun R ↦ R ⊓ U = R' ∧ finrank K R = finrank K R' + d
  have : Finite W := Module.finite_of_finite K
  rw [← Nat.card_congr e, card_submodule_inf_eq_finrank_eq_pow_mul_gaussianBinomial
    (U := U.submoduleOf W) (R' := R'.submoduleOf W) (comap_mono hR') d,
    (submoduleOfEquivOfLe hU).finrank_eq, (submoduleOfEquivOfLe hR'W).finrank_eq]

/-- **The number of subspaces in a prescribed position with respect to a descending chain.** Let
`F 0 ≥ F 1 ≥ ⋯` be subspaces of a vector space over a finite division ring with `q` elements, and
let `r 0 ≥ r 1 ≥ ⋯` with `r s = 0`. The subspaces `W ≤ F 0` with `dim (W ⊓ F i) = r i` for every
`i` number
`∏_{i < s} q ^ ((dim F (i+1) - r (i+1)) (r i - r (i+1))) [dim F i - dim F (i+1), r i - r (i+1)]_q`.
-/
theorem card_submodule_finrank_inf_eq_prod {F : ℕ → Submodule K V} (hF : Antitone F)
    {r : ℕ → ℕ} (hr : Antitone r) {s : ℕ} (hs : r s = 0) :
    Nat.card {W : Submodule K V // W ≤ F 0 ∧ ∀ i, finrank K ↥(W ⊓ F i) = r i} =
      ∏ i ∈ range s, Fintype.card K ^ ((finrank K (F (i + 1)) - r (i + 1)) * (r i - r (i + 1))) *
        gaussianBinomial (Fintype.card K) (finrank K (F i) - finrank K (F (i + 1)))
          (r i - r (i + 1)) := by
  classical
  induction s generalizing F r with
  | zero =>
    -- only the zero subspace has all intersection dimensions zero
    have hr0 (i : ℕ) : r i = 0 := Nat.eq_zero_of_le_zero (hs ▸ hr (Nat.zero_le i))
    rw [prod_range_zero, Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊥, bot_le, fun i ↦ by simp [hr0]⟩, fun W ↦ Subtype.ext ?_⟩
    have h := W.property.2 0
    rwa [inf_eq_left.mpr W.property.1, hr0, Submodule.finrank_eq_zero] at h
  | succ s ih =>
    -- intersecting with `F 1` maps onto the subspaces counted for the shifted chain
    let S' := {R : Submodule K V // R ≤ F 1 ∧ ∀ i, finrank K ↥(R ⊓ F (i + 1)) = r (i + 1)}
    have hS' := ih (F := fun i ↦ F (i + 1)) (r := fun i ↦ r (i + 1))
      (fun i j h ↦ hF (Nat.succ_le_succ h)) (fun i j h ↦ hr (Nat.succ_le_succ h)) hs
    have hF1 (i : ℕ) : F (i + 1) ≤ F 1 := hF (Nat.succ_le_succ (Nat.zero_le i))
    let φ : {W : Submodule K V // W ≤ F 0 ∧ ∀ i, finrank K ↥(W ⊓ F i) = r i} → S' :=
      fun W ↦ ⟨W.val ⊓ F 1, inf_le_right, fun i ↦ by
        rw [inf_assoc, inf_eq_right.mpr (hF1 i)]
        exact W.property.2 (i + 1)⟩
    have hfiber (R : S') : Nat.card {W // φ W = R} =
        Fintype.card K ^ ((finrank K (F 1) - r 1) * (r 0 - r 1)) *
          gaussianBinomial (Fintype.card K) (finrank K (F 0) - finrank K (F 1)) (r 0 - r 1) := by
      have hR : finrank K R.val = r 1 := by
        have h := R.property.2 0
        rwa [inf_eq_left.mpr R.property.1] at h
      have hr10 : r 1 ≤ r 0 := hr (Nat.zero_le 1)
      let e : {W // φ W = R} ≃ {W : Submodule K V // W ≤ F 0 ∧ W ⊓ F 1 = R.val ∧
          finrank K W = finrank K R.val + (r 0 - r 1)} :=
        (Equiv.subtypeEquivRight fun W ↦ Subtype.ext_iff).trans <|
        (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun W : Submodule K V ↦ W ≤ F 0 ∧ ∀ i, finrank K ↥(W ⊓ F i) = r i)
          (fun W ↦ W ⊓ F 1 = R.val)).trans <|
        Equiv.subtypeEquivRight fun W ↦ by
          refine ⟨fun h ↦ ⟨h.1.1, h.2, ?_⟩, fun h ↦ ⟨⟨h.1, fun i ↦ ?_⟩, h.2.1⟩⟩
          · have h0 := h.1.2 0
            rw [inf_eq_left.mpr h.1.1] at h0
            omega
          · cases i with
            | zero => rw [inf_eq_left.mpr h.1, h.2.2]; omega
            | succ i =>
              rw [← inf_eq_right.mpr (hF1 i), ← inf_assoc, h.2.1]
              exact R.property.2 i
      rw [Nat.card_congr e, card_submodule_le_inf_eq_finrank_eq_pow_mul_gaussianBinomial
        R.property.1 (hF (Nat.zero_le 1)), hR]
    have := Fintype.ofFinite S'
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv φ).symm, Nat.card_sigma,
      Finset.sum_congr rfl fun R _ ↦ hfiber R, sum_const, card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, hS', prod_range_succ' _ s]

end TauCeti
