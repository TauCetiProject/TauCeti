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
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearIndependent.Card
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import TauCeti.LinearAlgebra.Submodule.Basic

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

For subspaces `S ≤ U ≤ Y` with `Y` finite-dimensional, the relative complements of `U` in the
interval `[S, Y]` are the complements of `U / S` in `Y / S`. The subspaces `W ≤ Y` with `W ∩ U = S`
and `dim W = dim S + d` are the relative complements of `U` in the intervals `[S, Z]`, for `Z`
between `U` and `Y` of dimension `dim U + d`, so they number
`q ^ ((dim U - dim S) d) · [dim Y - dim U, d]_q`.

## Main results

* `TauCeti.natCard_linearIndependent_and_span`: the number of linearly independent `k`-tuples whose
  span satisfies a given condition, in terms of the number of `k`-dimensional subspaces satisfying
  it.
* `TauCeti.card_submodule_finrank_eq_gaussianBinomial`: the number of `k`-dimensional subspaces
  of `V` is `[finrank K V k]_q`.
* `TauCeti.sum_submodule_apply_finrank`: a sum over all subspaces of a function of the dimension,
  grouped by dimension, with a form for values in a semiring in
  `TauCeti.sum_submodule_apply_finrank_eq_sum_mul`.
* `TauCeti.card_submodule_le_finrank_eq_gaussianBinomial`: the number of subspaces of dimension
  `dim U + k` containing a subspace `U` is `[dim V - dim U, k]_q`.
* `TauCeti.card_submodule_Icc_finrank_eq_gaussianBinomial`: the number of `k`-dimensional
  subspaces between `W` and `U` is `[dim U - dim W, k - dim W]_q`.
* `TauCeti.card_submodule_le_finrank_quotient_eq_gaussianBinomial`: the number of subspaces of
  codimension `k` containing a subspace `U` is `[dim V - dim U, k]_q`.
* `Submodule.natCard_isCompl`: a subspace `p` of `E` has `q ^ (dim p (dim E - dim p))`
  complements.
* `Submodule.natCard_inf_eq_sup_eq`: the relative complements of `U` in the interval `[S, Y]`.
* `TauCeti.natCard_submodule_inf_eq_finrank_eq`: the subspaces of `Y` of given dimension with given
  intersection with `U`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 1.7.2.
-/

public section

open Finset Module Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- **Counting subspaces by their frames.** For a finite vector space `V` over a division
ring with `q` elements and a predicate `P` on subspaces, the linearly independent `k`-tuples whose
span satisfies `P` number `∏_{i < k} (q ^ k - q ^ i)` times the `k`-dimensional subspaces
satisfying `P`: each such subspace is spanned by as many tuples as there are independent
`k`-tuples in a `k`-dimensional space. -/
theorem natCard_linearIndependent_and_span {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Finite V] (k : ℕ) (P : Submodule K V → Prop) :
    Nat.card {s : Fin k → V // LinearIndependent K s ∧ P (span K (Set.range s))} =
      Nat.card {W : Submodule K V // finrank K W = k ∧ P W} *
        ∏ i : Fin k, (Nat.card K ^ k - Nat.card K ^ i.val) := by
  classical
  have := Fintype.ofFinite {W : Submodule K V // finrank K W = k ∧ P W}
  let span' : {s : Fin k → V // LinearIndependent K s ∧ P (span K (Set.range s))} →
      {W : Submodule K V // finrank K W = k ∧ P W} := fun s ↦
    ⟨span K (Set.range s.val), by rw [finrank_span_eq_card s.property.1, Fintype.card_fin],
      s.property.2⟩
  have hfiber (W) : Nat.card {s // span' s = W} =
      ∏ i : Fin k, (Nat.card K ^ k - Nat.card K ^ i.val) := by
    have e : {s // span' s = W} ≃
        {s : {s : Fin k → V // LinearIndependent K s} // span K (Set.range s.val) = W.val} :=
      { toFun s := ⟨⟨s.val.val, s.val.property.1⟩, congrArg Subtype.val s.property⟩
        invFun s := ⟨⟨s.val.val, s.val.property, by rw [s.property]; exact W.property.2⟩,
          Subtype.ext s.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Nat.card_congr (e.trans (W.val.linearIndependentSpanEqEquiv
        (W.property.1.trans (Fintype.card_fin k).symm))),
      natCard_linearIndependent, W.property.1, Nat.card_fin]
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv span').symm, Nat.card_sigma,
    sum_congr rfl fun W _ ↦ hfiber W]
  simp [Nat.card_eq_fintype_card]

/-- **The number of `k`-dimensional subspaces** of a finite vector space `V` over a finite
division ring `K` with `q` elements is the Gaussian binomial coefficient `[finrank K V k]_q`. -/
theorem card_submodule_finrank_eq_gaussianBinomial (k : ℕ) :
    Nat.card {W : Submodule K V // finrank K W = k} =
      gaussianBinomial (Fintype.card K) (finrank K V) k := by
  have hcount := natCard_linearIndependent_and_span (K := K) (V := V) k fun _ ↦ True
  simp only [and_true] at hcount
  rw [natCard_linearIndependent, Nat.card_fin, Nat.card_eq_fintype_card (α := K)] at hcount
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  refine Nat.eq_of_mul_eq_mul_right
    (prod_pos fun i _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq i.isLt)) (hcount.symm.trans ?_)
  -- Compare with the product formula for the Gaussian coefficient in `ℤ`.
  have key := gaussianBinomial_mul_prod_pow_sub_pow (Fintype.card K : ℤ) (finrank K V) k
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range] at key
  have hG : ((gaussianBinomial (Fintype.card K) (finrank K V) k : ℕ) : ℤ) =
      gaussianBinomial (Fintype.card K : ℤ) (finrank K V) k :=
    map_gaussianBinomial (Nat.castRingHom ℤ) (Fintype.card K) (finrank K V) k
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

omit [Fintype K] [Finite V] in
/-- **The number of subspaces of a given codimension containing a fixed subspace.** There are
`[dim V - dim U, k]_q` subspaces of codimension `k` that contain `U`. For `k > dim V - dim U` both
sides are zero. -/
theorem card_submodule_le_finrank_quotient_eq_gaussianBinomial [Finite K] [FiniteDimensional K V]
    (U : Submodule K V) (k : ℕ) :
    Nat.card {W : Submodule K V // U ≤ W ∧ finrank K (V ⧸ W) = k} =
      gaussianBinomial (Nat.card K) (finrank K V - finrank K U) k := by
  have := Fintype.ofFinite K
  have : Finite V := Module.finite_of_finite K
  have hU := U.finrank_le
  rcases le_or_gt k (finrank K V - finrank K U) with hk | hk
  · rw [← gaussianBinomial_symm _ hk, Nat.card_eq_fintype_card (α := K),
      ← card_submodule_le_finrank_eq_gaussianBinomial U]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun W ↦ and_congr_right fun _ ↦ ?_)
    have := W.finrank_quotient_add_finrank
    omega
  · rw [gaussianBinomial_eq_zero_of_lt _ hk, Nat.card_eq_zero]
    refine .inl ⟨fun W ↦ ?_⟩
    have := W.val.finrank_quotient_add_finrank
    have := Submodule.finrank_mono W.property.1
    have := W.property.2
    omega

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

omit [FiniteDimensional K E] in
/-- **The number of relative complements.** For subspaces `S ≤ U ≤ Y` over a division ring with
`q` elements, `Y` finite-dimensional, there are `q ^ ((dim U - dim S) (dim Y - dim U))` subspaces
`W` with `U ⊓ W = S` and `U ⊔ W = Y`. Over an infinite division ring `Nat.card K = 0`, and both
sides vanish unless `U` is `S` or `Y`. -/
theorem natCard_inf_eq_sup_eq {S U Y : Submodule K E} [FiniteDimensional K Y] (hSU : S ≤ U)
    (hUY : U ≤ Y) :
    Nat.card {W : Submodule K E // U ⊓ W = S ∧ U ⊔ W = Y} =
      Nat.card K ^ ((finrank K U - finrank K S) * (finrank K Y - finrank K U)) := by
  have hSY := hSU.trans hUY
  have : Fact (S ≤ Y) := ⟨hSY⟩
  -- the interval `[S, Y]` is the lattice of subspaces of `Y ⧸ S`
  let e := iccOrderIsoQuotientOfMapEq (S.submoduleOf Y)
    (by rw [map_subtype_submoduleOf, inf_eq_left.2 hSY])
  let u : Set.Icc S Y := ⟨U, hSU, hUY⟩
  let f : {W : Submodule K E // U ⊓ W = S ∧ U ⊔ W = Y} ≃ {Q // IsCompl (e u) Q} :=
    (Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ Set.Icc S Y))
      (q := fun W ↦ U ⊓ W = S ∧ U ⊔ W = Y)
      fun h ↦ ⟨h.1.ge.trans inf_le_right, le_sup_right.trans h.2.le⟩).symm.trans <|
    e.toEquiv.subtypeEquiv fun W ↦ (Set.Icc.isCompl_iff (x := u) (y := W)).symm.trans e.isCompl_iff
  have hu : (e u).comap (S.submoduleOf Y).mkQ = U.submoduleOf Y := by
    ext x
    exact mk_mem_iccOrderIsoQuotientOfMapEq_iff _ _ u x
  have hfin := LinearMap.finrank_comap_of_surjective (S.submoduleOf Y).mkQ_surjective (e u)
  rw [hu, ker_mkQ, (submoduleOfEquivOfLe hUY).finrank_eq,
    (submoduleOfEquivOfLe hSY).finrank_eq] at hfin
  have hquot := (S.submoduleOf Y).finrank_quotient_add_finrank
  rw [(submoduleOfEquivOfLe hSY).finrank_eq] at hquot
  rw [Nat.card_congr f, natCard_isCompl, hfin, ← hquot, Nat.add_sub_cancel, Nat.add_sub_add_right]

end Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]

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

end TauCeti
