/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
public import TauCeti.FieldTheory.FunctionField.Place.WeilReciprocity
public import TauCeti.FieldTheory.RatFunc.Units

/-!
# Weil reciprocity for the tame symbol on the projective line

For nonzero rational functions `f, g ∈ k(x)` over an arbitrary field `k`, **Weil reciprocity** is
the identity

`∏_P N_{k(P)/k} (tameValue P f g) = 1`,

the product running over all places `P` of `k(x) / k`: the finite places `P_q` of the monic
irreducible polynomials `q` and the place at infinity. This is the degree-two case of Weil
reciprocity on `ℙ¹` (Weibel, *K-book*, III.6.5.3).

The product is bimultiplicative in `f` and `g`
(`TauCeti.Place.finprod_normUnits_tameValue_mul_left`), so it suffices to check the identity on
generators of `k(x)ˣ`: the nonzero constants and the monic irreducible polynomials
(`TauCeti.RatFunc.closure_range_unitsMap_union_monic_irreducible_eq_top`). Constants are
handled on every function field by the product formula
(`TauCeti.Place.finprod_normUnits_tameValue_algebraMap_left`), and so is `{q, q}`
(`TauCeti.Place.finprod_normUnits_tameValue_self`). For distinct monic irreducible polynomials `q`
and `r` of degrees `m` and `n` only three places contribute. At `P_q` the tame value is the inverse
of the residue of `r`, whose norm is the resultant `Res(q, r)`; at `P_r` it is the residue of `q`,
of norm `Res(r, q)`; at infinity, where `q` and `r` have orders `-m` and `-n`, it is
`(-1) ^ (m n)` times the value at infinity of `r ^ m / q ^ n`, which is `1`. The product
`Res(q, r)⁻¹ · Res(r, q) · (-1) ^ (m n)` is `1` because `Res(r, q) = (-1) ^ (m n) Res(q, r)`.

## Main results

* `TauCeti.Place.finprod_normUnits_tameValue_ratFunc`: **Weil reciprocity for the tame symbol on
  the rational function field.**

## References

* C. Weibel, *The K-book*, III.6.5.3 (Weil Reciprocity Formula) and III.7.5.1.
-/

public section

open Polynomial

namespace TauCeti.Place

variable {k : Type*} [Field k]

/-- The quotient of two monic polynomials of the same degree is a unit at infinity, with local
factor `1` there. -/
private theorem ord_infty_polyUnit_div_polyUnit_eq_zero_and_normResidueOrOne_eq_one {A B : k[X]}
    (hA : A.Monic) (hB : B.Monic) (h : A.natDegree = B.natDegree) :
    (infty k).ord ((RatFunc.polyUnit A hA.ne_zero / RatFunc.polyUnit B hB.ne_zero : (RatFunc k)ˣ) :
        RatFunc k) = 0 ∧
      (infty k).normResidueOrOne (RatFunc.polyUnit A hA.ne_zero / RatFunc.polyUnit B hB.ne_zero) =
        1 := by
  set x := RatFunc.polyUnit A hA.ne_zero / RatFunc.polyUnit B hB.ne_zero
  have hx : (x : RatFunc k) = algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B := by
    simp [x]
  have hdeg : (x : RatFunc k).intDegree = 0 := by
    rw [hx, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hA.ne_zero)
      (RatFunc.algebraMap_ne_zero hB.ne_zero), RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial, h, sub_self]
  have hlc := congrArg leadingCoeff ((RatFunc.num_mul_eq_mul_denom_iff hB.ne_zero).2 hx)
  rw [leadingCoeff_mul, leadingCoeff_mul, hA.leadingCoeff, hB.leadingCoeff,
    (RatFunc.monic_denom _).leadingCoeff, mul_one, one_mul] at hlc
  refine ⟨by rw [ord_infty, hdeg, neg_zero], Units.ext ?_⟩
  rw [coe_normResidueOrOne_infty hdeg, hlc, Units.val_one]

/-- An irreducible polynomial has order one at its own place. -/
private theorem ord_adicOfIrreducible_polyUnit_self {s : k[X]} (hs : Irreducible s) :
    (adicOfIrreducible hs).ord ((RatFunc.polyUnit s hs.ne_zero : (RatFunc k)ˣ) : RatFunc k) =
      1 := by
  rw [RatFunc.coe_polyUnit, ord_adicOfIrreducible_algebraMap_irreducible hs hs]
  simp

/-- An irreducible polynomial has order zero at the place of a non-associated one. -/
private theorem ord_adicOfIrreducible_polyUnit {s t : k[X]} (hs : Irreducible s)
    (ht : Irreducible t) (hst : ¬Associated s t) :
    (adicOfIrreducible hs).ord ((RatFunc.polyUnit t ht.ne_zero : (RatFunc k)ˣ) : RatFunc k) =
      0 := by
  rw [RatFunc.coe_polyUnit, ord_adicOfIrreducible_algebraMap_irreducible hs ht]
  simp [hst]

/-- The local factor of `{q, r}` at the place of `q` is `Res(q, r)⁻¹`, for `q` monic irreducible
and `r` irreducible and not associated to `q`. -/
private theorem coe_normUnits_tameValue_adicOfIrreducible {q r : k[X]} (hq : q.Monic)
    (hqi : Irreducible q) (hri : Irreducible r) (hqr : ¬Associated q r) :
    (Algebra.normUnits k ((adicOfIrreducible hqi).tameValue (RatFunc.polyUnit q hqi.ne_zero)
      (RatFunc.polyUnit r hri.ne_zero)) : k) = (q.resultant r)⁻¹ := by
  have hnum : ¬q ∣ ((RatFunc.polyUnit r hri.ne_zero : (RatFunc k)ˣ) : RatFunc k).num := by
    rw [RatFunc.coe_polyUnit, RatFunc.num_algebraMap]
    exact fun h ↦ hqr (hqi.associated_of_dvd hri h)
  have hden : ¬q ∣ ((RatFunc.polyUnit r hri.ne_zero : (RatFunc k)ˣ) : RatFunc k).denom := by
    rw [RatFunc.coe_polyUnit, RatFunc.denom_algebraMap]
    exact fun h ↦ hqi.not_isUnit (isUnit_of_dvd_one h)
  have hr := ord_adicOfIrreducible_polyUnit hqi hri hqr
  rw [tameValue_of_ord_eq_one_of_ord_eq_zero _ (ord_adicOfIrreducible_polyUnit_self hqi) hr,
    map_inv, Units.val_inv_eq_inv_val, Algebra.coe_normUnits, ← coe_normResidue,
    ← normResidueOrOne_of_ord_eq_zero hr, coe_normResidueOrOne_adicOfIrreducible hqi hq hnum hden,
    RatFunc.coe_polyUnit, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp

/-- The local factor of `{q, r}` at infinity is `(-1) ^ (deg q · deg r)`, for `q` and `r` monic:
there `q` and `r` have orders `-deg q` and `-deg r`, and `r ^ deg q / q ^ deg r` has value `1`. -/
private theorem coe_normUnits_tameValue_infty {q r : k[X]} (hq : q.Monic) (hr : r.Monic) :
    (Algebra.normUnits k ((infty k).tameValue (RatFunc.polyUnit q hq.ne_zero)
      (RatFunc.polyUnit r hr.ne_zero)) : k) = (-1) ^ (q.natDegree * r.natDegree) := by
  have ord_inf {s : k[X]} (hs : s ≠ 0) :
      (infty k).ord ((RatFunc.polyUnit s hs : (RatFunc k)ˣ) : RatFunc k) =
        -(s.natDegree : ℤ) := by
    rw [RatFunc.coe_polyUnit, ord_infty, RatFunc.intDegree_polynomial]
  have hu : RatFunc.polyUnit q hq.ne_zero ^ (-(r.natDegree : ℤ)) *
      RatFunc.polyUnit r hr.ne_zero ^ (-(-(q.natDegree : ℤ))) =
        RatFunc.polyUnit (r ^ q.natDegree) (hr.pow _).ne_zero /
          RatFunc.polyUnit (q ^ r.natDegree) (hq.pow _).ne_zero := by
    ext
    simp [zpow_neg, div_eq_mul_inv, mul_comm]
  obtain ⟨hord, hone⟩ := ord_infty_polyUnit_div_polyUnit_eq_zero_and_normResidueOrOne_eq_one
    (hr.pow q.natDegree) (hq.pow r.natDegree) (by rw [hr.natDegree_pow, hq.natDegree_pow, mul_comm])
  -- the residue field at infinity is `k`, so the norm of `-1` is `-1`
  have hneg : ((infty k).normResidueOrOne (-1 : (RatFunc k)ˣ) : k) = -1 := by
    have h : (-1 : (infty k).ResidueField) = algebraMap k _ (-1) := by simp
    rw [normResidueOrOne_of_ord_eq_zero (by simp [ord_neg]), coe_normResidue, residueUnit_neg_one,
      Units.val_neg, Units.val_one, h, Algebra.norm_algebraMap, ← degree_eq_finrank, degree_infty,
      pow_one]
  rw [← normResidueOrOne_tameUnit, Valuation.tameUnit_def, ord_valuation, ord_valuation,
    ord_inf, ord_inf, mul_assoc, hu,
    normResidueOrOne_mul (ord_zpow_eq_zero (by simp [ord_neg]) _) hord, hone, mul_one,
    normResidueOrOne_zpow, Units.val_zpow_eq_zpow_val, hneg, neg_mul_neg, ← Nat.cast_mul,
    zpow_natCast]

/-- Only the places of `q` and `r` and the place at infinity contribute to the product of the
normed tame values of two irreducible polynomials. -/
private theorem mulSupport_normUnits_tameValue_polyUnit_subset {q r : k[X]} (hqi : Irreducible q)
    (hri : Irreducible r) [DecidableEq (Place k (RatFunc k))] :
    (Function.mulSupport fun P : Place k (RatFunc k) ↦ Algebra.normUnits k
      (P.tameValue (RatFunc.polyUnit q hqi.ne_zero) (RatFunc.polyUnit r hri.ne_zero))) ⊆
      ({adicOfIrreducible hqi, adicOfIrreducible hri, infty k} : Finset _) := by
  intro P hP
  rcases eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨s, hs, rfl⟩
  · simp
  by_contra hmem
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or] at hmem
  refine Function.mem_mulSupport.1 hP ?_
  rw [tameValue_of_ord_eq_zero _ (ord_adicOfIrreducible_polyUnit hs hqi fun h ↦
      hmem.1 ((adicOfIrreducible_eq_adicOfIrreducible_iff hs hqi).2 h))
    (ord_adicOfIrreducible_polyUnit hs hri fun h ↦
      hmem.2.1 ((adicOfIrreducible_eq_adicOfIrreducible_iff hs hri).2 h)), map_one]

/-- **Weil reciprocity for two distinct monic irreducible polynomials.** The local factors at the
places of `q` and `r` and at infinity are `Res(q, r)⁻¹`, `Res(r, q)` and
`(-1) ^ (deg q · deg r)`, and `Res(r, q) = (-1) ^ (deg q · deg r) Res(q, r)`. -/
private theorem finprod_normUnits_tameValue_polyUnit {q r : k[X]} (hq : q.Monic)
    (hqi : Irreducible q) (hr : r.Monic) (hri : Irreducible r) (hqr : ¬Associated q r) :
    ∏ᶠ P : Place k (RatFunc k), Algebra.normUnits k
      (P.tameValue (RatFunc.polyUnit q hq.ne_zero) (RatFunc.polyUnit r hr.ne_zero)) = 1 := by
  classical
  have hrq : ¬Associated r q := fun h ↦ hqr h.symm
  have hPqr : adicOfIrreducible hqi ≠ adicOfIrreducible hri :=
    fun h ↦ hqr ((adicOfIrreducible_eq_adicOfIrreducible_iff hqi hri).1 h)
  have hPr : (Algebra.normUnits k ((adicOfIrreducible hri).tameValue
      (RatFunc.polyUnit q hq.ne_zero) (RatFunc.polyUnit r hr.ne_zero)) : k) = r.resultant q := by
    rw [tameValue_swap, map_inv, Units.val_inv_eq_inv_val,
      coe_normUnits_tameValue_adicOfIrreducible hr hri hqi hrq, inv_inv]
  rw [finprod_eq_prod_of_mulSupport_subset _
      (mulSupport_normUnits_tameValue_polyUnit_subset hqi hri),
    Finset.prod_insert (by simp [hPqr, adicOfIrreducible_ne_infty hqi]),
    Finset.prod_insert (by simp [adicOfIrreducible_ne_infty hri]), Finset.prod_singleton]
  ext
  rw [Units.val_mul, Units.val_mul, coe_normUnits_tameValue_adicOfIrreducible hq hqi hri hqr, hPr,
    coe_normUnits_tameValue_infty hq hr, Units.val_one, resultant_comm r q, mul_comm r.natDegree]
  have := resultant_ne_zero q r ((hqi.coprime_iff_not_dvd).2 fun h ↦
    hqr (hqi.associated_of_dvd hri h))
  field_simp
  rw [← pow_mul, pow_mul', neg_one_sq, one_pow]

/-- **Weil reciprocity for the tame symbol on the rational function field.** For nonzero
`f, g ∈ k(x)`, the product over all places `P` of `k(x) / k` of the norms
`N_{k(P)/k} (tameValue P f g)` is `1`. Only finitely many factors differ from `1`
(`TauCeti.Place.finite_mulSupport_normUnits_tameValue`). -/
theorem finprod_normUnits_tameValue_ratFunc (f g : (RatFunc k)ˣ) :
    ∏ᶠ P : Place k (RatFunc k), Algebra.normUnits k (P.tameValue f g) = 1 := by
  have hK := IsFunctionField.ratFunc k
  -- the product as a homomorphism in each variable
  let left (g : (RatFunc k)ˣ) : (RatFunc k)ˣ →* kˣ :=
    MonoidHom.mk' (fun f ↦ ∏ᶠ P : Place k (RatFunc k), Algebra.normUnits k (P.tameValue f g))
      fun f₁ f₂ ↦ finprod_normUnits_tameValue_mul_left hK f₁ f₂ g
  let right (f : (RatFunc k)ˣ) : (RatFunc k)ˣ →* kˣ :=
    MonoidHom.mk' (fun g ↦ ∏ᶠ P : Place k (RatFunc k), Algebra.normUnits k (P.tameValue f g))
      fun g₁ g₂ ↦ finprod_normUnits_tameValue_mul_right hK f g₁ g₂
  -- by bimultiplicativity it suffices to check the generators of `k(x)ˣ`
  have hgen {s t : (RatFunc k)ˣ}
      (hs : s ∈ Set.range (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k)) ∪
        {u | ∃ (q : k[X]) (hq : q.Monic), Irreducible q ∧ u = RatFunc.polyUnit q hq.ne_zero})
      (ht : t ∈ Set.range (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k)) ∪
        {u | ∃ (q : k[X]) (hq : q.Monic), Irreducible q ∧ u = RatFunc.polyUnit q hq.ne_zero}) :
      ∏ᶠ P : Place k (RatFunc k), Algebra.normUnits k (P.tameValue s t) = 1 := by
    rcases hs with ⟨c, rfl⟩ | ⟨q, hq, hqi, rfl⟩
    · exact finprod_normUnits_tameValue_algebraMap_left hK c t
    rcases ht with ⟨c, rfl⟩ | ⟨r, hr, hri, rfl⟩
    · rw [finprod_normUnits_tameValue_swap, finprod_normUnits_tameValue_algebraMap_left hK,
        inv_one]
    by_cases hqr : Associated q r
    · obtain rfl := eq_of_monic_of_associated hq hr hqr
      exact finprod_normUnits_tameValue_self hK _
    · exact finprod_normUnits_tameValue_polyUnit hq hqi hr hri hqr
  have hright : ∀ s ∈ Set.range (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k)) ∪
      {u | ∃ (q : k[X]) (hq : q.Monic), Irreducible q ∧ u = RatFunc.polyUnit q hq.ne_zero},
      right s = 1 := fun s hs ↦
    MonoidHom.eq_of_eqOn_dense RatFunc.closure_range_unitsMap_union_monic_irreducible_eq_top
      fun t ht ↦ hgen hs ht
  exact DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense (f := left g) (g := 1)
    RatFunc.closure_range_unitsMap_union_monic_irreducible_eq_top
    fun s hs ↦ DFunLike.congr_fun (hright s hs) g) f

end TauCeti.Place
