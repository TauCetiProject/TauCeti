/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.Place.Hom
import TauCeti.FieldTheory.Finite.Irreducible.Count
import TauCeti.Logic.Equiv.Sum

/-!
# Closed points of the projective line by degree

The closed points of the projective line over a field `k` are indexed by the monic irreducible
polynomials of `k[X]` and the place at infinity. The residue degree is the degree of the polynomial
at a finite place and one at infinity. Over a finite field this gives the number of closed points
of each degree and the degree sum over the divisors of an extension degree.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Theorem 1.2.2.
-/

public section

open AlgebraicGeometry CategoryTheory Finset Order Polynomial
open TauCeti.Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

noncomputable section

variable (k : Type u) [Field k]

/-- Closed points of the projective line correspond to places of its rational function field. -/
def equivPlace : CodimensionOnePoint (projectiveLine k) ≃ Place k (RatFunc k) :=
  (CodimensionOnePoint.isoCongr (isoTwoChartModel k)).trans
    (twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k) (hx := RatFunc.X_ne_zero)
      RatFunc.transcendental_X)

/-- The degree of the corresponding place is the residue degree of the closed point. -/
theorem degree_equivPlace (x : CodimensionOnePoint (projectiveLine k)) :
    (equivPlace k x).degree = (projectiveLine k ↘ Spec (.of k)).residueDegree x := by
  rw [equivPlace, Equiv.trans_apply, twoChartModel.degree_equivPlace]
  have h := Scheme.Hom.residueDegree_comp (isoTwoChartModel k).hom
    (twoChartModel (IsFunctionField.ratFunc k) RatFunc.X_ne_zero ↘ Spec (.of k)) x.val
  rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (isoTwoChartModel k).hom, mul_one,
    comp_over] at h
  simpa only [CodimensionOnePoint.coe_isoCongr_apply] using h.symm

/-- **The place of a closed point of `ℙ¹_k`** is the place of `k(ℙ¹)` whose valuation ring is the
local ring at the point, transported to `k(X)` along `functionFieldEquiv`. -/
theorem equivPlace_apply (x : CodimensionOnePoint (projectiveLine k)) :
    equivPlace k x =
      ((projectiveLine k).toPlace (k := k) (x : projectiveLine k)).map (functionFieldEquiv k) := by
  let f := (isoTwoChartModel k).hom
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk
    (CodimensionOnePoint.isoCongr (isoTwoChartModel k) x)
  rw [CodimensionOnePoint.coe_isoCongr_apply] at this
  rw [equivPlace, Equiv.trans_apply, twoChartModel.equivPlace_apply]
  simp only [CodimensionOnePoint.coe_isoCongr_apply]
  rw [f.toPlace_eq_map_functionFieldAlgEquiv (k := k) x, Place.map_map]
  congr 1
  -- the pullback of rational functions along `ℙ¹_k ≅ twoChartModel` is the identity of `k(X)`
  apply AlgEquiv.symm_bijective.injective
  ext z
  simp only [AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, Scheme.Hom.functionFieldAlgEquiv_apply]
  rw [AlgEquiv.eq_symm_apply, functionFieldEquiv_functionFieldMap_isoTwoChartModel_hom]

/-- Transporting a place back to the scheme function field and taking its center gives the
closed point corresponding to the original place. -/
@[simp]
theorem equivPlace_symm_apply (P : Place k (RatFunc k)) :
    (CodimensionOnePoint.equivPlace
      (Scheme.IsCurveOver.valuativeCriterion_existence (k := k) (X := projectiveLine k))
      (Scheme.IsCurveOver.coheight_le_one (k := k))).symm
        (P.map (functionFieldEquiv k).symm) = (equivPlace k).symm P := by
  apply (equivPlace k).injective
  rw [Equiv.apply_symm_apply, equivPlace_apply,
    ← CodimensionOnePoint.equivPlace_apply
      (Scheme.IsCurveOver.valuativeCriterion_existence (k := k) (X := projectiveLine k))
      (Scheme.IsCurveOver.coheight_le_one (k := k)),
    Equiv.apply_symm_apply, Place.map_map_symm]

/-- The monic irreducible polynomials and the infinite place parameterize the closed points of
the projective line. The infinite place is indexed by `none`. -/
def equivMonicIrreducible : Option (MonicIrreducible k) ≃
    CodimensionOnePoint (projectiveLine k) :=
  (Place.ratFuncEquivMonicIrreducible k).trans (equivPlace k).symm

/-- The point indexed by an optional monic irreducible corresponds to its rational function
place. The case `none` is the place at infinity. -/
@[simp]
theorem equivPlace_equivMonicIrreducible (q : Option (MonicIrreducible k)) :
    equivPlace k (equivMonicIrreducible k q) = Place.ratFuncEquivMonicIrreducible k q := by
  rw [equivMonicIrreducible, Equiv.trans_apply, Equiv.apply_symm_apply]

private theorem residueDegree_equivMonicIrreducible
    (q : Option (MonicIrreducible k)) :
    (projectiveLine k ↘ Spec (.of k)).residueDegree (equivMonicIrreducible k q) =
      (Place.ratFuncEquivMonicIrreducible k q).degree := by
  rw [← degree_equivPlace, equivPlace_equivMonicIrreducible]

/-- The closed point at the infinite place has residue degree one. -/
@[simp]
theorem residueDegree_equivMonicIrreducible_none :
    (projectiveLine k ↘ Spec (.of k)).residueDegree (equivMonicIrreducible k none) = 1 := by
  rw [residueDegree_equivMonicIrreducible, Place.ratFuncEquivMonicIrreducible_none,
    Place.degree_infty]

/-- The closed point attached to a monic irreducible polynomial has the same residue degree
as the degree of the polynomial. -/
@[simp]
theorem residueDegree_equivMonicIrreducible_some (q : MonicIrreducible k) :
    (projectiveLine k ↘ Spec (.of k)).residueDegree (equivMonicIrreducible k (some q)) =
      q.val.natDegree := by
  rw [residueDegree_equivMonicIrreducible, Place.ratFuncEquivMonicIrreducible_some,
    Place.degree_adicOfIrreducible]

/-- The codimension-one points of the projective line with prescribed residue degree. -/
def closedPointsOfDegree (d : ℕ) : Set (CodimensionOnePoint (projectiveLine k)) :=
  {x | (projectiveLine k ↘ Spec (.of k)).residueDegree x = d}

/-- A point belongs to the degree stratum exactly when its residue degree is the given degree. -/
@[simp]
theorem mem_closedPointsOfDegree_iff {d : ℕ} {x : CodimensionOnePoint (projectiveLine k)} :
    x ∈ closedPointsOfDegree k d ↔ (projectiveLine k ↘ Spec (.of k)).residueDegree x = d :=
  (Iff.rfl)

private def closedPointDegreeSumEquiv (d : ℕ) :
    {z : MonicIrreducible k ⊕ PUnit.{u + 1} //
      Sum.elim (fun q ↦ q.val.natDegree = d) (fun _ ↦ 1 = d) z} ≃ closedPointsOfDegree k d :=
  let e := Equiv.optionEquivSumPUnit.{u} (MonicIrreducible k)
  let p : MonicIrreducible k ⊕ PUnit.{u + 1} → Prop :=
    Sum.elim (fun q ↦ q.val.natDegree = d) (fun _ ↦ 1 = d)
  have he (o : Option (MonicIrreducible k)) :
      p (e o) ↔ equivMonicIrreducible k o ∈ closedPointsOfDegree k d := by
    rw [mem_closedPointsOfDegree_iff]
    cases o with
    | none => simp only [e, p, Equiv.optionEquivSumPUnit_none, Sum.elim_inr,
        residueDegree_equivMonicIrreducible_none]
    | some q => simp only [e, p, Equiv.optionEquivSumPUnit_some, Sum.elim_inl,
        residueDegree_equivMonicIrreducible_some]
  (e.symm.trans (equivMonicIrreducible k)).subtypeEquiv fun z ↦ by
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using he (e.symm z)

private theorem closedPointDegreeSumEquiv_apply {d : ℕ}
    (z : {z : MonicIrreducible k ⊕ PUnit.{u + 1} //
      Sum.elim (fun q ↦ q.val.natDegree = d) (fun _ ↦ 1 = d) z}) :
    (closedPointDegreeSumEquiv k d z).val =
      equivMonicIrreducible k ((Equiv.optionEquivSumPUnit.{u} _).symm z.val) := by
  simp only [closedPointDegreeSumEquiv, Equiv.subtypeEquiv_apply, Equiv.trans_apply]

private def degreeSumEquiv (d : ℕ) :
    {z : MonicIrreducible k ⊕ PUnit.{u + 1} //
      Sum.elim (fun q ↦ q.val.natDegree = d) (fun _ ↦ 1 = d) z} ≃
    monicIrreduciblesOfDegree k d ⊕ {_x : PUnit.{u + 1} // 1 = d} :=
  Equiv.subtypeSum.trans (Equiv.sumCongr
    ((Equiv.subtypeEquivRight (fun _ ↦ by rw [Sum.elim_inl])).trans
      (monicIrreducibleDegreeEquiv k d))
    (Equiv.subtypeEquivRight (fun _ ↦ by rw [Sum.elim_inr])))

private theorem degreeSumEquiv_symm_inl {d : ℕ} (q : monicIrreduciblesOfDegree k d) :
    ((degreeSumEquiv k d).symm (Sum.inl q)).val =
      Sum.inl ((monicIrreducibleDegreeEquiv k d).symm q).val := by
  simp only [degreeSumEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.subtypeSum_symm_apply_inl, Equiv.subtypeEquivRight_symm_apply]

private theorem degreeSumEquiv_symm_inr {d : ℕ} (o : {_x : PUnit.{u + 1} // 1 = d}) :
    ((degreeSumEquiv k d).symm (Sum.inr o)).val = Sum.inr o.val := by
  simp only [degreeSumEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.subtypeSum_symm_apply_inr, Equiv.subtypeEquivRight_symm_apply]

/-- The degree-`d` points are the monic irreducible polynomials of degree `d`, with the infinite
place included in degree one. -/
def closedPointsOfDegreeEquiv (d : ℕ) : closedPointsOfDegree k d ≃
    monicIrreduciblesOfDegree k d ⊕ {_x : PUnit.{u + 1} // 1 = d} :=
  (closedPointDegreeSumEquiv k d).symm.trans (degreeSumEquiv k d)

/-- The inverse degree-stratum equivalence sends a monic irreducible to its finite point. -/
@[simp]
theorem closedPointsOfDegreeEquiv_symm_inl {d : ℕ} (q : monicIrreduciblesOfDegree k d) :
    ((closedPointsOfDegreeEquiv k d).symm (Sum.inl q)).val =
      equivMonicIrreducible k (some ⟨q.val,
        (mem_monicIrreduciblesOfDegree_iff.mp q.property).1,
        (mem_monicIrreduciblesOfDegree_iff.mp q.property).2.1⟩) := by
  simp only [closedPointsOfDegreeEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    closedPointDegreeSumEquiv_apply, degreeSumEquiv_symm_inl, Equiv.optionEquivSumPUnit_symm_inl,
    monicIrreducibleDegreeEquiv_symm_apply]

/-- The inverse degree-stratum equivalence sends the extra degree-one index to infinity. -/
@[simp]
theorem closedPointsOfDegreeEquiv_symm_inr {d : ℕ} (o : {_x : PUnit.{u + 1} // 1 = d}) :
    ((closedPointsOfDegreeEquiv k d).symm (Sum.inr o)).val = equivMonicIrreducible k none := by
  simp only [closedPointsOfDegreeEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    closedPointDegreeSumEquiv_apply, degreeSumEquiv_symm_inr, Equiv.optionEquivSumPUnit_symm_inr]

variable [Finite k]

/-- Over a finite field every residue-degree stratum of the projective line is finite. -/
theorem finite_closedPointsOfDegree (d : ℕ) : (closedPointsOfDegree k d).Finite := by
  have : Finite (monicIrreduciblesOfDegree k d) := (finite_monicIrreduciblesOfDegree k d).to_subtype
  have : Finite (closedPointsOfDegree k d) := Finite.of_equiv _ (closedPointsOfDegreeEquiv k d).symm
  exact Set.toFinite _

/-- The number of degree-`d` closed points of the projective line equals the number of monic
irreducibles of degree `d`, plus one when `d = 1`. -/
theorem ncard_closedPointsOfDegree (d : ℕ) : (closedPointsOfDegree k d).ncard =
    (monicIrreduciblesOfDegree k d).ncard + if d = 1 then 1 else 0 := by
  have : Finite (monicIrreduciblesOfDegree k d) := (finite_monicIrreduciblesOfDegree k d).to_subtype
  rw [← Nat.card_coe_set_eq, Nat.card_congr (closedPointsOfDegreeEquiv k d), Nat.card_sum,
    Nat.card_coe_set_eq]
  by_cases h : d = 1
  · subst d
    simp
  · have : IsEmpty {_x : PUnit.{u + 1} // 1 = d} := ⟨fun x ↦ h x.property.symm⟩
    simp [h]

/-- Over a field of cardinality `q`, the projective line has `q + 1` degree-one closed points. -/
theorem ncard_closedPointsOfDegree_one : (closedPointsOfDegree k 1).ncard = Nat.card k + 1 := by
  rw [ncard_closedPointsOfDegree, ncard_monicIrreduciblesOfDegree_one, ite_eq_left rfl]

/-- The sum of the degrees of closed points of the projective line of degrees dividing a nonzero
`n` is `q ^ n + 1` over a field of cardinality `q`.
For `n = 0`, `Nat.divisors 0` is empty, and the corresponding equality would read `0 = 2`. -/
theorem sum_divisors_mul_ncard_closedPointsOfDegree {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d * (closedPointsOfDegree k d).ncard = Nat.card k ^ n + 1 := by
  classical
  simp_rw [ncard_closedPointsOfDegree, Nat.mul_add]
  rw [sum_add_distrib, sum_divisors_mul_ncard_monicIrreduciblesOfDegree hn]
  congr 1
  simp [mul_ite, sum_ite_eq', Nat.one_mem_divisors.mpr hn]

/-- Over a field of cardinality `q`, the projective line has `(q ^ 2 - q) / 2` degree-two
closed points. -/
theorem ncard_closedPointsOfDegree_two :
    (closedPointsOfDegree k 2).ncard = (Nat.card k ^ 2 - Nat.card k) / 2 := by
  have h := sum_divisors_mul_ncard_closedPointsOfDegree k two_ne_zero
  rw [Nat.prime_two.divisors, sum_pair (by decide), ncard_closedPointsOfDegree_one, one_mul] at h
  omega

end

end TauCeti.AlgebraicGeometry.projectiveLine
