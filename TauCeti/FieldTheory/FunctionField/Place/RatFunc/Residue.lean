/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.FunctionField.Place.Residue
public import TauCeti.FieldTheory.RatFunc.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Local factors at the places of the rational function field

This file computes the norm of the residue of a function at the places of `k(x)`, the local
factor `TauCeti.Place.normResidueOrOne` that enters the evaluation of a function on a divisor.

At the finite place `P_q` of a monic irreducible `q`, the residue field is `k[X] / (q)`, and the
norm of the residue of a polynomial `r` is the norm of `r` in `k[X] / (q)`, which is the resultant
`Res(q, r)` (`AdjoinRoot.norm_mk_eq_resultant`). At the place at infinity the residue field is
`k`, and a function of degree `0` takes the value `lc(f.num)`, its denominator being monic.

## Main results

* `TauCeti.Place.coe_normResidueOrOne_adicOfIrreducible`: at the place of a monic irreducible `q`,
  the local factor of a function `f` regular and nonvanishing there is
  `Res(q, f.num) / Res(q, f.denom)`.
* `TauCeti.Place.coe_normResidueOrOne_infty`: at the place at infinity, the local factor of a
  function of degree `0` is the leading coefficient of its numerator.
-/

public section

noncomputable section

open IsDedekindDomain Polynomial

namespace TauCeti

namespace Place

variable {k : Type*} [Field k]

/-- The norm of the residue of a polynomial `r` at the place of a monic irreducible `q` is the
resultant `Res(q, r)`: the residue field is `k[X] / (q)`, where the norm is a resultant. The place
is written as the place `ofPrime` of the prime `(q)`, which is what `adicOfIrreducible` unfolds
to. -/
private theorem norm_residue_algebraMap_ofIrreducible {q : k[X]} (hq : Irreducible q)
    (hqm : q.Monic) (r : k[X]) :
    Algebra.norm k (algebraMap k[X]
      (ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hq)).ResidueField r) =
      q.resultant r := by
  rw [← quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk k (HeightOneSpectrum.ofIrreducible_asIdeal hq).symm,
    Algebra.norm_eq_of_algEquiv]
  exact AdjoinRoot.norm_mk_eq_resultant hqm r

/-- **The local factor of `k(x)` at a finite place is a quotient of resultants.** If `q` is monic
irreducible and divides neither the numerator nor the denominator of `f`, the norm of the residue
of `f` at the place of `q` is `Res(q, f.num) / Res(q, f.denom)`. -/
theorem coe_normResidueOrOne_adicOfIrreducible {q : k[X]} (hq : Irreducible q) (hqm : q.Monic)
    {f : (RatFunc k)ˣ} (hnum : ¬q ∣ (f : RatFunc k).num) (hden : ¬q ∣ (f : RatFunc k).denom) :
    ((adicOfIrreducible hq).normResidueOrOne f : k) =
      q.resultant (f : RatFunc k).num / q.resultant (f : RatFunc k).denom := by
  have hf := (ord_adicOfIrreducible_eq_zero_iff hq f.ne_zero).2 ⟨hnum, hden⟩
  rw [adicOfIrreducible_def] at hf ⊢
  set P := ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hq)
  -- `f · f.denom = f.num`, read in the valuation ring of `P`
  have hres : IsLocalRing.residue P.integers ⟨f, P.mem_integers_iff_ord_nonneg.2 hf.ge⟩ *
      algebraMap k[X] P.ResidueField (f : RatFunc k).denom =
      algebraMap k[X] P.ResidueField (f : RatFunc k).num := by
    rw [algebraMap_residueField, algebraMap_residueField, ← map_mul]
    congr 1
    ext
    have hcoe (r : k[X]) : ((algebraMap k[X] P.integers r : P.integers) : RatFunc k) =
        algebraMap k[X] (RatFunc k) r :=
      (IsScalarTower.algebraMap_apply k[X] P.integers (RatFunc k) r).symm
    rw [MulMemClass.coe_mul, hcoe, hcoe, Subtype.coe_mk]
    nth_rw 1 [← RatFunc.num_div_denom (f : RatFunc k)]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (f : RatFunc k).denom_ne_zero)
  have hden0 : q.resultant (f : RatFunc k).denom ≠ 0 :=
    resultant_ne_zero _ _ ((hq.coprime_iff_not_dvd).2 hden)
  rw [normResidueOrOne_of_ord_eq_zero hf, coe_normResidue, coe_residueUnit, eq_div_iff hden0,
    ← norm_residue_algebraMap_ofIrreducible hq hqm, ← norm_residue_algebraMap_ofIrreducible hq hqm,
    ← map_mul, hres]

/-- The local norm at zero of a polynomial nonvanishing there equals its constant term. -/
theorem coe_normResidueOrOne_adicOfIrreducible_X_polyUnit {p : k[X]} (hp : ¬ X ∣ p) :
    ((adicOfIrreducible irreducible_X).normResidueOrOne
      (RatFunc.polyUnit p (fun h ↦ hp (h ▸ dvd_zero _))) : k) =
      p.coeff 0 := by
  have hu : ¬ X ∣ (1 : k[X]) := fun h ↦ irreducible_X.not_isUnit (isUnit_of_dvd_one h)
  rw [coe_normResidueOrOne_adicOfIrreducible irreducible_X monic_X
    (by simpa using hp) (by simpa using hu), RatFunc.coe_polyUnit, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap]
  have h := resultant_X_pow_left p 1 p.natDegree le_rfl
  rw [pow_one, pow_one] at h
  simp [h]

/-- **The local factor of `k(x)` at infinity.** A function of degree `0` takes at the place at
infinity the value `lc(f.num)`, the denominator being monic; this is the norm of its residue,
the residue field at infinity being `k`. -/
theorem coe_normResidueOrOne_infty {f : (RatFunc k)ˣ} (hf : (f : RatFunc k).intDegree = 0) :
    ((infty k).normResidueOrOne f : k) = (f : RatFunc k).num.leadingCoeff := by
  have hord : (infty k).ord (f : RatFunc k) = 0 := by rw [ord_infty, hf, neg_zero]
  rw [normResidueOrOne_of_ord_eq_zero hord, coe_normResidue, coe_residueUnit,
    residue_infty_eq_algebraMap_leadingCoeff
      (x := ⟨f, (infty k).mem_integers_iff_ord_nonneg.2 hord.ge⟩) hf,
    Algebra.norm_algebraMap, ← degree_eq_finrank, degree_infty, pow_one]

end Place

end TauCeti

namespace TauCeti.Place

variable {k : Type*} [Field k]

/-- The quotient of two monic polynomials of the same degree is a unit at infinity, with local
factor `1` there. -/
theorem ord_infty_polyUnit_div_polyUnit_eq_zero_and_normResidueOrOne_eq_one {A B : k[X]}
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

end TauCeti.Place
