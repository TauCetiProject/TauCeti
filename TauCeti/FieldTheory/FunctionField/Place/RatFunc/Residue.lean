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
import TauCeti.FieldTheory.RatFunc.LeadingCoeff

/-!
# Local factors at the places of the rational function field

This file computes the norm of the residue of a function at the places of `k(x)`, the local
factor `TauCeti.Place.normResidueOrOne` that enters the evaluation of a function on a divisor.

At the finite place `P_q` of a monic irreducible `q`, the residue field is `k[X] / (q)`, and the
norm of the residue of a polynomial `r` is the norm of `r` in `k[X] / (q)`, which is the resultant
`Res(q, r)` (`AdjoinRoot.norm_mk_eq_resultant`). At the place at infinity the residue field is
`k`, and a function of degree `0` takes the value `lc(f.num)`, its denominator being monic.

## Main results

* `coe_normResidueOrOne_adicOfIrreducible_X_sub_C_polyUnit` gives the value at any rational
  point where the polynomial does not vanish.
* `normResidueOrOne_adicOfIrreducible_X_sub_C_polyUnit_X_sub_C_of_ne` evaluates a linear factor
  at a distinct rational point as a unit.
* `normResidueOrOne_infty_polyUnit_div_polyUnit_eq_one_of_monic` gives one at infinity for
  the quotient of monic polynomials, including the default branch.
* `TauCeti.Place.coe_normResidueOrOne_adicOfIrreducible`: at the place of a monic irreducible `q`,
  the local factor of a function `f` regular and nonvanishing there is
  `Res(q, f.num) / Res(q, f.denom)`.
* `TauCeti.Place.coe_normResidueOrOne_adicOfIrreducible_X` computes the norm of the
  coordinate at a finite place away from the origin as the signed constant term.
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

/-- At the place of a monic irreducible `q`, the residue norm of a polynomial `p`
not divisible by `q` is the resultant `Res(q, p)`. -/
theorem coe_normResidueOrOne_adicOfIrreducible_polyUnit {q p : k[X]}
    (hq : Irreducible q) (hqm : q.Monic) (hp : ¬ q ∣ p) :
    ((adicOfIrreducible hq).normResidueOrOne
      (RatFunc.polyUnit p (fun h ↦ hp (h ▸ dvd_zero _))) : k) = q.resultant p := by
  have hu : ¬ q ∣ (1 : k[X]) := hq.not_dvd_one
  rw [coe_normResidueOrOne_adicOfIrreducible hq hqm (by simpa using hp)
    (by simpa using hu), RatFunc.coe_polyUnit, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp

/-- At the rational point `a`, the residue norm of a polynomial nonvanishing there
is its value at `a`. -/
theorem coe_normResidueOrOne_adicOfIrreducible_X_sub_C_polyUnit (a : k) {p : k[X]}
    (hp : p.eval a ≠ 0) :
    ((adicOfIrreducible (irreducible_X_sub_C a)).normResidueOrOne
      (RatFunc.polyUnit p (fun h ↦ hp (by simp [h]))) : k) = p.eval a := by
  have hd : ¬ X - C a ∣ p := fun h ↦ hp (dvd_iff_isRoot.mp h)
  rw [coe_normResidueOrOne_adicOfIrreducible_polyUnit (irreducible_X_sub_C a)
    (monic_X_sub_C a) hd, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]

/-- The residue norm of `X - a` at a different rational point `b` is the unit `b - a`. -/
@[simp high] -- Evaluate before the generic `normResidueOrOne_of_ord_eq_zero`.
theorem normResidueOrOne_adicOfIrreducible_X_sub_C_polyUnit_X_sub_C_of_ne {a b : k}
    (h : a ≠ b) :
    (adicOfIrreducible (irreducible_X_sub_C b)).normResidueOrOne
      (RatFunc.polyUnit (X - C a) (X_sub_C_ne_zero _)) =
        Units.mk0 (b - a) (sub_ne_zero.mpr h.symm) := by
  apply Units.ext
  have he : (X - C a).eval b ≠ 0 := by simp [sub_ne_zero.mpr h.symm]
  rw [coe_normResidueOrOne_adicOfIrreducible_X_sub_C_polyUnit b he]
  simp

/-- The residue norm of a linear factor at the origin is minus its nonzero root. -/
@[simp high] -- Evaluate before the generic `normResidueOrOne_of_ord_eq_zero`.
theorem normResidueOrOne_adicOfIrreducible_X_polyUnit_X_sub_C (a : kˣ) :
    (adicOfIrreducible (irreducible_X (R := k))).normResidueOrOne
      (RatFunc.polyUnit (X - C a.val) (X_sub_C_ne_zero _)) = -a := by
  have he : Units.mk0 ((0 : k) - a.val) (sub_ne_zero.mpr a.ne_zero.symm) = -a := by
    ext
    simp
  simpa only [map_zero, sub_zero, he] using
    normResidueOrOne_adicOfIrreducible_X_sub_C_polyUnit_X_sub_C_of_ne a.ne_zero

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

/-- At infinity the residue norm of a quotient of equal degrees is the ratio of
the leading coefficients. -/
theorem coe_normResidueOrOne_infty_polyUnit_div_polyUnit {A B : k[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (h : A.natDegree = B.natDegree) :
    ((infty k).normResidueOrOne (RatFunc.polyUnit A hA / RatFunc.polyUnit B hB) : k) =
      A.leadingCoeff / B.leadingCoeff := by
  have hdeg := (ord_infty_polyUnit_div_polyUnit_eq_zero_iff hA hB).mpr h
  rw [ord_infty, neg_eq_zero] at hdeg
  rw [coe_normResidueOrOne_infty hdeg, ← RatFunc.leadingCoeffHom_apply,
    Units.val_div_eq_div_val, RatFunc.coe_polyUnit, RatFunc.coe_polyUnit,
    RatFunc.leadingCoeffHom_div_algebraMap]

/-- For a quotient of monic polynomials the total residue norm at infinity is one.
Unequal degrees use the default value. -/
theorem normResidueOrOne_infty_polyUnit_div_polyUnit_eq_one_of_monic {A B : k[X]}
    (hA : A.Monic) (hB : B.Monic) :
    (infty k).normResidueOrOne (RatFunc.polyUnit A hA.ne_zero / RatFunc.polyUnit B hB.ne_zero) =
      1 := by
  by_cases h : A.natDegree = B.natDegree
  · apply Units.ext
    rw [coe_normResidueOrOne_infty_polyUnit_div_polyUnit _ _ h, hA.leadingCoeff,
      hB.leadingCoeff, div_one, Units.val_one]
  · apply normResidueOrOne_of_ord_ne_zero
    exact mt (ord_infty_polyUnit_div_polyUnit_eq_zero_iff hA.ne_zero hB.ne_zero).mp h

end Place

open Place in
/-- At the closed point of a monic irreducible polynomial away from the origin,
the norm of the coordinate is the signed constant term. -/
theorem Place.coe_normResidueOrOne_adicOfIrreducible_X {k : Type*} [Field k]
    {q : k[X]} (hq : Irreducible q) (hm : q.Monic)
    (h0 : ¬ q ∣ X) :
    ((adicOfIrreducible hq).normResidueOrOne
      (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) : k) =
      (-1) ^ q.natDegree * q.coeff 0 := by
  rw [coe_normResidueOrOne_adicOfIrreducible hq hm
    (by simpa using h0) (by simpa [isUnit_iff_dvd_one] using hq.not_isUnit)]
  rw [Units.val_mk0, RatFunc.num_X, RatFunc.denom_X]
  have h := resultant_X_pow_right q q.natDegree 1 le_rfl
  rw [pow_one] at h
  simpa using h

end TauCeti
