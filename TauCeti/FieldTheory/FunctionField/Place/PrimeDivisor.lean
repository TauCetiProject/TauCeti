/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.RingTheory.Valuation.GeometricPrimeDivisor
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring

/-!
# Places of an algebraic function field are geometric prime divisors

Let `F / k` be an algebraic function field of one variable. The valuation ring of a place of
`F / k` is a discrete valuation ring whose residue field is finite over `k`, so it has the
Kronecker dimension and the characteristic of `k`. Since `F` has transcendence degree one over
`k`, its Kronecker dimension is one more than that of `k`. Hence the valuation ring of every place
is a geometric prime divisor of `F` (`ValuationSubring.IsGeometricPrimeDivisor`).

Conversely, a prime divisor of `F` containing `k` is a proper valuation subring containing `k`,
hence the valuation ring of a place. So the places of `F / k` are exactly the prime divisors of `F`
whose valuation is trivial on `k`, and all of them are geometric. No hypothesis on `k` is needed:
it need not be relatively algebraically closed in `F`, and its Kronecker dimension may be infinite.
For example, the `t`-adic valuation ring of `𝔽_q(t)` or of `ℚ(t)`, the valuation ring of a place
of the rational function field, is a geometric prime divisor.

## Main results

* `TauCeti.Place.isGeometricPrimeDivisor_integers`: the valuation ring of a place of a function
  field in one variable is a geometric prime divisor.
* `TauCeti.Place.exists_integers_eq_iff_isPrimeDivisor`: a valuation subring of a function field
  `F / k` is the valuation ring of a place exactly when it is a prime divisor containing `k`.
* `TauCeti.IsFunctionField.exists_isGeometricPrimeDivisor`: a function field in one variable has a
  geometric prime divisor.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307), §1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.1.
-/

public section

namespace TauCeti

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

namespace Place

/-- The valuation ring of a place of an algebraic function field of one variable `F / k` is a
geometric prime divisor of `F`: its residue field is finite over `k`, so it has the
characteristic of `F` and Kronecker dimension one less than `F`. -/
theorem isGeometricPrimeDivisor_integers (hF : IsFunctionField k F) (P : Place k F) :
    P.integers.IsGeometricPrimeDivisor := by
  have : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have hres := lift_kroneckerDimension_eq_of_isAlgebraic k P.ResidueField
  have hdim := lift_kroneckerDimension_add_lift_trdeg k F
  rw [hF.trdeg_eq_one, Cardinal.lift_one, hres] at hdim
  refine ⟨⟨inferInstance, Cardinal.lift_injective.{u} ?_⟩, ?_⟩
  · rw [Cardinal.lift_add, Cardinal.lift_one, hdim]
  · rw [← Algebra.ringChar_eq k P.ResidueField, Algebra.ringChar_eq k F]

/-- In an algebraic function field of one variable `F / k`, a valuation subring of `F` is the
valuation ring of a place of `F / k` exactly when it is a prime divisor of `F` containing `k`. -/
theorem exists_integers_eq_iff_isPrimeDivisor (hF : IsFunctionField k F)
    {O : ValuationSubring F} :
    (∃ P : Place k F, P.integers = O) ↔ O.IsPrimeDivisor ∧ ∀ c : k, algebraMap k F c ∈ O := by
  refine ⟨?_, fun ⟨hO, hk⟩ ↦ ⟨ofValuationSubring hF hk hO.ne_top,
    integers_ofValuationSubring hF hk hO.ne_top⟩⟩
  rintro ⟨P, rfl⟩
  exact ⟨(P.isGeometricPrimeDivisor_integers hF).toIsPrimeDivisor, P.algebraMap_mem_integers⟩

end Place

/-- An algebraic function field of one variable has a geometric prime divisor, the valuation ring
of any of its places. -/
theorem IsFunctionField.exists_isGeometricPrimeDivisor (hF : IsFunctionField k F) :
    ∃ O : ValuationSubring F, O.IsGeometricPrimeDivisor :=
  let ⟨P⟩ := Place.nonempty hF
  ⟨P.integers, P.isGeometricPrimeDivisor_integers hF⟩

end TauCeti
