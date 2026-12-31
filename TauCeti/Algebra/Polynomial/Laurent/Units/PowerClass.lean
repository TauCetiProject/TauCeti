/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Int
public import TauCeti.Algebra.Polynomial.Laurent.Units.Connected

/-!
# Power classes of units of Laurent polynomials

Over a reduced ring `R` with connected spectrum, the units of `R[T;T⁻¹]` form the group `Rˣ × ℤ` of
unit monomials `C r * T m` (`LaurentPolynomial.unitsMulEquiv`), with `(1, 1)` the generic unit `T`.
Since `n`-th powers in a product are the products of `n`-th powers, the classes of these units
modulo `n`-th powers form `Rˣ ⧸ (Rˣ)ⁿ × ℤ/n` (`LaurentPolynomial.powerClassUnitsMulEquiv`): the
class of `C r * T m` is the pair of the class of `r` and `m mod n`.

This is the group of units modulo `n`-th powers that the Kummer sequences attach to the
multiplicative group `Spec R[T;T⁻¹]`: over a field `K` and for `n ≠ 0` it gives
`H¹_fppf(Spec K[T;T⁻¹], μ_n) ≅ Kˣ ⧸ (Kˣ)ⁿ × ℤ/n`, since the Picard group of `K[T;T⁻¹]` is trivial.

## Main declarations

* `LaurentPolynomial.powerClassUnitsMulEquiv`: the power classes of `R[T;T⁻¹]ˣ` are those of `Rˣ`
  times `ℤ/n`.
-/

public section

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable (R : Type*) [CommRing R] [IsReduced R] [ConnectedSpace (PrimeSpectrum R)] (n : ℕ)

/-- **Power classes of Laurent units.** Over a reduced ring `R` with connected spectrum, the units
of `R[T;T⁻¹]` modulo `n`-th powers are the units of `R` modulo `n`-th powers times `ℤ/n`: the class
of `C r * T m` is the pair of the class of `r` and `m mod n` (`powerClassUnitsMulEquiv_mk`). -/
noncomputable def powerClassUnitsMulEquiv :
    TauCeti.powerClassQuotient (R[T;T⁻¹])ˣ n ≃*
      TauCeti.powerClassQuotient Rˣ n × Multiplicative (ZMod n) :=
  (TauCeti.powerClassCongr n (unitsMulEquiv R)).trans <|
    (TauCeti.powerClassProdMulEquiv n).trans <|
      .prodCongr (.refl _) (TauCeti.powerClassIntMulEquiv n)

/-- The class of a unit `u` is the pair of the class of its coefficient and its exponent mod `n`,
read off from `unitsMulEquiv R u`. -/
theorem powerClassUnitsMulEquiv_mk_apply (u : (R[T;T⁻¹])ˣ) :
    powerClassUnitsMulEquiv R n (QuotientGroup.mk u) =
      (QuotientGroup.mk (unitsMulEquiv R u).1, .ofAdd ((unitsMulEquiv R u).2.toAdd : ZMod n)) := by
  rw [powerClassUnitsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    TauCeti.powerClassCongr_mk, TauCeti.powerClassProdMulEquiv_mk]
  have h := TauCeti.powerClassIntMulEquiv_mk n (unitsMulEquiv R u).2.toAdd
  rw [ofAdd_toAdd] at h
  -- `MulEquiv.prodCongr` has no evaluation lemma: it acts componentwise by definition.
  exact Prod.ext rfl h

/-- The class of the unit `C r * T m` is the pair of the class of `r` and `m mod n`. -/
@[simp]
theorem powerClassUnitsMulEquiv_mk (r : Rˣ) (m : ℤ) :
    powerClassUnitsMulEquiv R n (QuotientGroup.mk ((unitsMulEquiv R).symm (r, .ofAdd m))) =
      (QuotientGroup.mk r, .ofAdd (m : ZMod n)) := by
  rw [powerClassUnitsMulEquiv_mk_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- The class of the generic unit `T` is the pair of the trivial class and `1 mod n`. -/
@[simp]
theorem powerClassUnitsMulEquiv_mk_genericUnit :
    powerClassUnitsMulEquiv R n (QuotientGroup.mk (genericUnit R)) = (1, .ofAdd 1) := by
  rw [powerClassUnitsMulEquiv_mk_apply, unitsMulEquiv_genericUnit, QuotientGroup.mk_one,
    toAdd_ofAdd, Int.cast_one]

/-- The inverse equivalence sends the pair of the class of `r` and `m mod n` to the class of the
unit `C r * T m`. -/
@[simp]
theorem powerClassUnitsMulEquiv_symm_mk (r : Rˣ) (m : ℤ) :
    (powerClassUnitsMulEquiv R n).symm (QuotientGroup.mk r, .ofAdd (m : ZMod n)) =
      QuotientGroup.mk ((unitsMulEquiv R).symm (r, .ofAdd m)) :=
  (MulEquiv.symm_apply_eq _).2 (powerClassUnitsMulEquiv_mk R n r m).symm

end LaurentPolynomial
