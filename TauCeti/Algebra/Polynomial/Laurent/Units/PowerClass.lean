/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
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

/-- The `n`-th powers of `Multiplicative ℤ` are the multiples of `n`, the kernel of the reduction
modulo `n`. -/
private theorem powerSubgroup_multiplicative_int :
    TauCeti.powerSubgroup (Multiplicative ℤ) n =
      (Int.castAddHom (ZMod n)).toMultiplicative.ker := by
  rw [TauCeti.powerSubgroup_eq_range_powMonoidHom, MonoidHom.coe_toMultiplicative_ker,
    ZMod.ker_intCastAddHom, ← Int.range_nsmulAddMonoidHom]
  rfl

/-- **Power classes of Laurent units.** Over a reduced ring `R` with connected spectrum, the units
of `R[T;T⁻¹]` modulo `n`-th powers are the units of `R` modulo `n`-th powers times `ℤ/n`: the class
of `C r * T m` is the pair of the class of `r` and `m mod n` (`powerClassUnitsMulEquiv_mk`). -/
noncomputable def powerClassUnitsMulEquiv :
    TauCeti.powerClassQuotient (R[T;T⁻¹])ˣ n ≃*
      TauCeti.powerClassQuotient Rˣ n × Multiplicative (ZMod n) :=
  (QuotientGroup.congr _ _ (unitsMulEquiv R) (by
      simpa only [TauCeti.powerSubgroup_eq_range_powMonoidHom] using
        (unitsMulEquiv R).map_range_powMonoidHom n)).trans <|
    (QuotientGroup.quotientMulEquivOfEq (by
      simp only [TauCeti.powerSubgroup_eq_range_powMonoidHom, ← MonoidHom.range_prodMap]
      rfl)).trans <|
    (QuotientGroup.prodMulEquiv _ _).trans <|
      .prodCongr (.refl _) (QuotientGroup.liftEquiv _
        (fun x ↦ by
          obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
          exact ⟨.ofAdd k, hk⟩)
        (powerSubgroup_multiplicative_int n))

/-- The class of the unit `C r * T m` is the pair of the class of `r` and `m mod n`. -/
@[simp]
theorem powerClassUnitsMulEquiv_mk (r : Rˣ) (m : ℤ) :
    powerClassUnitsMulEquiv R n (QuotientGroup.mk ((unitsMulEquiv R).symm (r, .ofAdd m))) =
      (QuotientGroup.mk r, .ofAdd (m : ZMod n)) := by
  simp only [powerClassUnitsMulEquiv, MulEquiv.trans_apply, QuotientGroup.congr_mk,
    MulEquiv.apply_symm_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.prodMulEquiv_apply]
  -- `MulEquiv.prodCongr` has no evaluation lemma: it acts componentwise by definition, and
  -- `QuotientGroup.liftEquiv` sends the class of `ofAdd m` to `ofAdd (m : ZMod n)` by definition.
  rfl

/-- The class of the generic unit `T` is the pair of the trivial class and `1 mod n`. -/
@[simp]
theorem powerClassUnitsMulEquiv_mk_genericUnit :
    powerClassUnitsMulEquiv R n (QuotientGroup.mk (genericUnit R)) = (1, .ofAdd 1) := by
  rw [← zpow_one (genericUnit R), ← unitsMulEquiv_symm_one_ofAdd, powerClassUnitsMulEquiv_mk,
    QuotientGroup.mk_one, Int.cast_one]

/-- The inverse equivalence sends the pair of the class of `r` and `m mod n` to the class of the
unit `C r * T m`. -/
@[simp]
theorem powerClassUnitsMulEquiv_symm_mk (r : Rˣ) (m : ℤ) :
    (powerClassUnitsMulEquiv R n).symm (QuotientGroup.mk r, .ofAdd (m : ZMod n)) =
      QuotientGroup.mk ((unitsMulEquiv R).symm (r, .ofAdd m)) :=
  (MulEquiv.symm_apply_eq _).2 (powerClassUnitsMulEquiv_mk R n r m).symm

end LaurentPolynomial
