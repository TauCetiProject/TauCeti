/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Power classes of units of Laurent polynomials

Over a domain `R`, every unit of `R[T;T⁻¹]` is a unit monomial `C r * T m`
(`LaurentPolynomial.isUnit_iff`), and the pair `(r, m)` is determined by the unit. So the units
form the group `Rˣ × ℤ` (`LaurentPolynomial.unitsMulEquiv`), and their classes modulo `n`-th powers
form `Rˣ ⧸ (Rˣ)ⁿ × ℤ/n` (`LaurentPolynomial.powerClassUnitsMulEquiv`): the class of `C r * T m`
is the pair of the class of `r` and `m mod n`.

This is the group of units modulo `n`-th powers that the Kummer sequences attach to the
multiplicative group `Spec R[T;T⁻¹]`: over a field `K` it gives
`H¹_fppf(Spec K[T;T⁻¹], μ_n) ≅ Kˣ ⧸ (Kˣ)ⁿ × ℤ/n`, since the Picard group of `K[T;T⁻¹]` is trivial.

## Main declarations

* `LaurentPolynomial.unitsMulEquiv`: `Rˣ × ℤ ≃* R[T;T⁻¹]ˣ`, `(r, m) ↦ C r * T m`.
* `LaurentPolynomial.powerClassUnitsMulEquiv`: the power classes of `R[T;T⁻¹]ˣ` are those of `Rˣ`
  times `ℤ/n`.
-/

public section

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable (R : Type*) [CommRing R] [IsDomain R]

/-- The unit monomial `C r * T m` attached to a unit `r` and an exponent `m`. -/
private noncomputable def unitsHom : Rˣ × Multiplicative ℤ →* (R[T;T⁻¹])ˣ where
  toFun x := ⟨C (x.1 : R) * T x.2.toAdd, C ((x.1⁻¹ : Rˣ) : R) * T (-x.2.toAdd),
    by rw [mul_mul_mul_comm, ← map_mul, ← T_add, Units.mul_inv, add_neg_cancel, T_zero, map_one,
      mul_one],
    by rw [mul_mul_mul_comm, ← map_mul, ← T_add, Units.inv_mul, neg_add_cancel, T_zero, map_one,
      mul_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul, toAdd_mul, T_add]
    ring)

omit [IsDomain R] in
private theorem val_unitsHom (x : Rˣ × Multiplicative ℤ) :
    (unitsHom R x : R[T;T⁻¹]) = C (x.1 : R) * T x.2.toAdd :=
  rfl

private theorem unitsHom_bijective : Function.Bijective (unitsHom R) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun u ↦ ?_⟩
  · have h := congrArg Units.val hx
    rw [val_unitsHom, Units.val_one, ← single_eq_C_mul_T, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.single_inj] at h
    obtain ⟨h₁, h₂⟩ := h.resolve_right fun h ↦ one_ne_zero h.2
    exact Prod.ext (Units.ext h₂) h₁
  · obtain ⟨r, hr, m, hm⟩ := isUnit_iff.1 u.isUnit
    exact ⟨(hr.unit, .ofAdd m), Units.ext (by rw [val_unitsHom]; exact hm)⟩

/-- **The units of a Laurent polynomial ring over a domain** are the unit monomials: the pair of a
unit `r` of `R` and an exponent `m` gives the unit `C r * T m` (`val_unitsMulEquiv_apply`), and
every unit of `R[T;T⁻¹]` arises from exactly one such pair. -/
noncomputable def unitsMulEquiv : Rˣ × Multiplicative ℤ ≃* (R[T;T⁻¹])ˣ :=
  MulEquiv.ofBijective (unitsHom R) (unitsHom_bijective R)

/-- The unit attached to `(r, m)` is the monomial `C r * T m`. -/
@[simp]
theorem val_unitsMulEquiv_apply (x : Rˣ × Multiplicative ℤ) :
    (unitsMulEquiv R x : R[T;T⁻¹]) = C (x.1 : R) * T x.2.toAdd := by
  rw [unitsMulEquiv, MulEquiv.ofBijective_apply, val_unitsHom]

/-- A unit of `R[T;T⁻¹]` is the monomial attached to its pair. -/
theorem C_mul_T_unitsMulEquiv_symm (u : (R[T;T⁻¹])ˣ) :
    (C (((unitsMulEquiv R).symm u).1 : R) * T ((unitsMulEquiv R).symm u).2.toAdd : R[T;T⁻¹]) =
      u := by
  rw [← val_unitsMulEquiv_apply, MulEquiv.apply_symm_apply]

variable (n : ℕ)

/-- The class of a Laurent unit `C r * T m` modulo `n`-th powers, read as the pair of the class of
`r` and `m mod n`. -/
private noncomputable def powerClassUnitsHom :
    (R[T;T⁻¹])ˣ →* TauCeti.powerClassQuotient Rˣ n × Multiplicative (ZMod n) :=
  ((TauCeti.powerClassHom Rˣ n).prodMap (Int.castAddHom (ZMod n)).toMultiplicative).comp
    (unitsMulEquiv R).symm.toMonoidHom

private theorem powerClassUnitsHom_unitsMulEquiv (r : Rˣ) (m : ℤ) :
    powerClassUnitsHom R n (unitsMulEquiv R (r, .ofAdd m)) =
      (QuotientGroup.mk r, .ofAdd (m : ZMod n)) := by
  simp [powerClassUnitsHom, TauCeti.powerClassHom_apply]

private theorem powerClassUnitsHom_pow (x : (R[T;T⁻¹])ˣ) :
    powerClassUnitsHom R n (x ^ n) = 1 := by
  obtain ⟨⟨r, m⟩, rfl⟩ := (unitsMulEquiv R).surjective x
  rw [← map_pow, Prod.pow_mk, ← ofAdd_toAdd m, ← ofAdd_nsmul, powerClassUnitsHom_unitsMulEquiv,
    QuotientGroup.mk_pow, TauCeti.powerClassQuotient_pow_eq_one]
  simp

private theorem ker_powerClassUnitsHom :
    (powerClassUnitsHom R n).ker = TauCeti.powerSubgroup (R[T;T⁻¹])ˣ n := by
  ext u
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨⟨r, m⟩, rfl⟩ := (unitsMulEquiv R).surjective u
    rw [MonoidHom.mem_ker, ← ofAdd_toAdd m, powerClassUnitsHom_unitsMulEquiv, Prod.mk_eq_one,
      QuotientGroup.eq_one_iff, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
    obtain ⟨s, hs⟩ := (TauCeti.mem_powerSubgroup_iff n).1 hu.1
    obtain ⟨k, hk⟩ := hu.2
    refine (TauCeti.mem_powerSubgroup_iff n).2 ⟨unitsMulEquiv R (s, .ofAdd k), ?_⟩
    rw [← map_pow, Prod.pow_mk, hs, ← ofAdd_nsmul, nsmul_eq_mul, ← hk, ofAdd_toAdd]
  · obtain ⟨v, rfl⟩ := (TauCeti.mem_powerSubgroup_iff n).1 hu
    exact powerClassUnitsHom_pow R n v

private theorem powerClassUnitsHom_surjective : Function.Surjective (powerClassUnitsHom R n) := by
  rintro ⟨r, m⟩
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective r
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective m.toAdd
  exact ⟨unitsMulEquiv R (r, .ofAdd m), powerClassUnitsHom_unitsMulEquiv R n r m⟩

/-- **Power classes of Laurent units.** Over a domain `R`, the units of `R[T;T⁻¹]` modulo `n`-th
powers are the units of `R` modulo `n`-th powers times `ℤ/n`: the class of `C r * T m` is the pair
of the class of `r` and `m mod n` (`powerClassUnitsMulEquiv_mk`). -/
noncomputable def powerClassUnitsMulEquiv :
    TauCeti.powerClassQuotient (R[T;T⁻¹])ˣ n ≃*
      TauCeti.powerClassQuotient Rˣ n × Multiplicative (ZMod n) :=
  MulEquiv.ofBijective
    (TauCeti.powerClassLift (powerClassUnitsHom R n) (powerClassUnitsHom_pow R n))
    ⟨(TauCeti.powerClassLift_injective_iff _).2 (ker_powerClassUnitsHom R n), fun y ↦ by
      obtain ⟨x, rfl⟩ := powerClassUnitsHom_surjective R n y
      exact ⟨QuotientGroup.mk x, TauCeti.powerClassLift_mk _ x⟩⟩

/-- The class of the unit `C r * T m` is the pair of the class of `r` and `m mod n`. -/
@[simp]
theorem powerClassUnitsMulEquiv_mk (r : Rˣ) (m : ℤ) :
    powerClassUnitsMulEquiv R n (QuotientGroup.mk (unitsMulEquiv R (r, .ofAdd m))) =
      (QuotientGroup.mk r, .ofAdd (m : ZMod n)) :=
  (TauCeti.powerClassLift_mk _ _).trans (powerClassUnitsHom_unitsMulEquiv R n r m)

end LaurentPolynomial
