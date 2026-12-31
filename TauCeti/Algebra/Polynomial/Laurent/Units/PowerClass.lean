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

Over a reduced ring `R` with connected spectrum, every unit of `R[T;T⁻¹]` is a unit monomial
`C r * T m`: one coefficient is a unit and the others are nilpotent
(`LaurentPolynomial.exists_isUnit_coeff_of_isUnit`), hence zero. The pair `(r, m)` is determined by
the unit. So the units form the group `Rˣ × ℤ` (`LaurentPolynomial.unitsMulEquiv`), with `(1, 1)`
the generic unit `T`, and their classes modulo `n`-th powers form `Rˣ ⧸ (Rˣ)ⁿ × ℤ/n`
(`LaurentPolynomial.powerClassUnitsMulEquiv`): the class of `C r * T m` is the pair of the class of
`r` and `m mod n`.

This is the group of units modulo `n`-th powers that the Kummer sequences attach to the
multiplicative group `Spec R[T;T⁻¹]`: over a field `K` and for `n ≠ 0` it gives
`H¹_fppf(Spec K[T;T⁻¹], μ_n) ≅ Kˣ ⧸ (Kˣ)ⁿ × ℤ/n`, since the Picard group of `K[T;T⁻¹]` is trivial.

## Main declarations

* `LaurentPolynomial.unitsMulEquiv`: `Rˣ × ℤ ≃* R[T;T⁻¹]ˣ`, `(r, m) ↦ C r * T m`.
* `LaurentPolynomial.powerClassUnitsMulEquiv`: the power classes of `R[T;T⁻¹]ˣ` are those of `Rˣ`
  times `ℤ/n`.
-/

public section

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable (R : Type*) [CommRing R] [IsReduced R] [ConnectedSpace (PrimeSpectrum R)]

/-- The unit monomial `C r * T m` attached to a unit `r` and an exponent `m`, as the product of the
constant unit `r` and the `m`-th power of the generic unit `T`. -/
private noncomputable def unitsHom : Rˣ × Multiplicative ℤ →* (R[T;T⁻¹])ˣ :=
  (Units.map (C : R →+* R[T;T⁻¹]).toMonoidHom).coprod (zpowersHom _ (genericUnit R))

omit [IsReduced R] [ConnectedSpace (PrimeSpectrum R)] in
private theorem val_unitsHom (x : Rˣ × Multiplicative ℤ) :
    (unitsHom R x : R[T;T⁻¹]) = C (x.1 : R) * T x.2.toAdd := by
  rw [unitsHom, MonoidHom.coprod_apply, zpowersHom_apply, Units.val_mul, Units.coe_map,
    genericUnit_zpow_val, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

private theorem unitsHom_bijective : Function.Bijective (unitsHom R) := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.1 inferInstance
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun u ↦ ?_⟩
  · have h := congrArg Units.val hx
    rw [val_unitsHom, Units.val_one, ← single_eq_C_mul_T, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.single_inj] at h
    obtain ⟨h₁, h₂⟩ := h.resolve_right fun h ↦ one_ne_zero h.2
    exact Prod.ext (Units.ext h₂) (toAdd_eq_zero.1 h₁)
  · obtain ⟨m, hm, hnil⟩ := exists_isUnit_coeff_of_isUnit (u : R[T;T⁻¹]) u.isUnit
    refine ⟨(hm.unit, .ofAdd m), Units.ext ?_⟩
    rw [val_unitsHom, IsUnit.unit_spec, toAdd_ofAdd, ← single_eq_C_mul_T]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · exact ((hnil i h).eq_zero).symm

/-- **The units of a Laurent polynomial ring over a reduced ring with connected spectrum** are the
unit monomials: the pair of a unit `r` of `R` and an exponent `m` gives the unit `C r * T m`
(`val_unitsMulEquiv_apply`), and every unit of `R[T;T⁻¹]` arises from exactly one such pair. -/
noncomputable def unitsMulEquiv : Rˣ × Multiplicative ℤ ≃* (R[T;T⁻¹])ˣ :=
  MulEquiv.ofBijective (unitsHom R) (unitsHom_bijective R)

/-- The unit attached to `(r, m)` is the monomial `C r * T m`. -/
@[simp]
theorem val_unitsMulEquiv_apply (x : Rˣ × Multiplicative ℤ) :
    (unitsMulEquiv R x : R[T;T⁻¹]) = C (x.1 : R) * T x.2.toAdd := by
  rw [unitsMulEquiv, MulEquiv.ofBijective_apply, val_unitsHom]

/-- The unit attached to `(1, m)` is the `m`-th power of the generic unit `T`. -/
@[simp]
theorem unitsMulEquiv_one_ofAdd (m : ℤ) : unitsMulEquiv R (1, .ofAdd m) = genericUnit R ^ m :=
  Units.ext (by rw [val_unitsMulEquiv_apply, genericUnit_zpow_val, Units.val_one, map_one,
    one_mul, toAdd_ofAdd])

/-- A unit of `R[T;T⁻¹]` is the monomial attached to its pair. -/
@[simp]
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
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective m.toAdd
  exact ⟨unitsMulEquiv R (r, .ofAdd k), by rw [powerClassUnitsHom_unitsMulEquiv, hk, ofAdd_toAdd]⟩

private theorem powerClassLift_powerClassUnitsHom_bijective :
    Function.Bijective
      (TauCeti.powerClassLift (powerClassUnitsHom R n) (powerClassUnitsHom_pow R n)) :=
  ⟨(TauCeti.powerClassLift_injective_iff _).2 (ker_powerClassUnitsHom R n), fun y ↦ by
    obtain ⟨x, rfl⟩ := powerClassUnitsHom_surjective R n y
    exact ⟨QuotientGroup.mk x, TauCeti.powerClassLift_mk _ x⟩⟩

/-- **Power classes of Laurent units.** Over a reduced ring `R` with connected spectrum, the units
of `R[T;T⁻¹]` modulo `n`-th powers are the units of `R` modulo `n`-th powers times `ℤ/n`: the class
of `C r * T m` is the pair of the class of `r` and `m mod n` (`powerClassUnitsMulEquiv_mk`). -/
noncomputable def powerClassUnitsMulEquiv :
    TauCeti.powerClassQuotient (R[T;T⁻¹])ˣ n ≃*
      TauCeti.powerClassQuotient Rˣ n × Multiplicative (ZMod n) :=
  MulEquiv.ofBijective _ (powerClassLift_powerClassUnitsHom_bijective R n)

/-- The class of the unit `C r * T m` is the pair of the class of `r` and `m mod n`. -/
@[simp]
theorem powerClassUnitsMulEquiv_mk (r : Rˣ) (m : ℤ) :
    powerClassUnitsMulEquiv R n (QuotientGroup.mk (unitsMulEquiv R (r, .ofAdd m))) =
      (QuotientGroup.mk r, .ofAdd (m : ZMod n)) := by
  rw [powerClassUnitsMulEquiv, MulEquiv.ofBijective_apply, TauCeti.powerClassLift_mk,
    powerClassUnitsHom_unitsMulEquiv]

/-- The class of the generic unit `T` is the pair of the trivial class and `1 mod n`. -/
@[simp]
theorem powerClassUnitsMulEquiv_mk_genericUnit :
    powerClassUnitsMulEquiv R n (QuotientGroup.mk (genericUnit R)) = (1, .ofAdd 1) := by
  rw [← zpow_one (genericUnit R), ← unitsMulEquiv_one_ofAdd, powerClassUnitsMulEquiv_mk,
    QuotientGroup.mk_one, Int.cast_one]

/-- The inverse equivalence sends the pair of the class of `r` and `m mod n` to the class of the
unit `C r * T m`. -/
@[simp]
theorem powerClassUnitsMulEquiv_symm_mk (r : Rˣ) (m : ℤ) :
    (powerClassUnitsMulEquiv R n).symm (QuotientGroup.mk r, .ofAdd (m : ZMod n)) =
      QuotientGroup.mk (unitsMulEquiv R (r, .ofAdd m)) :=
  (MulEquiv.symm_apply_eq _).2 (powerClassUnitsMulEquiv_mk R n r m).symm

end LaurentPolynomial
