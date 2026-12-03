/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.SkewPolynomial.Basic

/-!
# The universal property of skew Laurent operators

For an action of `Multiplicative ℤ` on a semiring `R`, the skew monoid algebra is the
semiring of finite Laurent operators. The generator is a unit and satisfies
`Φ * C r = C (Multiplicative.ofAdd 1 • r) * Φ`. A coefficient homomorphism extends
uniquely once the image of `Φ` is specified as a unit satisfying this single relation.
In particular, the relation for negative powers is a consequence, not additional data.

For a ring automorphism `σ`, supply the action
`MulSemiringAction.compHom R (zpowersHom (RingAut R) σ)` explicitly. This realizes
`R[Φ, Φ⁻¹; σ]` without a second carrier or a competing multiplication. The nonnegative
operators embed by the inclusion of natural exponents in integer exponents. To use this
`SkewPolynomial` API downstream, enable the restricted action with
`attribute [local instance] TauCeti.skewLaurentNatAction`.

The construction uses Mathlib's `SkewMonoidAlgebra.liftNCRingHom` and its native
`SkewPolynomial` carrier.
-/

public section

noncomputable section

open Multiplicative

/-- The natural-number shift action obtained by restricting the integer action.
Enable it with `attribute [local instance] TauCeti.skewLaurentNatAction` before using
`SkewPolynomial.toLaurent` or `RingHom.skewLaurentExtend`. -/
@[instance_reducible]
def TauCeti.skewLaurentNatAction (R : Type*) [Semiring R]
    [MulSemiringAction (Multiplicative ℤ) R] : MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom R (Nat.castAddMonoidHom ℤ).toMultiplicative

attribute [local instance] TauCeti.skewLaurentNatAction

/-- The restricted natural-number action agrees with the integer action. -/
theorem TauCeti.skewLaurentNatAction_smul {R : Type*} [Semiring R]
    [MulSemiringAction (Multiplicative ℤ) R] (n : ℕ) (r : R) :
    (ofAdd n : Multiplicative ℕ) • r = ofAdd (n : ℤ) • r := (rfl)

namespace SkewMonoidAlgebra

variable (R : Type*) [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

/-- The invertible shift in the skew Laurent operator semiring. -/
def shiftUnit : (SkewMonoidAlgebra R (Multiplicative ℤ))ˣ :=
  (of R (Multiplicative ℤ)).toHomUnits (ofAdd 1)

@[simp]
theorem coe_shiftUnit : (shiftUnit R : SkewMonoidAlgebra R (Multiplicative ℤ)) =
    single (ofAdd 1) 1 := (rfl)

@[simp]
theorem coe_shiftUnit_inv : (↑((shiftUnit R)⁻¹) : SkewMonoidAlgebra R (Multiplicative ℤ)) =
    single (ofAdd (-1)) 1 := (rfl)

/-- Integer powers of the shift are the corresponding monomials. -/
@[simp]
theorem coe_shiftUnit_zpow (n : ℤ) :
    ((shiftUnit R ^ n : (SkewMonoidAlgebra R (Multiplicative ℤ))ˣ) :
      SkewMonoidAlgebra R (Multiplicative ℤ)) = single (ofAdd n) 1 := by
  have hn : (ofAdd (1 : ℤ)) ^ n = ofAdd n := by
    apply ofAdd.symm.injective
    simp [toAdd_zpow]
  simpa only [shiftUnit, hn, MonoidHom.coe_toHomUnits, of_apply] using
    congrArg Units.val ((of R (Multiplicative ℤ)).toHomUnits.map_zpow (ofAdd 1) n).symm

/-- The defining skew relation for the invertible shift. -/
theorem shiftUnit_mul_single (r : R) :
    (shiftUnit R : SkewMonoidAlgebra R (Multiplicative ℤ)) * single 1 r =
      single 1 (ofAdd (1 : ℤ) • r) *
        (shiftUnit R : SkewMonoidAlgebra R (Multiplicative ℤ)) := by
  simp [single_mul_single]

end SkewMonoidAlgebra

namespace RingHom

variable {R B : Type*} [Semiring R] [Semiring B]
  [MulSemiringAction (Multiplicative ℤ) R]

/-- The skew relation for an invertible shift implies the relation for its inverse. -/
theorem map_smul_mul_inv (f : R →+* B) (u : Bˣ)
    (h : ∀ r, f (ofAdd (1 : ℤ) • r) * u = u * f r) (r : R) :
    f (ofAdd (-1 : ℤ) • r) * ↑u⁻¹ = ↑u⁻¹ * f r := by
  have hs := h (ofAdd (-1 : ℤ) • r)
  simp only [smul_smul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, one_smul] at hs
  calc
    f (ofAdd (-1 : ℤ) • r) * ↑u⁻¹ =
        ↑u⁻¹ * (↑u * f (ofAdd (-1 : ℤ) • r)) * ↑u⁻¹ := by simp
    _ = ↑u⁻¹ * (f r * ↑u) * ↑u⁻¹ := by rw [← hs]
    _ = ↑u⁻¹ * f r := by simp [mul_assoc]

/-- The skew relation for one invertible shift implies the relation for every integer power. -/
theorem map_smul_mul_zpow (f : R →+* B) (u : Bˣ)
    (h : ∀ r, f (ofAdd (1 : ℤ) • r) * u = u * f r) (n : ℤ) (r : R) :
    f (ofAdd n • r) * ↑(u ^ n) = ↑(u ^ n) * f r := by
  induction n using Int.induction_on generalizing r with
  | zero => simp
  | succ n ih =>
    simp only [zpow_add, Units.val_mul, zpow_one, ofAdd_add, mul_smul]
    calc
      _ = ↑(u ^ (n : ℤ)) * (f (ofAdd (1 : ℤ) • r) * ↑u) := by
        rw [← mul_assoc, ih, mul_assoc]
      _ = _ := by simp only [h, mul_assoc]
  | pred n ih =>
    simp only [sub_eq_add_neg, zpow_add, Units.val_mul, zpow_neg_one, ofAdd_add, mul_smul]
    calc
      _ = ↑(u ^ (-(n : ℤ))) * (f (ofAdd (-1 : ℤ) • r) * ↑u⁻¹) := by
        rw [← mul_assoc, ih, mul_assoc]
      _ = _ := by simp only [f.map_smul_mul_inv u h, mul_assoc]

/-- Extend a coefficient homomorphism to skew Laurent operators by sending the shift to `u`.
Only the skew relation for the generator is required. -/
def skewLaurentLift (f : R →+* B) (u : Bˣ)
    (h : ∀ r, f (ofAdd (1 : ℤ) • r) * u = u * f r) :
    SkewMonoidAlgebra R (Multiplicative ℤ) →+* B :=
  SkewMonoidAlgebra.liftNCRingHom f
    ((Units.coeHom B).comp (zpowersHom Bˣ u))
    (by
      intro r n
      exact f.map_smul_mul_zpow u h n.toAdd r)

@[simp]
theorem skewLaurentLift_single (f : R →+* B) (u : Bˣ) (h) (n : ℤ) (r : R) :
    f.skewLaurentLift u h (SkewMonoidAlgebra.single (ofAdd n) r) =
      f r * ↑(u ^ n) := by
  -- The lift proof is typed using the integer-power formula for the monoid homomorphism.
  -- Applying the evaluation lemma directly permits that definitional identification.
  exact SkewMonoidAlgebra.liftNCRingHom_single f
    ((Units.coeHom B).comp (zpowersHom Bˣ u))
    (fun {r n} ↦ f.map_smul_mul_zpow u h n.toAdd r) (ofAdd n) r

@[simp]
theorem skewLaurentLift_singleOneRingHom (f : R →+* B) (u : Bˣ) (h) (r : R) :
    f.skewLaurentLift u h (SkewMonoidAlgebra.singleOneRingHom r) = f r := by
  simpa [SkewMonoidAlgebra.singleOneRingHom] using f.skewLaurentLift_single u h 0 r


end RingHom

namespace SkewMonoidAlgebra

variable {R B : Type*} [Semiring R] [Semiring B]
  [MulSemiringAction (Multiplicative ℤ) R]

/-- Homomorphisms from skew Laurent operators are determined by the coefficients and the shift.
Agreement on the inverse shift follows automatically. -/
theorem laurent_ringHom_ext {f g : SkewMonoidAlgebra R (Multiplicative ℤ) →+* B}
    (hC : ∀ r, f (single 1 r) = g (single 1 r))
    (hX : f (shiftUnit R) = g (shiftUnit R)) : f = g := by
  have hu : Units.map f.toMonoidHom (shiftUnit R) =
      Units.map g.toMonoidHom (shiftUnit R) := Units.ext hX
  have hn (n : ℤ) : f (single (ofAdd n) 1) = g (single (ofAdd n) 1) := by
    have hh := congrArg (fun v : Bˣ ↦ (↑(v ^ n) : B)) hu
    simp only [← map_zpow, Units.coe_map, coe_shiftUnit_zpow] at hh
    exact hh
  exact ringHom_ext_of hC (fun n ↦ hn n.toAdd)

end SkewMonoidAlgebra

namespace RingHom

open SkewMonoidAlgebra

variable {R B : Type*} [Semiring R] [Semiring B]
  [MulSemiringAction (Multiplicative ℤ) R]

/-- The universal property of skew Laurent operators: the image of the shift is any unit
satisfying the skew relation with the coefficient homomorphism. -/
theorem existsUnique_skewLaurentLift (f : R →+* B) (u : Bˣ)
    (h : ∀ r, f (ofAdd (1 : ℤ) • r) * u = u * f r) :
    ∃! F : SkewMonoidAlgebra R (Multiplicative ℤ) →+* B,
      (∀ r, F (singleOneRingHom r) = f r) ∧ F (shiftUnit R) = u := by
  refine ⟨f.skewLaurentLift u h, ⟨fun r ↦ by simp, by simp⟩, ?_⟩
  intro F hF
  apply laurent_ringHom_ext
  · intro r
    exact (hF.1 r).trans (f.skewLaurentLift_singleOneRingHom u h r).symm
  · simpa only [SkewMonoidAlgebra.coe_shiftUnit, skewLaurentLift_single,
      map_one, zpow_one, one_mul] using hF.2

end RingHom

namespace SkewPolynomial

variable (R : Type*) [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

/-- The nonnegative skew operators, included in the skew Laurent operators. The natural-number
shift action is the restriction of the given integer action. -/
def toLaurent : SkewPolynomial R →+* SkewMonoidAlgebra R (Multiplicative ℤ) :=
  SkewMonoidAlgebra.mapDomainRingHom
    (f := (Nat.castAddMonoidHom ℤ).toMultiplicative) (fun _ _ ↦ rfl)

variable {R}

@[simp]
theorem toLaurent_monomial (n : ℕ) (r : R) :
    toLaurent R (monomial n r) = SkewMonoidAlgebra.single (ofAdd (n : ℤ)) r := by
  rw [monomial_def, toLaurent]
  -- `mapDomainRingHom` has `mapDomain` as its underlying function.
  change SkewMonoidAlgebra.mapDomain (Nat.castAddMonoidHom ℤ).toMultiplicative
      (SkewMonoidAlgebra.single (ofAdd n) r) = _
  rw [SkewMonoidAlgebra.mapDomain_single, AddMonoidHom.coe_toMultiplicative,
    Function.comp_apply, Function.comp_apply, toAdd_ofAdd, Nat.coe_castAddMonoidHom]

@[simp]
theorem toLaurent_C (r : R) :
    toLaurent R (C r) = SkewMonoidAlgebra.singleOneRingHom r := by
  rw [← monomial_zero_left, toLaurent_monomial]
  simp [SkewMonoidAlgebra.singleOneRingHom]

@[simp]
theorem toLaurent_X : toLaurent R X = SkewMonoidAlgebra.shiftUnit R := by
  rw [← monomial_one_one_eq_X, toLaurent_monomial, SkewMonoidAlgebra.coe_shiftUnit, Nat.cast_one]

/-- The inclusion of skew polynomials into skew Laurent operators is injective. -/
theorem toLaurent_injective : Function.Injective (toLaurent R) := by
  intro p q hpq
  apply SkewMonoidAlgebra.coeff_injective
  apply Finsupp.mapDomain_injective
    (f := (Nat.castAddMonoidHom ℤ).toMultiplicative) (fun _ _ h ↦ Int.natCast_inj.mp h)
  exact congrArg SkewMonoidAlgebra.coeff hpq

end SkewPolynomial

namespace RingHom

open SkewPolynomial

variable {R B : Type*} [Semiring R] [Semiring B]
  [MulSemiringAction (Multiplicative ℤ) R]

/-- Extend a skew-polynomial homomorphism to Laurent operators, sending the shift to `u`. -/
def skewLaurentExtend (f : SkewPolynomial R →+* B) (u : Bˣ) (hu : f X = u) :
    SkewMonoidAlgebra R (Multiplicative ℤ) →+* B :=
  (f.comp CRingHom).skewLaurentLift u (by
    intro r
    have hrel : X * C r = C (ofAdd (1 : ℤ) • r) * X := by
      simp only [← monomial_zero_left, X_mul_monomial, monomial_mul_X,
        MulSemiringAction.toRingHom_apply, TauCeti.skewLaurentNatAction_smul, Nat.cast_one]
    simpa only [RingHom.comp_apply, CRingHom_eq_C, map_mul, hu] using
      (congrArg f hrel).symm)

@[simp]
theorem skewLaurentExtend_single (f : SkewPolynomial R →+* B) (u : Bˣ)
    (hu : f X = u) (n : ℤ) (r : R) :
    f.skewLaurentExtend u hu (SkewMonoidAlgebra.single (ofAdd n) r) =
      f (C r) * ↑(u ^ n) := by
  rw [skewLaurentExtend, skewLaurentLift_single, RingHom.comp_apply, CRingHom_eq_C]

@[simp]
theorem skewLaurentExtend_comp_toLaurent (f : SkewPolynomial R →+* B) (u : Bˣ)
    (hu : f X = u) : (f.skewLaurentExtend u hu).comp (toLaurent R) = f := by
  have hm (n : ℕ) (r : R) :
      f.skewLaurentExtend u hu (toLaurent R (monomial n r)) = f (monomial n r) := by
    rw [toLaurent_monomial, skewLaurentExtend_single, ← C_mul_X_pow_eq_monomial, map_mul,
      map_pow, hu, zpow_natCast, Units.val_pow_eq_pow_val]
  apply RingHom.toAddMonoidHom_injective
  apply SkewMonoidAlgebra.addHom_ext
  intro n r
  -- Identify native monomials using the public skew-polynomial API.
  simpa only [monomial_def, ofAdd_toAdd, RingHom.comp_apply,
    AddMonoidHom.coe_ofClass] using hm n.toAdd r

@[simp]
theorem skewLaurentExtend_toLaurent (f : SkewPolynomial R →+* B) (u : Bˣ)
    (hu : f X = u) (p : SkewPolynomial R) :
    f.skewLaurentExtend u hu (toLaurent R p) = f p :=
  RingHom.congr_fun (f.skewLaurentExtend_comp_toLaurent u hu) p

/-- A homomorphism on skew polynomials extends uniquely to skew Laurent operators if its
value on `X` is a unit. This is the universal property of adjoining the inverse shift. -/
theorem existsUnique_skewLaurent_extension (f : SkewPolynomial R →+* B) (u : Bˣ)
    (hu : f X = u) :
    ∃! F : SkewMonoidAlgebra R (Multiplicative ℤ) →+* B,
      F.comp (toLaurent R) = f := by
  refine ⟨f.skewLaurentExtend u hu, f.skewLaurentExtend_comp_toLaurent u hu, ?_⟩
  intro G hG
  have heq := hG.trans (f.skewLaurentExtend_comp_toLaurent u hu).symm
  apply SkewMonoidAlgebra.laurent_ringHom_ext
  · intro r
    have h := RingHom.congr_fun heq (C r)
    simp only [RingHom.comp_apply, toLaurent_C] at h
    exact h
  · simpa only [RingHom.comp_apply, toLaurent_X] using RingHom.congr_fun heq X

/-- A skew-polynomial homomorphism extends to Laurent operators exactly when the shift has
invertible image. -/
theorem exists_skewLaurent_extension_iff (f : SkewPolynomial R →+* B) :
    (∃ F : SkewMonoidAlgebra R (Multiplicative ℤ) →+* B,
      F.comp (toLaurent R) = f) ↔ IsUnit (f X) := by
  constructor
  · rintro ⟨F, hF⟩
    have h := (SkewMonoidAlgebra.shiftUnit R).isUnit.map F
    rw [← hF, RingHom.comp_apply, toLaurent_X]
    exact h
  · rintro ⟨u, hu⟩
    exact (existsUnique_skewLaurent_extension f u hu.symm).exists

end RingHom
