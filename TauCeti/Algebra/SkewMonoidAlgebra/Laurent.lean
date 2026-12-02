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
operators embed by the inclusion of natural exponents in integer exponents.

The construction uses Mathlib's `SkewMonoidAlgebra.liftNCRingHom` and its native
`SkewPolynomial` carrier.
-/

public section

noncomputable section

open Multiplicative

/-- The natural-number shift action obtained by restricting the integer action. It is installed
only locally, so an independently supplied action on skew polynomials is not overridden. -/
local instance TauCeti.skewLaurentNatAction (R : Type*) [Semiring R]
    [MulSemiringAction (Multiplicative ℤ) R] : MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom R (Nat.castAddMonoidHom ℤ).toMultiplicative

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

/-- The skew relation for one invertible shift implies the relation for every integer power. -/
theorem map_smul_mul_zpow (f : R →+* B) (u : Bˣ)
    (h : ∀ r, f (ofAdd (1 : ℤ) • r) * u = u * f r) (n : ℤ) (r : R) :
    f (ofAdd n • r) * ↑(u ^ n) = ↑(u ^ n) * f r := by
  induction n using Int.induction_on generalizing r with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, Units.val_mul, zpow_one, ofAdd_add, mul_smul,
      ← mul_assoc, ih, mul_assoc, h, mul_assoc]
  | pred n ih =>
    have hinv (s : R) : f (ofAdd (-1 : ℤ) • s) * ↑u⁻¹ = ↑u⁻¹ * f s := by
      have hs := h (ofAdd (-1 : ℤ) • s)
      simp only [smul_smul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, one_smul] at hs
      calc
        f (ofAdd (-1 : ℤ) • s) * ↑u⁻¹ =
            ↑u⁻¹ * (↑u * f (ofAdd (-1 : ℤ) • s)) * ↑u⁻¹ := by simp
        _ = ↑u⁻¹ * (f s * ↑u) * ↑u⁻¹ := by rw [← hs]
        _ = ↑u⁻¹ * f s := by simp [mul_assoc]
    rw [sub_eq_add_neg, zpow_add, Units.val_mul, zpow_neg_one, ofAdd_add, mul_smul,
      ← mul_assoc, ih, mul_assoc, hinv, mul_assoc]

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
  apply RingHom.toAddMonoidHom_injective
  apply addHom_ext
  intro n r
  have hs : single n r = single 1 r * single n (1 : R) := by
    simp [single_mul_single]
  -- The additive projections of the ring homomorphisms have the same evaluation function.
  calc
    f (single n r) = f (single 1 r) * f (single n 1) := by rw [hs, map_mul]
    _ = g (single 1 r) * g (single n 1) := congrArg₂ (· * ·) (hC r) (hn n.toAdd)
    _ = g (single n r) := by rw [← map_mul, ← hs]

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
    toLaurent R (monomial n r) = SkewMonoidAlgebra.single (ofAdd (n : ℤ)) r :=
  SkewMonoidAlgebra.mapDomain_single

@[simp]
theorem toLaurent_C (r : R) :
    toLaurent R (C r) = SkewMonoidAlgebra.singleOneRingHom r :=
  toLaurent_monomial 0 r

@[simp]
theorem toLaurent_X : toLaurent R X = SkewMonoidAlgebra.shiftUnit R :=
  toLaurent_monomial 1 1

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

/-- A homomorphism on skew polynomials extends uniquely to skew Laurent operators if its
value on `X` is a unit. This is the universal property of adjoining the inverse shift. -/
theorem existsUnique_skewLaurent_extension (f : SkewPolynomial R →+* B) (u : Bˣ)
    (hu : f X = u) :
    ∃! F : SkewMonoidAlgebra R (Multiplicative ℤ) →+* B,
      F.comp (toLaurent R) = f := by
  let c : R →+* B := f.comp CRingHom
  have hc : ∀ r, c (ofAdd (1 : ℤ) • r) * u = u * c r := by
    intro r
    have hrel : X * C r = C (ofAdd (1 : ℤ) • r) * X := by
      rw [X, monomial_mul_C]
      have hφ : φ r = ofAdd (1 : ℤ) • r := rfl
      simpa only [one_mul, Function.iterate_one, hφ, X] using
        (C_mul_X_eq_monomial (a := ofAdd (1 : ℤ) • r)).symm
    -- The restricted natural-number action agrees with the integer action at the generator.
    simpa only [map_mul, hu, c, RingHom.comp_apply, CRingHom_eq_C] using
      (congrArg f hrel).symm
  obtain ⟨F, hF, huniq⟩ := RingHom.existsUnique_skewLaurentLift c u hc
  have hext : F.comp (toLaurent R) = f := by
    apply RingHom.toAddMonoidHom_injective
    apply SkewMonoidAlgebra.addHom_ext
    intro n r
    have hmon := C_mul_X_pow_eq_monomial (R := R) (a := r) (n := n.toAdd)
    -- Monomials in the two native presentations have the same carrier by definition.
    calc
      F (toLaurent R (monomial n.toAdd r)) =
          F (toLaurent R (C r * X ^ n.toAdd)) := congrArg (F ∘ toLaurent R) hmon.symm
      _ = f (C r * X ^ n.toAdd) := by
        simp only [map_mul, map_pow, toLaurent_C, toLaurent_X, hF.1, hF.2,
          c, RingHom.comp_apply, CRingHom_eq_C, hu]
      _ = f (monomial n.toAdd r) := congrArg f hmon
  refine ⟨F, hext, ?_⟩
  intro G hG
  apply huniq
  constructor
  · intro r
    have h := RingHom.congr_fun hG (C r)
    simpa only [RingHom.comp_apply, toLaurent_C, c, CRingHom_eq_C] using h
  · have h := RingHom.congr_fun hG X
    simpa [hu] using h

/-- A skew-polynomial homomorphism extends to Laurent operators exactly when the shift has
invertible image. -/
theorem exists_skewLaurent_extension_iff (f : SkewPolynomial R →+* B) :
    (∃ F : SkewMonoidAlgebra R (Multiplicative ℤ) →+* B,
      F.comp (toLaurent R) = f) ↔ IsUnit (f X) := by
  constructor
  · rintro ⟨F, hF⟩
    have h := (SkewMonoidAlgebra.shiftUnit R).isUnit.map F
    simpa only [← toLaurent_X, ← RingHom.comp_apply, hF] using h
  · rintro ⟨u, hu⟩
    exact (existsUnique_skewLaurent_extension f u hu.symm).exists

end RingHom
