/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.SkewPolynomial.Basic
import TauCeti.Data.Nat.Cast.Basic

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
@[simp]
theorem TauCeti.skewLaurentNatAction_smul {R : Type*} [Semiring R]
    [MulSemiringAction (Multiplicative ℤ) R] (n : ℕ) (r : R) :
    (ofAdd n : Multiplicative ℕ) • r = ofAdd (n : ℤ) • r := by
  simpa only [AddMonoidHom.toMultiplicative_apply_apply, Nat.coe_castAddMonoidHom,
    toAdd_ofAdd] using
    MulAction.compHom_smul_def (Nat.castAddMonoidHom ℤ).toMultiplicative (ofAdd n) r

namespace SkewMonoidAlgebra

variable (R : Type*) [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

/-- The invertible shift in the skew Laurent operator semiring. -/
def shiftUnit : (SkewMonoidAlgebra R (Multiplicative ℤ))ˣ :=
  (of R (Multiplicative ℤ)).toHomUnits (ofAdd 1)

@[simp]
theorem coe_shiftUnit : (shiftUnit R : SkewMonoidAlgebra R (Multiplicative ℤ)) =
    single (ofAdd 1) 1 := by
  simp only [shiftUnit, MonoidHom.coe_toHomUnits, of_apply]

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

@[simp]
theorem coe_shiftUnit_inv : (↑((shiftUnit R)⁻¹) : SkewMonoidAlgebra R (Multiplicative ℤ)) =
    single (ofAdd (-1)) 1 := by
  simpa only [zpow_neg_one] using coe_shiftUnit_zpow R (-1)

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
theorem skewLaurent_rel_inv (f : R →+* B) (u : Bˣ)
    (h : ∀ r, f (ofAdd (1 : ℤ) • r) * u = u * f r) (r : R) :
    f (ofAdd (-1 : ℤ) • r) * ↑u⁻¹ = ↑u⁻¹ * f r := by
  have hs := h (ofAdd (-1 : ℤ) • r)
  simp only [smul_smul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, one_smul] at hs
  exact (SemiconjBy.units_inv_symm_left (a := u) hs.symm).eq.symm

/-- The skew relation for one invertible shift implies the relation for every integer power. -/
theorem skewLaurent_rel_zpow (f : R →+* B) (u : Bˣ)
    (h : ∀ r, f (ofAdd (1 : ℤ) • r) * u = u * f r) (n : ℤ) (r : R) :
    f (ofAdd n • r) * ↑(u ^ n) = ↑(u ^ n) * f r := by
  have hadd {m k : ℤ}
      (hm : ∀ r, f (ofAdd m • r) * ↑(u ^ m) = ↑(u ^ m) * f r)
      (hk : ∀ r, f (ofAdd k • r) * ↑(u ^ k) = ↑(u ^ k) * f r) (r : R) :
      f (ofAdd (m + k) • r) * ↑(u ^ (m + k)) = ↑(u ^ (m + k)) * f r := by
    simpa only [ofAdd_add, mul_smul, zpow_add, Units.val_mul] using
      (SemiconjBy.mul_left (hm (ofAdd k • r)).symm (hk r).symm).eq.symm
  induction n using Int.induction_on generalizing r with
  | zero => simp
  | succ n ih =>
    exact hadd ih (by simpa only [zpow_one] using h) r
  | pred n ih =>
    rw [sub_eq_add_neg]
    exact hadd ih (by simpa only [zpow_neg_one] using f.skewLaurent_rel_inv u h) r

/-- Extend a coefficient homomorphism to skew Laurent operators by sending the shift to `u`.
Only the skew relation for the generator is required. -/
def skewLaurentLift (f : R →+* B) (u : Bˣ)
    (h : ∀ r, f (ofAdd (1 : ℤ) • r) * u = u * f r) :
    SkewMonoidAlgebra R (Multiplicative ℤ) →+* B :=
  SkewMonoidAlgebra.liftNCRingHom f
    ((Units.coeHom B).comp (zpowersHom Bˣ u))
    (by
      intro r n
      simpa only [MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply, ofAdd_toAdd] using
        f.skewLaurent_rel_zpow u h n.toAdd r)

@[simp]
theorem skewLaurentLift_single (f : R →+* B) (u : Bˣ) (h) (n : Multiplicative ℤ) (r : R) :
    f.skewLaurentLift u h (SkewMonoidAlgebra.single n r) =
      f r * ↑(u ^ n.toAdd) := by
  unfold skewLaurentLift
  generalize_proofs h_comm
  simp only [SkewMonoidAlgebra.liftNCRingHom_single f _ h_comm, MonoidHom.comp_apply,
    Units.coeHom_apply, zpowersHom_apply]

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
      Units.map g.toMonoidHom (shiftUnit R) := by
    apply Units.ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    exact hX
  have hn (n : ℤ) : f (single (ofAdd n) 1) = g (single (ofAdd n) 1) := by
    have hh := congrArg (fun v : Bˣ ↦ (↑(v ^ n) : B)) hu
    simp only [← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      coe_shiftUnit_zpow] at hh
    exact hh
  exact ringHom_ext_of hC (fun n ↦ by simpa only [ofAdd_toAdd] using hn n.toAdd)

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
      (∀ r, F (single 1 r) = f r) ∧ F (shiftUnit R) = u := by
  have hshift : f.skewLaurentLift u h (shiftUnit R) = (u : B) := by simp
  refine ⟨f.skewLaurentLift u h, ⟨fun r ↦ by simp, hshift⟩, ?_⟩
  intro F hF
  apply laurent_ringHom_ext
  · simpa using hF.1
  · exact hF.2.trans hshift.symm

end RingHom

namespace SkewPolynomial

variable (R : Type*) [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

/-- The nonnegative skew operators, included in the skew Laurent operators. The natural-number
shift action is the restriction of the given integer action. -/
def toLaurent : SkewPolynomial R →+* SkewMonoidAlgebra R (Multiplicative ℤ) :=
  SkewMonoidAlgebra.mapDomainRingHom
    (f := (Nat.castAddMonoidHom ℤ).toMultiplicative) (by
      intro n r
      simpa only [AddMonoidHom.toMultiplicative_apply_apply, Nat.coe_castAddMonoidHom,
        ofAdd_toAdd] using TauCeti.skewLaurentNatAction_smul n.toAdd r)

variable {R}

/-- The inclusion of skew polynomials into skew Laurent operators acts by `mapDomain`
along the inclusion `ℕ → ℤ`. -/
theorem toLaurent_apply (p : SkewPolynomial R) :
    toLaurent R p = SkewMonoidAlgebra.mapDomain (Nat.castAddMonoidHom ℤ).toMultiplicative p := by
  unfold toLaurent
  rfl

@[simp]
theorem toLaurent_monomial (n : ℕ) (r : R) :
    toLaurent R (monomial n r) = SkewMonoidAlgebra.single (ofAdd (n : ℤ)) r := by
  simp only [monomial_def, toLaurent_apply, SkewMonoidAlgebra.mapDomain_single,
    AddMonoidHom.toMultiplicative_apply_apply, Nat.coe_castAddMonoidHom, toAdd_ofAdd]

@[simp]
theorem toLaurent_C (r : R) :
    toLaurent R (C r) = SkewMonoidAlgebra.single 1 r := by
  rw [← monomial_zero_left, toLaurent_monomial, Nat.cast_zero, ofAdd_zero]

@[simp]
theorem toLaurent_X : toLaurent R X = SkewMonoidAlgebra.shiftUnit R := by
  rw [← monomial_one_one_eq_X, toLaurent_monomial, SkewMonoidAlgebra.coe_shiftUnit, Nat.cast_one]

/-- Including a skew polynomial preserves its coefficients at natural exponents. -/
@[simp]
theorem coeff_toLaurent_natCast (p : SkewPolynomial R) (n : ℕ) :
    (toLaurent R p).coeff (ofAdd (n : ℤ)) = p.coeff n := by
  simpa only [toLaurent_apply, SkewMonoidAlgebra.coeff_mapDomain_apply, coeff,
    AddMonoidHom.toMultiplicative_apply_apply, Nat.coe_castAddMonoidHom, toAdd_ofAdd] using
    Finsupp.mapDomain_apply_of_injective
      (Nat.castAddMonoidHom_toMultiplicative_injective ℤ) (SkewMonoidAlgebra.coeff p) (ofAdd n)

/-- The inclusion of skew polynomials into skew Laurent operators is injective. -/
theorem toLaurent_injective : Function.Injective (toLaurent R) := by
  intro p q hpq
  apply SkewPolynomial.ext
  intro n
  simpa only [coeff_toLaurent_natCast] using congrArg (fun l ↦ l.coeff (ofAdd (n : ℤ))) hpq

/-- A skew Laurent operator comes from a skew polynomial exactly when all its coefficients at
negative exponents vanish. -/
theorem mem_range_toLaurent_iff (p : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    p ∈ Set.range (toLaurent R) ↔ ∀ n : ℤ, n < 0 → p.coeff (ofAdd n) = 0 := by
  have hrange : p ∈ Set.range (toLaurent R) ↔
      p.coeff ∈ Set.range (Finsupp.mapDomain (Nat.castAddMonoidHom ℤ).toMultiplicative) := by
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨SkewMonoidAlgebra.coeff q, by rw [toLaurent_apply,
        SkewMonoidAlgebra.coeff_mapDomain_apply]⟩
    · rintro ⟨q, hq⟩
      refine ⟨SkewMonoidAlgebra.ofCoeff q, SkewMonoidAlgebra.coeff_injective ?_⟩
      simpa only [toLaurent_apply, SkewMonoidAlgebra.coeff_mapDomain_apply,
        SkewMonoidAlgebra.coeff_ofCoeff] using hq
  rw [hrange, Finsupp.mem_range_mapDomain_iff _ (Nat.castAddMonoidHom_toMultiplicative_injective ℤ)]
  refine ofAdd.symm.forall_congr_left.trans (forall_congr' fun n ↦ imp_congr_left ?_)
  rw [Equiv.symm_symm, not_iff_comm, not_lt]
  constructor
  · intro hn
    exact ⟨ofAdd n.toNat, by simp only [AddMonoidHom.toMultiplicative_apply_apply,
      Nat.coe_castAddMonoidHom, toAdd_ofAdd, Int.toNat_of_nonneg hn]⟩
  · rintro ⟨m, hm⟩
    simp only [AddMonoidHom.toMultiplicative_apply_apply, Nat.coe_castAddMonoidHom] at hm
    exact ofAdd.injective hm ▸ Int.natCast_nonneg _

/-- Negative-exponent coefficients of an included skew polynomial vanish. -/
@[simp]
theorem coeff_toLaurent_eq_zero_of_neg (p : SkewPolynomial R) {n : ℤ} (hn : n < 0) :
    (toLaurent R p).coeff (ofAdd n) = 0 :=
  (mem_range_toLaurent_iff (toLaurent R p)).mp ⟨p, rfl⟩ n hn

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
    (hu : f X = u) (n : Multiplicative ℤ) (r : R) :
    f.skewLaurentExtend u hu (SkewMonoidAlgebra.single n r) =
      f (C r) * ↑(u ^ n.toAdd) := by
  rw [skewLaurentExtend, skewLaurentLift_single, RingHom.comp_apply, CRingHom_eq_C]

@[simp]
theorem skewLaurentExtend_comp_toLaurent (f : SkewPolynomial R →+* B) (u : Bˣ)
    (hu : f X = u) : (f.skewLaurentExtend u hu).comp (toLaurent R) = f := by
  have hm (n : ℕ) (r : R) :
      f.skewLaurentExtend u hu (toLaurent R (monomial n r)) = f (monomial n r) := by
    rw [toLaurent_monomial]
    simp [← C_mul_X_pow_eq_monomial, hu]
  apply RingHom.toAddMonoidHom_injective
  apply SkewPolynomial.addHom_ext
  intro n r
  simpa only [AddMonoidHom.coe_ofClass, RingHom.comp_apply] using hm n r

/-- Evaluate the extension on an included polynomial before simplifying the inclusion. -/
@[simp↓]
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

namespace RingEquiv

open Multiplicative

/-- The integer-power `MulSemiringAction` of `Multiplicative ℤ` on `R` induced by a ring
automorphism `σ`, where `ofAdd n` acts by `σ ^ n`. This is not a global instance because it
depends on `σ`. -/
abbrev zpowersMulSemiringAction {R : Type*} [Semiring R] (σ : R ≃+* R) :
    MulSemiringAction (Multiplicative ℤ) R :=
  MulSemiringAction.compHom R (zpowersHom (RingAut R) σ)

/-- In `σ.zpowersMulSemiringAction`, `ofAdd n` acts by `σ ^ n`. -/
@[simp]
theorem zpowersMulSemiringAction_smul {R : Type*} [Semiring R] (σ : R ≃+* R) (n : ℤ) (r : R) :
    letI := σ.zpowersMulSemiringAction
    (ofAdd n : Multiplicative ℤ) • r = (σ ^ n) r := by
  let := σ.zpowersMulSemiringAction
  exact (MulAction.compHom_smul_def (zpowersHom (RingAut R) σ) (ofAdd n) r).trans
    (by simp [zpowersHom_apply])

/-- In `σ.zpowersMulSemiringAction`, `ofAdd 1` acts by `σ`. -/
theorem zpowersMulSemiringAction_smul_one {R : Type*} [Semiring R] (σ : R ≃+* R) (r : R) :
    letI := σ.zpowersMulSemiringAction
    (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r := by
  simpa only [zpow_one] using zpowersMulSemiringAction_smul σ 1 r

/-- In `σ.zpowersMulSemiringAction`, `ofAdd (-1)` acts by `σ.symm`. -/
theorem zpowersMulSemiringAction_smul_neg_one {R : Type*} [Semiring R] (σ : R ≃+* R) (r : R) :
    letI := σ.zpowersMulSemiringAction
    (ofAdd (-1 : ℤ) : Multiplicative ℤ) • r = σ.symm r :=
  (zpowersMulSemiringAction_smul σ (-1) r).trans (by rw [zpow_neg_one]; rfl)

/-- When a ring automorphism fixes the image of a commutative scalar ring `k`, the induced
integer-power action commutes with `k`-scalar multiplication, making `R[Φ, Φ⁻¹; σ]` a
`k`-algebra. -/
theorem smulCommClass_zpowersMulSemiringAction {k R : Type*} [CommSemiring k] [Semiring R]
    [Algebra k R] (σ : R ≃+* R) (h : ∀ c : k, σ (algebraMap k R c) = algebraMap k R c) :
    letI := σ.zpowersMulSemiringAction
    SMulCommClass (Multiplicative ℤ) k R := by
  let := σ.zpowersMulSemiringAction
  refine ⟨fun n c r ↦ ?_⟩
  obtain ⟨n, rfl⟩ := ofAdd.surjective n
  rw [zpowersMulSemiringAction_smul, zpowersMulSemiringAction_smul, Algebra.smul_def,
    Algebra.smul_def, map_mul]
  congr 1
  have hsymm (c : k) : σ.symm (algebraMap k R c) = algebraMap k R c :=
    σ.injective ((σ.apply_symm_apply _).trans (h c).symm)
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, RingAut.mul_apply, h c, ih]
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, RingAut.mul_apply]
    have hsymm_eq : (σ⁻¹ : RingAut R) (algebraMap k R c) = algebraMap k R c := hsymm c
    rw [hsymm_eq, ih]

end RingEquiv

namespace AlgEquiv

/-- The integer-power action of a `k`-algebra automorphism commutes with the base scalars `k`. -/
theorem smulCommClass_zpowersMulSemiringAction {k R : Type*} [CommSemiring k] [Semiring R]
    [Algebra k R] (σ : R ≃ₐ[k] R) :
    letI := σ.toRingEquiv.zpowersMulSemiringAction
    SMulCommClass (Multiplicative ℤ) k R :=
  RingEquiv.smulCommClass_zpowersMulSemiringAction σ.toRingEquiv σ.commutes

end AlgEquiv

namespace SkewMonoidAlgebra

section Reversal

variable {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
  [MulSemiringAction (Multiplicative ℤ) R₁] [MulSemiringAction (Multiplicative ℤ) R₂]

private theorem singleOneRingHom_apply_eq {R G : Type*} [Semiring R] [Monoid G]
    [MulSemiringAction G R] (r : R) :
    (singleOneRingHom : R →+* SkewMonoidAlgebra R G) r = single 1 r := rfl

private def laurentReverseHom (e : R₁ ≃+* R₂)
    (he : ∀ r, e (ofAdd (1 : ℤ) • r) = ofAdd (-1 : ℤ) • e r) :
    SkewMonoidAlgebra R₁ (Multiplicative ℤ) →+* SkewMonoidAlgebra R₂ (Multiplicative ℤ) :=
  (singleOneRingHom.comp e.toRingHom).skewLaurentLift (shiftUnit R₂)⁻¹ fun r ↦ by
    simp only [RingHom.comp_apply, singleOneRingHom_apply_eq, coe_shiftUnit_inv,
      single_mul_single, one_mul, mul_one, one_smul]
    exact congrArg (single (ofAdd (-1))) (he r)

private theorem laurentReverse_symm_cond (e : R₁ ≃+* R₂)
    (he : ∀ r, e (ofAdd (1 : ℤ) • r) = ofAdd (-1 : ℤ) • e r) (r : R₂) :
    e.symm (ofAdd (1 : ℤ) • r) = ofAdd (-1 : ℤ) • e.symm r :=
  e.injective <| by
    have h := he (ofAdd (-1 : ℤ) • e.symm r)
    rw [smul_smul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, one_smul, e.apply_symm_apply] at h
    have h1 := congrArg (ofAdd (1 : ℤ) • ·) h
    simp only [smul_smul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, one_smul] at h1
    rw [e.apply_symm_apply, h1]

private theorem laurentReverseHom_comp (e : R₁ ≃+* R₂)
    (he : ∀ r, e (ofAdd (1 : ℤ) • r) = ofAdd (-1 : ℤ) • e r) :
    (laurentReverseHom e.symm (laurentReverse_symm_cond e he)).comp
        (laurentReverseHom e he) = RingHom.id _ := by
  apply laurent_ringHom_ext
  · intro r
    simp [laurentReverseHom, singleOneRingHom_apply_eq]
  · simp [laurentReverseHom, singleOneRingHom_apply_eq]

/-- Reversal `j ↦ -j` on skew Laurent operators: an equivalence of coefficient rings intertwining
`Φ` with `Φ⁻¹` induces a ring isomorphism `R₁[Φ, Φ⁻¹; σ] ≃+* R₂[Φ⁻¹, Φ; σ⁻¹]`. -/
def laurentReverseEquiv (e : R₁ ≃+* R₂)
    (he : ∀ r, e (ofAdd (1 : ℤ) • r) = ofAdd (-1 : ℤ) • e r) :
    SkewMonoidAlgebra R₁ (Multiplicative ℤ) ≃+* SkewMonoidAlgebra R₂ (Multiplicative ℤ) :=
  let fwd := laurentReverseHom e he
  let bwd := laurentReverseHom e.symm (laurentReverse_symm_cond e he)
  have h1 : bwd.comp fwd = RingHom.id _ := laurentReverseHom_comp e he
  have h2 : fwd.comp bwd = RingHom.id _ := by
    apply laurent_ringHom_ext
    · intro r
      simp [fwd, bwd, laurentReverseHom, singleOneRingHom_apply_eq]
    · simp [fwd, bwd, laurentReverseHom, singleOneRingHom_apply_eq]
  { toFun := fwd
    invFun := bwd
    left_inv := RingHom.congr_fun h1
    right_inv := RingHom.congr_fun h2
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

@[simp]
theorem laurentReverseEquiv_single (e : R₁ ≃+* R₂)
    (he : ∀ r, e (ofAdd (1 : ℤ) • r) = ofAdd (-1 : ℤ) • e r)
    (n : Multiplicative ℤ) (r : R₁) :
    laurentReverseEquiv e he (single n r) = single n⁻¹ (e r) := by
  have hdef : laurentReverseEquiv e he (single n r) = laurentReverseHom e he (single n r) := rfl
  rw [hdef, laurentReverseHom, RingHom.skewLaurentLift_single, RingHom.comp_apply,
    singleOneRingHom_apply_eq, inv_zpow, ← zpow_neg, coe_shiftUnit_zpow, single_mul_single,
    one_mul, one_smul, mul_one, ofAdd_neg, ofAdd_toAdd]
  rfl

theorem laurentReverseEquiv_shiftUnit (e : R₁ ≃+* R₂)
    (he : ∀ r, e (ofAdd (1 : ℤ) • r) = ofAdd (-1 : ℤ) • e r) :
    laurentReverseEquiv e he (shiftUnit R₁) = ↑(shiftUnit R₂)⁻¹ := by
  simp [coe_shiftUnit, ← ofAdd_neg]

end Reversal

section ClearNeg

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

/-- Multiplying on the left by a sufficiently high power of the shift clears all negative
exponents in a skew Laurent operator. -/
theorem exists_shiftUnit_pow_mul_mem_range_toLaurent
    (x : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    letI := TauCeti.skewLaurentNatAction R
    ∃ (k : ℕ) (p : SkewPolynomial R),
      ((shiftUnit R : SkewMonoidAlgebra R (Multiplicative ℤ)) ^ k) * x =
        SkewPolynomial.toLaurent R p := by
  let := TauCeti.skewLaurentNatAction R
  let k : ℕ := x.support.sup fun g ↦ (-g.toAdd).toNat
  have hk_mem : ((shiftUnit R : SkewMonoidAlgebra R (Multiplicative ℤ)) ^ k) * x ∈
      Set.range (SkewPolynomial.toLaurent R) := by
    rw [SkewPolynomial.mem_range_toLaurent_iff]
    intro n hn
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, coe_shiftUnit_zpow, coeff_single_mul,
      inv_mul_eq_div, ← ofAdd_sub]
    have hnot : ofAdd (n - (k : ℤ)) ∉ x.support := by
      intro hmem
      have hle : (-toAdd (ofAdd (n - (k : ℤ)))).toNat ≤ k :=
        Finset.le_sup (f := fun g : Multiplicative ℤ ↦ (-g.toAdd).toNat) hmem
      rw [toAdd_ofAdd] at hle
      omega
    rw [notMem_support_iff.mp hnot, smul_zero, mul_zero]
  obtain ⟨p, hp⟩ := hk_mem
  exact ⟨k, p, hp.symm⟩

end ClearNeg

end SkewMonoidAlgebra

namespace SkewPolynomial

/-- Taking the `j`-th coefficient of a finite sum of skew polynomials commutes with the sum. -/
theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → SkewPolynomial R)
    (j : ℕ) : (∑ x ∈ s, f x).coeff j = ∑ x ∈ s, (f x).coeff j := by
  change SkewMonoidAlgebra.coeffAddEquiv (∑ x ∈ s, f x) (ofAdd j) =
    ∑ x ∈ s, SkewMonoidAlgebra.coeffAddEquiv (f x) (ofAdd j)
  rw [map_sum, Finsupp.finsetSum_apply]

section MonicDiv

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- The `j`-th coefficient of `monomial m a * p` vanishes below `m` and equals
`a * φ^[m] (p.coeff (j - m))` at `j ≥ m`. -/
theorem coeff_monomial_mul (m : ℕ) (a : R) (p : SkewPolynomial R) (j : ℕ) :
    (monomial m a * p).coeff j =
      if m ≤ j then a * (Multiplicative.ofAdd m • p.coeff (j - m)) else 0 := by
  conv_lhs => rw [← sum_monomial p, sum_def]
  rw [Finset.mul_sum]
  simp_rw [monomial_mul_monomial, φ_iterate_apply]
  rw [coeff_finset_sum]
  simp_rw [coeff_monomial]
  split_ifs with hmj
  · rw [Finset.sum_eq_single (j - m)]
    · simp [Nat.add_sub_cancel' hmj]
    · intro k _ hk
      simp [show m + k ≠ j by omega]
    · intro hnot
      simp [notMem_support_iff.mp hnot]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [show m + k ≠ j by omega]

private theorem exists_eq_mul_add_of_coeff_eq_one_aux {n : ℕ} {p : SkewPolynomial R}
    (hlead : p.coeff n = 1) (hhi : ∀ k, n < k → p.coeff k = 0) :
    ∀ (N : ℕ) (r : SkewPolynomial R), (∀ k, N ≤ k → r.coeff k = 0) →
      ∃ q rem : SkewPolynomial R, r = q * p + rem ∧ ∀ k, n ≤ k → rem.coeff k = 0
  | 0, r, hr => ⟨0, r, by simp, fun k _ ↦ hr k (Nat.zero_le k)⟩
  | N + 1, r, hr => by
    by_cases hNn : N + 1 ≤ n
    · exact ⟨0, r, by simp, fun k hk ↦ hr k (hNn.trans hk)⟩
    · have hnN : n ≤ N := Nat.le_of_lt_succ (not_le.mp hNn)
      let r' := r - monomial (N - n) (r.coeff N) * p
      have hr' : ∀ k, N ≤ k → r'.coeff k = 0 := by
        intro k hk
        rw [coeff_sub, coeff_monomial_mul, sub_eq_zero]
        split_ifs with hmk
        · rcases hk.eq_or_lt with rfl | hlt
          · rw [Nat.sub_sub_self hnN, hlead, smul_one, mul_one]
          · rw [hr k (by omega), hhi _ (by omega), smul_zero, mul_zero]
        · omega
      obtain ⟨q, rem, hdecomp, hrem⟩ := exists_eq_mul_add_of_coeff_eq_one_aux hlead hhi N r' hr'
      exact ⟨monomial (N - n) (r.coeff N) + q, rem, by
        rw [add_mul, add_assoc, ← hdecomp]; simp [r'], hrem⟩

/-- Right Euclidean division by a monic skew polynomial: any skew polynomial `r` can be written as
`q * p + rem` with all coefficients of `rem` at degree `≥ n` vanishing. -/
theorem exists_eq_mul_add_of_coeff_eq_one {n : ℕ} {p : SkewPolynomial R}
    (hlead : p.coeff n = 1) (hhi : ∀ k, n < k → p.coeff k = 0) (r : SkewPolynomial R) :
    ∃ q rem : SkewPolynomial R, r = q * p + rem ∧ ∀ k, n ≤ k → rem.coeff k = 0 :=
  exists_eq_mul_add_of_coeff_eq_one_aux hlead hhi (r.support.sup id + 1) r fun k hk ↦
    notMem_support_iff.mp fun hmem ↦ by
      have hle : k ≤ r.support.sup id := Finset.le_sup (f := id) hmem
      omega

end MonicDiv

end SkewPolynomial
