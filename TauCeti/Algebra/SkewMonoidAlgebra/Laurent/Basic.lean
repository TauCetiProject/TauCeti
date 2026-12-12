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

/-- If `f` vanishes outside `[a₁, b₁]` and `g` vanishes outside `[a₂, b₂]`, then `f * g`
vanishes outside `[a₁ + a₂, b₁ + b₂]`. -/
theorem coeff_mul_eq_zero_outside
    {f g : SkewMonoidAlgebra R (Multiplicative ℤ)} {a₁ b₁ a₂ b₂ : ℤ}
    (hf : ∀ i : ℤ, i < a₁ ∨ b₁ < i → f.coeff (ofAdd i) = 0)
    (hg : ∀ i : ℤ, i < a₂ ∨ b₂ < i → g.coeff (ofAdd i) = 0)
    {i : ℤ} (hi : i < a₁ + a₂ ∨ b₁ + b₂ < i) : (f * g).coeff (ofAdd i) = 0 := by
  classical
  rw [coeff_mul_left, Finsupp.sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx' : a₁ ≤ x.toAdd ∧ x.toAdd ≤ b₁ := by_contra fun h ↦
    (mem_support_iff.mp hx) (hf x.toAdd (by omega))
  rw [show x⁻¹ * ofAdd i = ofAdd (i - x.toAdd) by
    rw [ofAdd_sub, ofAdd_toAdd, div_eq_mul_inv, mul_comm], hg _ (by omega), smul_zero, mul_zero]

private theorem coeff_mul_extreme
    {Q R' : SkewMonoidAlgebra R (Multiplicative ℤ)} {a d : ℤ}
    (hQ : ∀ x ∈ Q.coeff.support, x ≠ ofAdd a → R'.coeff (x⁻¹ * ofAdd (a + d)) = 0) :
    (Q * R').coeff (ofAdd (a + d)) = Q.coeff (ofAdd a) * (ofAdd a • R'.coeff (ofAdd d)) := by
  classical
  rw [coeff_mul_left, Finsupp.sum]
  have hz : ∀ x ∈ Q.coeff.support, x ≠ ofAdd a →
      Q.coeff x * x • R'.coeff (x⁻¹ * ofAdd (a + d)) = 0 := fun x hx hxa ↦ by
    rw [hQ x hx hxa, smul_zero, mul_zero]
  by_cases ha : ofAdd a ∈ Q.coeff.support
  · rw [Finset.sum_eq_single (ofAdd a) hz (absurd ha ·), ← ofAdd_neg, ← ofAdd_add,
      neg_add_cancel_left]
  · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
    exact Finset.sum_eq_zero fun x hx ↦ hz x hx (fun h ↦ ha (h ▸ hx))

/-- Support bounds for a threshold factorization `P = Q * R'`. -/
theorem coeff_eq_zero_of_mul_eq [NoZeroDivisors R]
    {P Q R' : SkewMonoidAlgebra R (Multiplicative ℤ)} {a b d : ℤ} (hPR : Q * R' = P)
    (hPs : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (hQs : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) (hQ0 : Q.coeff 1 ≠ 0)
    (hRs : ∀ i : ℤ, d < i → R'.coeff (ofAdd i) = 0) (hRd : R'.coeff (ofAdd d) ≠ 0) :
    (∀ i : ℤ, i < 0 ∨ b - d < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ i : ℤ, i < a ∨ d < i → R'.coeff (ofAdd i) = 0) := by
  classical
  refine ⟨fun i hi ↦ hi.elim (hQs i) fun hgt ↦ by_contra fun hQne ↦ ?_,
    fun i hi ↦ hi.elim (fun hlt ↦ by_contra fun hRne ↦ ?_) (hRs i)⟩
  · have hiS : i ∈ Q.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hQne, rfl⟩
    let u := (Q.support.image toAdd).max' ⟨i, hiS⟩
    have hbu := lt_of_lt_of_le hgt (Finset.le_max' _ i hiS)
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (Finset.max'_mem _ ⟨i, hiS⟩)
    have hext := coeff_mul_extreme (Q := Q) (R' := R') (a := u) (d := d) fun y hy hyu ↦ by
      have hlt : y.toAdd < u := lt_of_le_of_ne
        (Finset.le_max' _ y.toAdd (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
        fun h ↦ hyu (toAdd.injective (by simpa [u] using h))
      rw [← ofAdd_toAdd y, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub, hRs _ (by omega)]
    rw [hPR, hPs (u + d) (Or.inr (by omega))] at hext
    exact absurd hext.symm (mul_ne_zero
      (mem_support_iff.mp (by rwa [← ofAdd_toAdd x, hxu] at hx)) fun h ↦ hRd (by
        have := congrArg ((ofAdd u)⁻¹ • ·) h; rwa [inv_smul_smul, smul_zero] at this))
  · have hiS : i ∈ R'.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hRne, rfl⟩
    let l := (R'.support.image toAdd).min' ⟨i, hiS⟩
    have hla := lt_of_le_of_lt (Finset.min'_le _ i hiS) hlt
    obtain ⟨x, hx, hxl⟩ := Finset.mem_image.mp (Finset.min'_mem _ ⟨i, hiS⟩)
    have hext := coeff_mul_extreme (Q := Q) (R' := R') (a := 0) (d := l) fun y hy hy0 ↦ by
      have hgt : 0 < y.toAdd := lt_of_le_of_ne
        (not_lt.mp fun h ↦ (mem_support_iff.mp hy) (hQs y.toAdd h))
        fun h ↦ hy0 (toAdd.injective (by simpa using h)).symm
      rw [← ofAdd_toAdd y, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub, zero_add]
      exact by_contra fun h0 ↦ (show l - y.toAdd < l by omega).not_ge
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, mem_support_iff.mpr h0, rfl⟩))
    rw [zero_add, hPR, hPs l (Or.inl hla)] at hext
    exact absurd hext.symm (mul_ne_zero hQ0
      (by simpa using mem_support_iff.mp (by rwa [← ofAdd_toAdd x, hxl] at hx)))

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

/-- The coefficient of a sum of monomials indexed by `Fin n` is the corresponding entry
below `n` and zero at all other exponents. -/
theorem coeff_sum_monomial_fin {R : Type*} [Semiring R] {n : ℕ} (c : Fin n → R) (j : ℕ) :
    (∑ i : Fin n, monomial (i : ℕ) (c i) : SkewPolynomial R).coeff j =
      if hj : j < n then c ⟨j, hj⟩ else 0 := by
  classical
  unfold coeff
  rw [← SkewMonoidAlgebra.coeffAddEquiv_apply, map_sum, Finset.sum_apply']
  simp only [SkewMonoidAlgebra.coeffAddEquiv_apply, monomial_def,
    SkewMonoidAlgebra.coeff_single_apply, ofAdd.injective.eq_iff]
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun e ↦ hb (Fin.ext e))
    · simp
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by have := i.isLt; omega)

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

/-- At a nonnegative integer exponent, the Laurent coefficient is the original polynomial
coefficient at the corresponding natural exponent. -/
theorem coeff_toLaurent_of_nonneg (p : SkewPolynomial R) {i : ℤ} (hi : 0 ≤ i) :
    (toLaurent R p).coeff (ofAdd i) = p.coeff i.toNat := by
  simpa only [Int.toNat_of_nonneg hi] using coeff_toLaurent_natCast p i.toNat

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
