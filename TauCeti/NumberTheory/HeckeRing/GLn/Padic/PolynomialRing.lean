/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Generator
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Localization
public import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Localization

/-!
# Polynomial and Laurent presentations of the local Hecke rings of `GL_n`

Let `K = GL_n(ℤ_p)`. By Shimura's Theorem 3.20 (`HeckeRing.GLn.polynomialRingEquiv`), the
`p`-local subring `R_p` of the integral Hecke ring of `GL_n` is the polynomial ring
`ℤ[X₀, …, X_{n-1}]`, where `X k` is the operator `HeckeRing.GLn.heckeGen n p k`, that is
`T(1, …, 1, p, …, p)` with `k + 1` entries equal to `p`. The integral comparison
`HeckeRing.GLn.pLocalSubringPadicEquiv` identifies `R_p` with the integral local Hecke ring
`H(K, M_n(ℤ_p) ∩ GL_n(ℚ_p))`, so this ring is `ℤ[X₀, …, X_{n-1}]` too, with `X k` acting as the
double coset of `diag(1, …, 1, p, …, p)` and the last variable `X_{n-1}` as the central coset
`[K (p I) K]`.

The rational local Hecke ring `H(K, GL_n(ℚ_p))` is the localization of the integral one away from
`[K (p I) K]` (`HeckeRing.GLn.isLocalization_away_padicScalarElem`), so inverting `X_{n-1}` gives
the full spherical ring: the rational local Hecke ring is `ℤ[X₀, …, X_{n-1}, X_{n-1}⁻¹]`. The
integral inclusion `HeckeRing.GLn.padicIntegralToRationalRingHom` stays a separate map: on
polynomials, the Laurent presentation is the polynomial one followed by it. Composed with the
global Laurent presentation `HeckeRing.GLn.laurentPolynomialRingEquiv`, it gives the rational
comparison between the `p`-local rational Hecke ring `HeckeRing.GLn.pLocalRationalSubring n p` and
the rational local Hecke ring, which extends the integral comparison.

## Main definitions

* `HeckeRing.GLn.polynomialRingPadicEquiv n p`: `ℤ[X₀, …, X_{n-1}]` is the integral local Hecke
  ring.
* `HeckeRing.GLn.laurentPolynomialRingPadicEquiv n p`: `ℤ[X₀, …, X_{n-1}, X_{n-1}⁻¹]` is the
  rational local Hecke ring.
* `HeckeRing.GLn.pLocalRationalSubringPadicEquiv n p`: the rational comparison between
  `HeckeRing.GLn.pLocalRationalSubring n p` and the rational local Hecke ring.

## Main results

* `HeckeRing.GLn.polynomialRingPadicEquiv_X`, `HeckeRing.GLn.polynomialRingPadicEquiv_X_rev_zero`:
  `X k` acts as the double coset of `diag(1, …, 1, p, …, p)`, and the last variable as
  `[K (p I) K]`.
* `HeckeRing.GLn.laurentPolynomialRingPadicEquiv_algebraMap`: on polynomials, the Laurent
  presentation is the polynomial one followed by the integral inclusion.
* `HeckeRing.GLn.laurentPolynomialRingPadicEquiv_invSelf`: `X_{n-1}⁻¹` acts as `[K (p⁻¹ I) K]`.
* `HeckeRing.GLn.pLocalRationalSubringPadicEquiv_integralToRationalLocal`,
  `HeckeRing.GLn.pLocalRationalSubringPadicEquiv_inv_scalarLocalUnit`: the rational comparison
  extends the integral one and sends the inverse of `T(p, …, p)` to `[K (p⁻¹ I) K]`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Theorem 3.20.
* [J. A. Rhodes and T. R. Shemanske,
  *Rationality theorems for Hecke operators on GL_n*][rhodes1999], §3.1 Proposition 3.2 and §3.2
  Lemma 3.3.
-/

public section

open TauCeti

namespace HeckeRing.GLn

variable (n p : ℕ) [Fact p.Prime]

/-- **The integral local Hecke ring of `GL_n` is a polynomial ring**: Shimura's presentation
`polynomialRingEquiv` of `R_p` followed by the integral comparison `pLocalSubringPadicEquiv`
identifies `ℤ[X₀, …, X_{n-1}]` with `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`. -/
noncomputable def polynomialRingPadicEquiv :
    MvPolynomial (Fin n) ℤ ≃+* PadicIntegralHeckeRing n p :=
  (polynomialRingEquiv n (Fact.out : p.Prime)).trans (pLocalSubringPadicEquiv n p)

/-- `polynomialRingPadicEquiv` sends the variable `X k` to the double coset of
`diag(1, …, 1, p, …, p)`, with `k + 1` entries equal to `p`. -/
@[simp]
theorem polynomialRingPadicEquiv_X (k : Fin n) :
    polynomialRingPadicEquiv n p (MvPolynomial.X k) =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨diagGL fun i ↦ padicPrimeUnit p ^ heckeGenExponent n k i,
          diagGL_padicPrimeUnit_pow_mem_padicIntEntries n p _⟩) 1 := by
  have h : (⟨heckeGen n p k, heckeGen_mem_pLocalSubring n p k⟩ : pLocalSubring n p) =
      ⟨diagElem (primePowDiag n p (heckeGenExponent n k)),
        diagElem_primePowDiag_mem_pLocalSubring n p _⟩ :=
    Subtype.ext ((heckeGen_def n p k).trans
      (congrArg diagElem (heckeGenDiag_eq_primePowDiag n p k)))
  rw [polynomialRingPadicEquiv, RingEquiv.trans_apply, polynomialRingEquiv_apply, evalHomLocal_X,
    h, pLocalSubringPadicEquiv_diagElem]

/-- `polynomialRingPadicEquiv` sends the last variable to the central coset `[K (p I) K]`. -/
theorem polynomialRingPadicEquiv_X_rev_zero [NeZero n] :
    polynomialRingPadicEquiv n p (MvPolynomial.X (Fin.rev 0)) = padicScalarElem n p ℤ := by
  rw [polynomialRingPadicEquiv, RingEquiv.trans_apply, polynomialRingEquiv_apply, evalHomLocal_X,
    pLocalSubringPadicEquiv_heckeGen_rev_zero]

section Laurent

variable [NeZero n]

attribute [local instance] commSemiringPadicIntegralHeckeRing commSemiringPadicRationalHeckeRing

/-- **The rational local Hecke ring of `GL_n` is a Laurent polynomial ring**: inverting the last
variable, which `polynomialRingPadicEquiv` sends to `[K (p I) K]`, identifies
`ℤ[X₀, …, X_{n-1}, X_{n-1}⁻¹]` with `H(GL_n(ℤ_p), GL_n(ℚ_p))`, the localization of the integral
local Hecke ring away from `[K (p I) K]`. -/
noncomputable def laurentPolynomialRingPadicEquiv :
    Localization.Away (MvPolynomial.X (Fin.rev (0 : Fin n)) : MvPolynomial (Fin n) ℤ) ≃+*
      PadicRationalHeckeRing n p :=
  letI := (padicIntegralToRationalRingHom n p ℤ).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p ℤ
  IsLocalization.ringEquivOfRingEquiv _ _
    (M := Submonoid.powers (MvPolynomial.X (Fin.rev (0 : Fin n)) : MvPolynomial (Fin n) ℤ))
    (T := Submonoid.powers (padicScalarElem n p ℤ))
    (polynomialRingPadicEquiv n p) (by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (polynomialRingPadicEquiv_X_rev_zero n p))

/-- On polynomials, `laurentPolynomialRingPadicEquiv` is `polynomialRingPadicEquiv` followed by the
integral inclusion `padicIntegralToRationalRingHom`. -/
@[simp]
theorem laurentPolynomialRingPadicEquiv_algebraMap (P : MvPolynomial (Fin n) ℤ) :
    laurentPolynomialRingPadicEquiv n p (algebraMap (MvPolynomial (Fin n) ℤ)
        (Localization.Away (MvPolynomial.X (Fin.rev (0 : Fin n)) : MvPolynomial (Fin n) ℤ)) P) =
      padicIntegralToRationalRingHom n p ℤ (polynomialRingPadicEquiv n p P) :=
  letI := (padicIntegralToRationalRingHom n p ℤ).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p ℤ
  IsLocalization.ringEquivOfRingEquiv_eq _ P

/-- `laurentPolynomialRingPadicEquiv` sends the formal inverse of the last variable to
`[K (p⁻¹ I) K]`, the inverse of the central unit `padicScalarUnit`. -/
@[simp]
theorem laurentPolynomialRingPadicEquiv_invSelf :
    laurentPolynomialRingPadicEquiv n p (IsLocalization.Away.invSelf
        (S := Localization.Away (MvPolynomial.X (Fin.rev (0 : Fin n)) : MvPolynomial (Fin n) ℤ))
        (MvPolynomial.X (Fin.rev (0 : Fin n)) : MvPolynomial (Fin n) ℤ)) =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨(padicScalar n p)⁻¹, Submonoid.mem_top _⟩) 1 := by
  rw [← val_inv_padicScalarUnit]
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [val_padicScalarUnit, ← polynomialRingPadicEquiv_X_rev_zero,
    ← laurentPolynomialRingPadicEquiv_algebraMap, ← map_mul, IsLocalization.Away.mul_invSelf,
    map_one]

/-- **The rational comparison**: the `p`-local rational Hecke ring `pLocalRationalSubring n p` is
isomorphic to the rational local Hecke ring `H(GL_n(ℤ_p), GL_n(ℚ_p))`, through the Laurent
presentations of both. -/
noncomputable def pLocalRationalSubringPadicEquiv :
    pLocalRationalSubring n p ≃+* PadicRationalHeckeRing n p :=
  (laurentPolynomialRingEquiv n (Fact.out : p.Prime)).symm.trans
    (laurentPolynomialRingPadicEquiv n p)

/-- The rational comparison extends the integral one: on `R_p`, included by
`integralToRationalLocal`, it is `pLocalSubringPadicEquiv` followed by the integral inclusion
`padicIntegralToRationalRingHom`. -/
@[simp]
theorem pLocalRationalSubringPadicEquiv_integralToRationalLocal (x : pLocalSubring n p) :
    pLocalRationalSubringPadicEquiv n p (integralToRationalLocal n p x) =
      padicIntegralToRationalRingHom n p ℤ (pLocalSubringPadicEquiv n p x) := by
  obtain ⟨P, rfl⟩ := (polynomialRingEquiv n (Fact.out : p.Prime)).surjective x
  have h : (laurentPolynomialRingEquiv n (Fact.out : p.Prime)).symm
      (integralToRationalLocal n p (polynomialRingEquiv n Fact.out P)) =
        algebraMap _ (Localization.Away (MvPolynomial.X (Fin.rev (0 : Fin n)))) P := by
    rw [RingEquiv.symm_apply_eq, laurentPolynomialRingEquiv_apply,
      laurentEvalHomLocal_algebraMap, polynomialRingEquiv_apply]
  rw [pLocalRationalSubringPadicEquiv, RingEquiv.trans_apply, h,
    laurentPolynomialRingPadicEquiv_algebraMap, polynomialRingPadicEquiv, RingEquiv.trans_apply]

/-- The rational comparison sends the inverse of the central unit `scalarLocalUnit`, that is of
`T(p, …, p)`, to `[K (p⁻¹ I) K]`. -/
@[simp]
theorem pLocalRationalSubringPadicEquiv_inv_scalarLocalUnit :
    pLocalRationalSubringPadicEquiv n p ↑(scalarLocalUnit n p)⁻¹ =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨(padicScalar n p)⁻¹, Submonoid.mem_top _⟩) 1 := by
  rw [pLocalRationalSubringPadicEquiv, RingEquiv.trans_apply, ← laurentEvalHomLocal_invSelf,
    ← laurentPolynomialRingEquiv_apply n (Fact.out : p.Prime), RingEquiv.symm_apply_apply,
    laurentPolynomialRingPadicEquiv_invSelf]

end Laurent

end HeckeRing.GLn
