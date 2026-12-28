/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.Polynomial.MonicDivisor

/-!
# Commuting squares of right-factor gauge shifts

Let `A = Mᵢ (X I - Bᵢ) = Mⱼ (X I - Bⱼ)` be a square matrix polynomial over a commutative ring
with two monic linear right factors, each of which is the unique one with its characteristic
polynomial: `Bᵢ.charpoly` is coprime to `det Mᵢ` and `Bⱼ.charpoly` to `det Mⱼ`. A shift of `A`
along `Bᵢ` moves this factor to the left, giving `(X I - Sᵢ) Mᵢ`. For the gauge `I - X⁻¹ Bᵢ` and
the dilation `X ↦ q X` this is `Sᵢ = q⁻¹ • Bᵢ`
(`Matrix.map_rescale_rightFactorGaugeRatFunc_mul_mul_inv`). Suppose the shifted polynomial again
has a right factor for the other group, `(X I - Sᵢ) Mᵢ = Nⱼ (X I - Bⱼ')` with
`Bⱼ'.charpoly = Bⱼ.charpoly`, and symmetrically `(X I - Sⱼ) Mⱼ = Nᵢ (X I - Bᵢ')` with
`Bᵢ'.charpoly = Bᵢ.charpoly`. If `Sᵢ.charpoly` is coprime to `Bⱼ.charpoly` and `Sⱼ.charpoly`
to `Bᵢ.charpoly` (over an algebraically closed field: the spectra of `Sᵢ` and `Bⱼ`, and of `Sⱼ`
and `Bᵢ`, are disjoint), then

* the two composite quadratic factors agree, `(X I - Bⱼ') (X I - Bᵢ) = (X I - Bᵢ') (X I - Bⱼ)`
  (`Matrix.charmatrix_mul_charmatrix_eq_of_mul_charmatrix_eq`). By
  `Matrix.charmatrix_mul_charmatrix_eq_iff` these are the two equations
  `Bⱼ' + Bᵢ = Bᵢ' + Bⱼ` and `Bⱼ' * Bᵢ = Bᵢ' * Bⱼ`, and by
  `Matrix.rightFactorGaugeRatFunc_mul_rightFactorGaugeRatFunc_eq_iff` they say that the composite
  gauges `(I - X⁻¹ Bⱼ') (I - X⁻¹ Bᵢ)` and `(I - X⁻¹ Bᵢ') (I - X⁻¹ Bⱼ)` agree;
* for `Sᵢ = c • Bᵢ` and `Sⱼ = c • Bⱼ`, the two orders of the shifts give the same polynomial,
  `(X I - c • Bⱼ') Nⱼ = (X I - c • Bᵢ') Nᵢ`
  (`Matrix.charmatrix_smul_mul_eq_of_mul_charmatrix_eq`).

For the polynomial systems `A(z) = L ∏ₖ (z I - Cₖ)` with separated spectral groups and the
right factors `Bᵢ(k)` of the systems along a lattice of discrete times, the two equations are the
`q`-Schlesinger equations `Bᵢ(k) - Bᵢ(k + eⱼ) = Bⱼ(k) - Bⱼ(k + eᵢ)` and
`Bⱼ(k + eᵢ) Bᵢ(k) = Bᵢ(k + eⱼ) Bⱼ(k)`: they compare the coefficients of `z⁻¹` and `z⁻²` in the
square of gauges.

## Implementation notes

Since `det (X I - Sᵢ) = Sᵢ.charpoly` is coprime to `det (X I - Bⱼ') = Bⱼ.charpoly`, the factor
`X I - Bⱼ'` passes through `X I - Sᵢ`: `Mᵢ = Wᵢ (X I - Bⱼ')` and `Nⱼ = (X I - Sᵢ) Wᵢ`
(`Matrix.exists_eq_mul_and_eq_mul_of_mul_eq_mul_of_isCoprime`), and symmetrically
`Mⱼ = Wⱼ (X I - Bᵢ')`. Then `A` has the two monic quadratic right divisors
`(X I - Bⱼ') (X I - Bᵢ)` and `(X I - Bᵢ') (X I - Bⱼ)`, with cofactors `Wᵢ` and `Wⱼ`. The
coprimality hypotheses make `det Wᵢ` coprime to `Bᵢ.charpoly * Bⱼ.charpoly`, so the uniqueness of
monic right divisors (`Matrix.eq_and_eq_of_mul_eq_mul_of_isCoprime`) gives both the square and
`Wᵢ = Wⱼ`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q), §4 and Remark 4.14.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The two refactorizations of a commuting square of right-factor shifts have a common
cofactor `W`, and the two composite quadratic factors agree. -/
private theorem exists_eq_charmatrix_mul_and_charmatrix_mul_charmatrix_eq
    {Mᵢ Mⱼ Nᵢ Nⱼ : Matrix n n R[X]} {Bᵢ Bⱼ Bᵢ' Bⱼ' Sᵢ Sⱼ : Matrix n n R}
    (h : Mᵢ * charmatrix Bᵢ = Mⱼ * charmatrix Bⱼ)
    (hcopᵢ : IsCoprime Mᵢ.det Bᵢ.charpoly) (hcopⱼ : IsCoprime Mⱼ.det Bⱼ.charpoly)
    (hᵢ : charmatrix Sᵢ * Mᵢ = Nⱼ * charmatrix Bⱼ')
    (hⱼ : charmatrix Sⱼ * Mⱼ = Nᵢ * charmatrix Bᵢ')
    (hcᵢ : Bᵢ'.charpoly = Bᵢ.charpoly) (hcⱼ : Bⱼ'.charpoly = Bⱼ.charpoly)
    (hsepᵢ : IsCoprime Sᵢ.charpoly Bⱼ.charpoly) (hsepⱼ : IsCoprime Sⱼ.charpoly Bᵢ.charpoly) :
    ∃ W, Nⱼ = charmatrix Sᵢ * W ∧ Nᵢ = charmatrix Sⱼ * W ∧
      charmatrix Bⱼ' * charmatrix Bᵢ = charmatrix Bᵢ' * charmatrix Bⱼ := by
  have hdet (B : Matrix n n R) : (charmatrix B).det = B.charpoly := (charpoly.eq_1 B).symm
  -- Each new right factor passes through the shifted left factor.
  obtain ⟨Wᵢ, hMᵢ, hNⱼ⟩ := exists_eq_mul_and_eq_mul_of_mul_eq_mul_of_isCoprime hᵢ
    (by rwa [hdet, hdet, hcⱼ])
  obtain ⟨Wⱼ, hMⱼ, hNᵢ⟩ := exists_eq_mul_and_eq_mul_of_mul_eq_mul_of_isCoprime hⱼ
    (by rwa [hdet, hdet, hcᵢ])
  -- `A` has two monic quadratic right divisors, with cofactors `Wᵢ` and `Wⱼ`.
  have hA : Wᵢ * (charmatrix Bⱼ' * charmatrix Bᵢ) = Wⱼ * (charmatrix Bᵢ' * charmatrix Bⱼ) := by
    rw [← Matrix.mul_assoc, ← hMᵢ, h, hMⱼ, Matrix.mul_assoc]
  -- The determinant of `Wᵢ` is coprime to both characteristic polynomials.
  have hdetᵢ : Mᵢ.det = Wᵢ.det * Bⱼ.charpoly := by rw [hMᵢ, det_mul, hdet, hcⱼ]
  have hdetⱼ : Mⱼ.det = Wᵢ.det * Bᵢ.charpoly := by
    refine Bⱼ.charpoly_monic.isRegular.right ?_
    have hA' := congrArg det h
    rw [det_mul, det_mul, hdet, hdet, hdetᵢ] at hA'
    dsimp only
    rw [← hA']
    ring
  have hcop : IsCoprime (charmatrix Bᵢ' * charmatrix Bⱼ).det Wᵢ.det := by
    rw [det_mul, hdet, hdet, hcᵢ]
    exact ((hdetᵢ ▸ hcopᵢ).of_mul_left_left.symm).mul_left (hdetⱼ ▸ hcopⱼ).of_mul_left_left.symm
  have hmonic (S T : Matrix n n R) : (matPolyEquiv (charmatrix S * charmatrix T)).Monic := by
    rw [map_mul, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix]
    exact (monic_X_sub_C S).mul (monic_X_sub_C T)
  have hdeg : (matPolyEquiv (charmatrix Bⱼ' * charmatrix Bᵢ)).natDegree =
      (matPolyEquiv (charmatrix Bᵢ' * charmatrix Bⱼ)).natDegree := by
    rcases subsingleton_or_nontrivial (Matrix n n R) with _ | _
    · rw [Subsingleton.elim (matPolyEquiv (charmatrix Bⱼ' * charmatrix Bᵢ))
        (matPolyEquiv (charmatrix Bᵢ' * charmatrix Bⱼ))]
    · simp only [map_mul, matPolyEquiv_charmatrix, (monic_X_sub_C _).natDegree_mul
        (monic_X_sub_C _), natDegree_X_sub_C]
  obtain ⟨hsq, rfl⟩ := eq_and_eq_of_mul_eq_mul_of_isCoprime hA (hmonic _ _) (hmonic _ _) hdeg hcop
  exact ⟨Wᵢ, hNⱼ, hNᵢ, hsq⟩

/-- **Commuting square of right-factor shifts.** Let `Mᵢ (X I - Bᵢ) = Mⱼ (X I - Bⱼ)`, where
`Bᵢ.charpoly` is coprime to `det Mᵢ` and `Bⱼ.charpoly` to `det Mⱼ`. Suppose that
`(X I - Sᵢ) Mᵢ = Nⱼ (X I - Bⱼ')` and `(X I - Sⱼ) Mⱼ = Nᵢ (X I - Bᵢ')`, where `Bᵢ'` and `Bⱼ'` have
the characteristic polynomials of `Bᵢ` and `Bⱼ`, and `Sᵢ.charpoly` is coprime to `Bⱼ.charpoly`
and `Sⱼ.charpoly` to `Bᵢ.charpoly`. Then `(X I - Bⱼ') (X I - Bᵢ) = (X I - Bᵢ') (X I - Bⱼ)`. -/
theorem charmatrix_mul_charmatrix_eq_of_mul_charmatrix_eq
    {Mᵢ Mⱼ Nᵢ Nⱼ : Matrix n n R[X]} {Bᵢ Bⱼ Bᵢ' Bⱼ' Sᵢ Sⱼ : Matrix n n R}
    (h : Mᵢ * charmatrix Bᵢ = Mⱼ * charmatrix Bⱼ)
    (hcopᵢ : IsCoprime Mᵢ.det Bᵢ.charpoly) (hcopⱼ : IsCoprime Mⱼ.det Bⱼ.charpoly)
    (hᵢ : charmatrix Sᵢ * Mᵢ = Nⱼ * charmatrix Bⱼ')
    (hⱼ : charmatrix Sⱼ * Mⱼ = Nᵢ * charmatrix Bᵢ')
    (hcᵢ : Bᵢ'.charpoly = Bᵢ.charpoly) (hcⱼ : Bⱼ'.charpoly = Bⱼ.charpoly)
    (hsepᵢ : IsCoprime Sᵢ.charpoly Bⱼ.charpoly) (hsepⱼ : IsCoprime Sⱼ.charpoly Bᵢ.charpoly) :
    charmatrix Bⱼ' * charmatrix Bᵢ = charmatrix Bᵢ' * charmatrix Bⱼ :=
  (exists_eq_charmatrix_mul_and_charmatrix_mul_charmatrix_eq h hcopᵢ hcopⱼ hᵢ hⱼ hcᵢ hcⱼ hsepᵢ
    hsepⱼ).choose_spec.2.2

/-- **The two right-factor gauge shifts commute.** Let `Mᵢ (X I - Bᵢ) = Mⱼ (X I - Bⱼ)`, where
`Bᵢ.charpoly` is coprime to `det Mᵢ` and `Bⱼ.charpoly` to `det Mⱼ`. Shift along `Bᵢ` to
`(X I - c • Bᵢ) Mᵢ = Nⱼ (X I - Bⱼ')` and then along `Bⱼ'`, or along `Bⱼ` to
`(X I - c • Bⱼ) Mⱼ = Nᵢ (X I - Bᵢ')` and then along `Bᵢ'`, where `Bᵢ'` and `Bⱼ'` have the
characteristic polynomials of `Bᵢ` and `Bⱼ`, `(c • Bᵢ).charpoly` is coprime to `Bⱼ.charpoly`, and
`(c • Bⱼ).charpoly` is coprime to `Bᵢ.charpoly`. Both orders give the same polynomial:
`(X I - c • Bⱼ') Nⱼ = (X I - c • Bᵢ') Nᵢ`. -/
theorem charmatrix_smul_mul_eq_of_mul_charmatrix_eq (c : R)
    {Mᵢ Mⱼ Nᵢ Nⱼ : Matrix n n R[X]} {Bᵢ Bⱼ Bᵢ' Bⱼ' : Matrix n n R}
    (h : Mᵢ * charmatrix Bᵢ = Mⱼ * charmatrix Bⱼ)
    (hcopᵢ : IsCoprime Mᵢ.det Bᵢ.charpoly) (hcopⱼ : IsCoprime Mⱼ.det Bⱼ.charpoly)
    (hᵢ : charmatrix (c • Bᵢ) * Mᵢ = Nⱼ * charmatrix Bⱼ')
    (hⱼ : charmatrix (c • Bⱼ) * Mⱼ = Nᵢ * charmatrix Bᵢ')
    (hcᵢ : Bᵢ'.charpoly = Bᵢ.charpoly) (hcⱼ : Bⱼ'.charpoly = Bⱼ.charpoly)
    (hsepᵢ : IsCoprime (c • Bᵢ).charpoly Bⱼ.charpoly)
    (hsepⱼ : IsCoprime (c • Bⱼ).charpoly Bᵢ.charpoly) :
    charmatrix (c • Bⱼ') * Nⱼ = charmatrix (c • Bᵢ') * Nᵢ := by
  obtain ⟨W, rfl, rfl, hsq⟩ := exists_eq_charmatrix_mul_and_charmatrix_mul_charmatrix_eq h hcopᵢ
    hcopⱼ hᵢ hⱼ hcᵢ hcⱼ hsepᵢ hsepⱼ
  obtain ⟨hadd, hmul⟩ := charmatrix_mul_charmatrix_eq_iff.mp hsq
  have hsq' : charmatrix (c • Bⱼ') * charmatrix (c • Bᵢ) =
      charmatrix (c • Bᵢ') * charmatrix (c • Bⱼ) :=
    charmatrix_mul_charmatrix_eq_iff.mpr
      ⟨by rw [← smul_add, hadd, smul_add], by simp only [Matrix.smul_mul, Matrix.mul_smul, hmul]⟩
  rw [← Matrix.mul_assoc, hsq', Matrix.mul_assoc]

end Matrix
