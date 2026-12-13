/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.ScalarIsogeny
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude

/-!
# Rational points of `GSp₂ₘ` that are not scalar multiples of symplectic matrices

Multiplication by scalars `𝔾_m × Sp₂ₘ → GSp₂ₘ`, `(c, h) ↦ (c • h, c²)`, is a central isogeny with
kernel the antidiagonal `μ₂`, and it identifies `GSp₂ₘ` with the quotient `(𝔾_m × Sp₂ₘ)/μ₂` of
group schemes over any base: this is `TauCeti.ConstantFormSimilitude.isCentralIsogeny_scalarMulMap`
and `TauCeti.ConstantFormSimilitude.isIso_kernelFppfQuotientHom_scalarMulMap` at the standard
alternating form `C = Jₘ`, where `TauCeti.ConstantForm` and `TauCeti.ConstantFormSimilitude`
specialize to `TauCeti.Symplectic` and `TauCeti.SymplecticSimilitude`.

That isomorphism is one of fppf sheaves, so on sections over an `R`-algebra `A` it identifies the
`A`-points of the fppf quotient with `GSp₂ₘ(A)`. Those are not the pointwise quotient
`(𝔾_m(A) × Sp₂ₘ(A))/μ₂(A)`: the comparison from the pointwise quotient to `GSp₂ₘ(A)` is
injective, and its image, the image of `𝔾_m(A) × Sp₂ₘ(A)`, is the group of similitudes whose
multiplier is a square, while the multiplier `GSp₂ₘ(A) → Aˣ` is surjective
(`TauCeti.SymplecticSimilitude.multiplierPoints_surjective`), the Siegel cocharacter
`c ↦ diag(1, c)` being a section. So multiplication by scalars
`𝔾_m(A) × Sp₂ₘ(A) → GSp₂ₘ(A)` is surjective exactly when every unit of `A` is a square. Over `ℚ`
it is not: `diag(1, 2)` is a similitude with multiplier `2`, which is not a square.

## Main results

* `TauCeti.SymplecticSimilitude.scalarMulPoints_surjective_iff`: `𝔾_m(A) × Sp₂ₘ(A) → GSp₂ₘ(A)` is
  surjective exactly when every unit of `A` is a square.
* `TauCeti.SymplecticSimilitude.not_surjective_scalarMulPoints_rat`: it is not surjective for
  `A = ℚ`.

## References

* J. S. Milne, *Introduction to Shimura varieties* (2005), §6, for the group of symplectic
  similitudes and its multiplier.
-/

public section

open Matrix

namespace TauCeti.SymplecticSimilitude

universe u w

variable {R : Type u} [CommRing R] {m : ℕ} {A : Type w} [CommRing A] [Algebra R A]

variable (R m A) in
/-- **Multiplication `𝔾_m(A) × Sp₂ₘ(A) → GSp₂ₘ(A)` is surjective exactly when every unit of `A`
is a square**: its image consists of the similitudes with square multiplier, and the multiplier
is surjective. -/
theorem scalarMulPoints_surjective_iff :
    Function.Surjective (ConstantFormSimilitude.scalarMulPoints R (m + m) (JFin m R) A) ↔
      ∀ c : Aˣ, IsSquare c := by
  rw [ConstantFormSimilitude.scalarMulPoints_surjective_iff]
  exact ⟨fun h c ↦ by
    obtain ⟨p, rfl⟩ := multiplierPoints_surjective R m A c
    exact h p, fun h p ↦ h _⟩

/-- **`𝔾_m(ℚ) × Sp₂ₘ(ℚ) → GSp₂ₘ(ℚ)` is not surjective**: the similitude `diag(1, 2)` has
multiplier `2`, which is not a square. -/
theorem not_surjective_scalarMulPoints_rat (R : Type u) [CommRing R] [Algebra R ℚ] (m : ℕ) :
    ¬ Function.Surjective (ConstantFormSimilitude.scalarMulPoints R (m + m) (JFin m R) ℚ) := by
  rw [scalarMulPoints_surjective_iff]
  intro h
  have h2 : IsSquare (2 : ℚ) := (h (Units.mk0 2 two_ne_zero)).map (Units.coeHom ℚ)
  exact Nat.prime_two.prime.not_isSquare (Rat.isSquare_ofNat_iff.mp h2)

end TauCeti.SymplecticSimilitude
