/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.SteinbergCharacter
import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField

/-!
# Examples: characters of complex Steinberg representations

For complex coefficients the hypothesis on the compact open subgroups of `GL₂(K)` always holds. The
examples give the values of the characters of the complex Steinberg representation and of its twists
at an elliptic element.
-/

public section

open Matrix Representation TauCeti
open scoped ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The complex numbers are allowed as coefficients for `GL₂(K)`. -/
example : HasCofinalUnitProOrder ℂ (GL (Fin 2) K) :=
  GeneralLinear.hasCofinalUnitProOrder K (Fin 2)
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne'))

/-- The character of the complex Steinberg representation is `-1` at an elliptic element. -/
example {g : GL (Fin 2) K} (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly) :
    ((glTitsSystem K 1).generalizedSteinberg ℂ ℂ ∅).HasCharacterValueAt
      (GeneralLinear.hasCofinalUnitProOrder K (Fin 2)
        (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne'))) g (-1) :=
  hasCharacterValueAt_steinberg_of_irreducible_charpoly _ hg

/-- The value of the character of `St ⊗ χ(det)` at an elliptic element is `-χ(det g)`. -/
example (hG : HasCofinalUnitProOrder ℂ (GL (Fin 2) K)) {χ : Kˣ →* ℂˣ}
    (hχ : IsSmoothCharacter χ) {g : GL (Fin 2) K}
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly) :
    haveI hdet := hχ.comp (GeneralLinearGroup.continuous_det (n := Fin 2) (R := K))
    haveI := hdet.isSmooth_charTwist ((glTitsSystem K 1).generalizedSteinberg ℂ ℂ ∅)
    haveI := HasFiniteProjectiveInvariants.charTwist
      (ρ := (glTitsSystem K 1).generalizedSteinberg ℂ ℂ ∅) hdet
    (charTwist (χ.comp GeneralLinearGroup.det)
      ((glTitsSystem K 1).generalizedSteinberg ℂ ℂ ∅)).HasCharacterValueAt hG g
        (-χ (GeneralLinearGroup.det g)) := by
  simpa using (hasCharacterValueAt_steinberg_of_irreducible_charpoly hG hg).charTwist
    (hχ.comp GeneralLinearGroup.continuous_det)
