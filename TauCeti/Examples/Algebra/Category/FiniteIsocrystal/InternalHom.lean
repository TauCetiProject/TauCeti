/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FiniteIsocrystal.InternalHom
import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
import Mathlib.Tactic.NormNum

/-!
# Internal Hom slope conventions

These examples compute the internal Homs of standard blocks with negative slopes. From the
slope-zero line to the slope-minus-one line the difference is `-1`, while reversing the two
lines gives `1`. The internal endomorphism isocrystal of the rank-two block of slope `-1/2`
has rank four and slope zero. The computations use the coefficient field `ℚ`, its identity
automorphism and the parameter `π = 2`. The general slope theorem imposes no restriction on the
residue characteristic.
-/

open TauCeti TauCeti.FiniteIsocrystal CategoryTheory

-- The internal Hom from slope zero to slope minus one has negative slope.
example :
    (internalHom (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 0 1)
      (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 1)).frobenius.HasNewtonSlopes 2
        (fun _ : Fin 1 × Fin 1 => -1) := by
  have hs := hasNewtonSlopes_standardBlockFrobenius (σ := (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv)
    (by norm_num : (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv (2 : ℚ) = 2) 0 1
  have ht := hasNewtonSlopes_standardBlockFrobenius (σ := (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv)
    (by norm_num : (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv (2 : ℚ) = 2) (-1) 1
  simpa only [standardBlock_frobenius, Int.cast_zero, Int.cast_neg, Int.cast_one,
    Nat.cast_one, div_one, sub_zero] using
    hasNewtonSlopes_internalHom (D := standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 0 1)
      (D' := standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 1) two_ne_zero
      (by norm_num) hs ht

-- Reversing the source and target reverses the sign.
example :
    (internalHom (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 1)
      (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 0 1)).frobenius.HasNewtonSlopes 2
        (fun _ : Fin 1 × Fin 1 => 1) := by
  have hs := hasNewtonSlopes_standardBlockFrobenius (σ := (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv)
    (by norm_num : (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv (2 : ℚ) = 2) (-1) 1
  have ht := hasNewtonSlopes_standardBlockFrobenius (σ := (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv)
    (by norm_num : (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv (2 : ℚ) = 2) 0 1
  simpa only [standardBlock_frobenius, Int.cast_zero, Int.cast_neg, Int.cast_one,
    Nat.cast_one, div_one, zero_sub, neg_neg] using
    hasNewtonSlopes_internalHom (D := standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 1)
      (D' := standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 0 1) two_ne_zero
      (by norm_num) hs ht

-- Equal half-integral slopes give an internal endomorphism isocrystal of slope zero.
example :
    (internalHom (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 2)
      (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 2)).frobenius.HasNewtonSlopes 2
        (fun _ : Fin 2 × Fin 2 => 0) := by
  have hs := hasNewtonSlopes_standardBlockFrobenius (σ := (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv)
    (by norm_num : (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv (2 : ℚ) = 2) (-1) 2
  simpa only [standardBlock_frobenius, sub_self] using
    hasNewtonSlopes_internalHom (D := standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 2)
      (D' := standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 2) two_ne_zero
      (by norm_num) hs hs

example : Module.finrank ℚ
    (internalHom (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 2)
      (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 2)) = 4 := by
  rw [finrank_internalHom, finrank_standardBlock]

-- The empty block is allowed, and its internal Hom has rank zero.
example : Module.finrank ℚ (internalHom (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 0 0)
    (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero (-1) 1)) = 0 := by
  rw [finrank_internalHom, finrank_standardBlock, zero_mul]

-- The identity is a fixed vector in every internal endomorphism isocrystal.
example (D : FiniteIsocrystal (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)) :
    homFrobenius D D LinearMap.id = LinearMap.id := by
  rw [homFrobenius_eq_self_iff]
  intro x
  rfl
