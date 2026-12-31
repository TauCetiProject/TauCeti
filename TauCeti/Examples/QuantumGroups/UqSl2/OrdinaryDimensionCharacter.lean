/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.OrdinaryDimensionCharacter

/-!
# Checks for the ordinary dimension character of `U_q(sl₂)`

These ordinary-import checks specialize to `q = 2`. In particular the negative sign line has
ordinary dimension `+1`; this is deliberately different from its intended quantum dimension
`-1`, which is not imported or used here.
-/

public noncomputable section

namespace TauCeti.UqSl2

local instance : Fact ((2 : ℂ) ≠ 0) := ⟨by norm_num⟩

private theorem generic_two : IsGenericQuantumParameter (2 : ℂ) :=
  isGenericQuantumParameter_iff.mpr ⟨by norm_num, fun r hr hpow => by
    have hnat : 2 ^ r = 1 := Nat.cast_injective (R := ℂ) (by simpa using hpow)
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hr
    omega⟩

example : ordinaryDimChar (2 : ℂ)
    (SplitK0.of (.of (LadderModule (2 : ℂ) 0 (1 : ℤˣ)))) = 1 := by
  rw [ordinaryDimChar_of_ladderModule]
  norm_num

example : ordinaryDimChar (2 : ℂ)
    (SplitK0.of (.of (LadderModule (2 : ℂ) 0 (-1 : ℤˣ)))) = 1 := by
  rw [ordinaryDimChar_of_ladderModule]
  norm_num

example : ordinaryDimChar (2 : ℂ)
    (SplitK0.of (.of (LadderModule (2 : ℂ) 1 (1 : ℤˣ)))) = 2 := by
  rw [ordinaryDimChar_of_ladderModule]
  norm_num

example : ordinaryDimChar (2 : ℂ)
    (SplitK0.of (.of (LadderModule (2 : ℂ) 2 (-1 : ℤˣ)))) = 3 := by
  rw [ordinaryDimChar_of_ladderModule]
  norm_num

example : (2 : ℤ) * 2 = 1 + 3 := by
  have h := congrArg (ordinaryDimChar (2 : ℂ))
    (of_ladderModule_mul_of_ladderModule generic_two 1 1 (1 : ℤˣ) (1 : ℤˣ))
  norm_num at h ⊢

example : (1 + 1) * (1 + 1) =
    ∑ j ∈ Finset.range (min 1 1 + 1), (1 + 1 - 2 * j + 1) :=
  clebschGordan_ordinaryDimension_nat (2 : ℂ) generic_two 1 1

example (x : repRing (2 : ℂ)) :
    characterAugmentation (repRingCharacter generic_two x) = ordinaryDimChar (2 : ℂ) x :=
  characterAugmentation_repRingCharacter (2 : ℂ) generic_two x

end TauCeti.UqSl2
