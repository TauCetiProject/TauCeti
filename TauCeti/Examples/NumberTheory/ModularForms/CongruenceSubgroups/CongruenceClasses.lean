/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CongruenceClasses.Ihara
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CongruenceClasses.Principal

/-!
# Checks for congruence classes: `H¹_cong(Γ(3), 𝔽₅) = 0`

Multiplication by `6 · 3 = 18` is injective on `𝔽₅`, so every congruence class of `Γ(3)` with
values in `𝔽₅` is zero, both as a character and as a class in `H¹(Γ(3), 𝔽₅)` for the trivial
action. Ordinary `H¹(Γ(3), 𝔽₅)` is not zero, since `Γ(3)` is free of rank three; so at level `3`
with `𝔽₅` coefficients a kernel consisting of congruence classes is zero. In particular the
difference of the two degeneracy pullbacks from `Γ(3)` to `Γ(3) ∩ Γ₀(2)` is injective on characters
with values in `𝔽₅`.
-/

public section

open CongruenceSubgroup

namespace TauCeti.Examples.CongruenceClasses

/-- Multiplication by `6 · 3 = 18` is injective on `𝔽₅`. -/
theorem isSMulRegular_zmod_five : IsSMulRegular (ZMod 5) (6 * 3) := by
  unfold IsSMulRegular Function.Injective
  decide

/-- The congruence classes of `Γ(3)` with values in `𝔽₅` are zero. -/
theorem congruenceClasses_Gamma_three_zmod_five :
    congruenceClasses (Gamma 3) (ZMod 5) (ZMod 5) = ⊥ :=
  congruenceClasses_Gamma_eq_bot isSMulRegular_zmod_five

/-- `H¹_cong(Γ(3), 𝔽₅) = 0` for the trivial action of `Γ(3)` on `𝔽₅`. -/
theorem congruenceClassesH1_Gamma_three_zmod_five :
    congruenceClassesH1 (Gamma 3) (Rep.trivial (ZMod 5) (Gamma 3) (ZMod 5)) = ⊥ :=
  congruenceClassesH1_Gamma_eq_bot _ isSMulRegular_zmod_five

/-- For `N = 3` and `p = 2`, the difference of the two degeneracy pullbacks is injective on
characters with values in `𝔽₅`. -/
theorem gammaAwayDegeneracyDiff_three_two_zmod_five_injective :
    Function.Injective (gammaAwayDegeneracyDiff (ZMod 5) (ZMod 5) (by decide : Nat.Coprime 2 3)) :=
  gammaAwayDegeneracyDiff_injective _ isSMulRegular_zmod_five

end TauCeti.Examples.CongruenceClasses
