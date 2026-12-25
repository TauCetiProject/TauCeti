/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.DedekindEta.Character
import TauCeti.NumberTheory.ModularForms.LevelOne.CubeRootJ

/-!
# Checks for the characters of `SL(2, ℤ)` and weight reduction

The cubic character of `E₄ / η⁸` is `(ε²)⁻⁴`, which is also `(ε²)⁸` because
`-4 ≡ 8 (mod 12)`. Division of the weight-four form `E₄` by `η⁸` gives the weight-zero
weak form on `Γ(3)`.

-/

public section

open TauCeti.ModularForm
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.EtaCharacter

/-- The cubic character `(ε²)⁻⁴` of `E₄ / η⁸` is `(ε²)⁸`, and not `(ε²)⁴`. -/
example : cubeRootJCharacter = etaMultiplierSqHom ^ (8 : ℤ) ∧
    cubeRootJCharacter ≠ etaMultiplierSqHom ^ (4 : ℤ) := by
  rw [cubeRootJCharacter_def, etaMultiplierSqHom_zpow_eq_zpow_iff, Ne,
    etaMultiplierSqHom_zpow_eq_zpow_iff]
  decide

/-- The analytic cube root is the weight-zero weak form on `Γ(3)`. -/
example : IsWeakForm (CongruenceSubgroup.Gamma 3) 0 cubeRootJ :=
  isWeakForm_cubeRootJ

end TauCeti.Examples.EtaCharacter
