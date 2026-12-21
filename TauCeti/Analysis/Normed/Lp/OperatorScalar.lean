/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Scalars and products of bounded operators on `lp`

For bounded operators on `lp E p`, multiplication is composition, and scalars pass through it:
`a * c • b = c • (a * b)` and `c • a * b = c • (a * b)`. Mathlib obtains the corresponding
`SMulCommClass` and `IsScalarTower` instances from the algebra structure on `F →L[𝕜] F`, which is
stated over the normed additive group structure of `F`. When the space is written as `lp E p`
itself, its additive structure is elaborated through `AddSubmonoidClass` instead. The two are
definitionally equal but not at instance transparency, so instance search does not find the
generic instances and lemmas such as `mul_smul_comm` and `smul_mul_assoc` fail to apply. This file
records the two instances directly, from `ContinuousLinearMap.comp_smul` and
`ContinuousLinearMap.smul_comp`.

## Main statements

* `lp.smulCommClass_continuousLinearMap`: `a * c • b = c • (a * b)` for operators on `lp E p`.
* `lp.isScalarTower_continuousLinearMap`: `c • a * b = c • (a * b)` for operators on `lp E p`.
-/

public section

open scoped ENNReal

namespace lp

variable {𝕜 α : Type*} {E : α → Type*} {p : ℝ≥0∞} [NormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [Fact (1 ≤ p)]

/-- Scalars commute with multiplication of bounded operators on `lp E p`:
`a * c • b = c • (a * b)`. -/
instance smulCommClass_continuousLinearMap :
    SMulCommClass 𝕜 (lp E p →L[𝕜] lp E p) (lp E p →L[𝕜] lp E p) :=
  ⟨fun c a b ↦ (a.comp_smul c b).symm⟩

/-- Scalars associate with multiplication of bounded operators on `lp E p`:
`c • a * b = c • (a * b)`. -/
instance isScalarTower_continuousLinearMap :
    IsScalarTower 𝕜 (lp E p →L[𝕜] lp E p) (lp E p →L[𝕜] lp E p) :=
  ⟨fun c a b ↦ ContinuousLinearMap.smul_comp c a b⟩

end lp
