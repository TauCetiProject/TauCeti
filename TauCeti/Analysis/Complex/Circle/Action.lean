/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The action of a monoid on `ℂ` through a character

For a continuous character `χ : G →ₜ* U(1)` of a monoid `G` with a topology, this file gives the
action of `G` on `ℂ` by `g • w = χ(g) w`. It is explicit data and not an instance, since there is one such
action for every character. The action commutes with the complex and the real scalars, is
continuous and is isometric.

## Main definitions

* `ContinuousMonoidHom.distribMulActionComplex χ`: the action of `G` on `ℂ` through `χ`.

## Main results

* `ContinuousMonoidHom.distribMulActionComplex_smul`: `g • w = χ(g) w`.
* `ContinuousMonoidHom.distribMulActionComplex_smul_eq_circle_smul`: the same with the action of
  `U(1)` on `ℂ`.
* `ContinuousMonoidHom.isIsometricSMul_distribMulActionComplex`: the action is isometric.
-/

public noncomputable section

namespace ContinuousMonoidHom

variable {G : Type*} [Monoid G] [TopologicalSpace G] (χ : G →ₜ* Circle)

/-- The action of `G` on `ℂ` through a continuous character `χ : G →ₜ* U(1)`, in which `g` acts as
multiplication by `χ g` (`ContinuousMonoidHom.distribMulActionComplex_smul`). It is explicit data,
not an instance: `ℂ` has one such action for every character, and the circle already acts on it by
multiplication. At a concrete group that already acts on `ℂ`, such as `Circle` (`Circle.instSMul`)
or `ℂˣ` (`Units.instSMul`), instance search can still find that action, which ignores `χ`, even
under `letI := χ.distribMulActionComplex`. So statements typed at such a group must use
`ContinuousMonoidHom.distribMulActionComplex_smul` or `TauCeti.CharacterLineBundle`, never `•`
under a `letI`. See library note [reducible non-instances]. -/
abbrev distribMulActionComplex : DistribMulAction G ℂ :=
  DistribMulAction.compHom ℂ (Circle.coeHom.comp (χ : G →* Circle))

/-- In the action of `G` on `ℂ` through `χ`, the element `g` acts as multiplication by `χ g`. Here
`G` is a variable, so `•` is the action through `χ`, also after specialising to `G = Circle`. -/
theorem distribMulActionComplex_smul (g : G) (w : ℂ) :
    letI := χ.distribMulActionComplex
    g • w = χ g * w :=
  (rfl)

/-- In the action of `G` on `ℂ` through `χ`, the element `g` acts as the element `χ g` of the circle
does. -/
theorem distribMulActionComplex_smul_eq_circle_smul (g : G) (w : ℂ) :
    letI := χ.distribMulActionComplex
    g • w = χ g • w := by
  rw [distribMulActionComplex_smul, Circle.smul_def, smul_eq_mul]

-- The next instances are propositions about the action `χ.distribMulActionComplex`, which their
-- types name; they provide no action.
instance smulCommClass_distribMulActionComplex :
    letI := χ.distribMulActionComplex; SMulCommClass G ℂ ℂ :=
  SMul.comp.smulCommClass (Circle.coeHom.comp (χ : G →* Circle))

instance smulCommClass_real_distribMulActionComplex :
    letI := χ.distribMulActionComplex; SMulCommClass G ℝ ℂ :=
  SMul.comp.smulCommClass (Circle.coeHom.comp (χ : G →* Circle))

instance continuousSMul_distribMulActionComplex :
    letI := χ.distribMulActionComplex; ContinuousSMul G ℂ :=
  MulAction.continuousSMul_compHom (f := Circle.coeHom.comp (χ : G →* Circle))
    (continuous_subtypeVal.comp (map_continuous χ))

/-- `G` acts on `ℂ` through `χ` by isometries. -/
instance isIsometricSMul_distribMulActionComplex :
    letI := χ.distribMulActionComplex; IsIsometricSMul G ℂ :=
  letI := χ.distribMulActionComplex
  ⟨fun g ↦ by
    simpa only [distribMulActionComplex_smul_eq_circle_smul] using isometry_smul ℂ (χ g)⟩

end ContinuousMonoidHom
