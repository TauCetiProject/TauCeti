/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter

/-!
# The characters `|det| ^ s` of the general linear group

For a commutative normed ring `𝕜` with multiplicative norm and `s ∈ ℂ`, this file defines the
continuous character `g ↦ ‖det g‖ ^ s` of `GL n 𝕜`, the composition of the determinant with
`TauCeti.normCpowCharacter 𝕜 s`.

## Main declarations

* `Matrix.GeneralLinearGroup.normDetCpowCharacter`: the character `g ↦ ‖det g‖ ^ s`.
* `Matrix.GeneralLinearGroup.coe_normDetCpowCharacter_apply`: its values.
* `Matrix.GeneralLinearGroup.norm_coe_normDetCpowCharacter_apply`: their absolute values.
-/

public noncomputable section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [NormedCommRing 𝕜] [NormOneClass 𝕜]
  [NormMulClass 𝕜]

/-- The character `g ↦ ‖det g‖ ^ s` of `GL n 𝕜`, for a complex exponent `s`. -/
def normDetCpowCharacter (s : ℂ) : GL n 𝕜 →ₜ* ℂˣ :=
  (normCpowCharacter 𝕜 s).comp ⟨det, GeneralLinearGroup.continuous_det⟩

/-- `normDetCpowCharacter n 𝕜 s` is the determinant followed by `normCpowCharacter 𝕜 s`. -/
theorem normDetCpowCharacter_def (s : ℂ) :
    normDetCpowCharacter n 𝕜 s =
      (normCpowCharacter 𝕜 s).comp ⟨det, GeneralLinearGroup.continuous_det⟩ :=
  (rfl)

variable {n}

/-- The value of `normDetCpowCharacter n 𝕜 s` at `g` is `‖det g‖ ^ s`. -/
@[simp]
theorem coe_normDetCpowCharacter_apply (s : ℂ) (g : GL n 𝕜) :
    (normDetCpowCharacter n 𝕜 s g : ℂ) = (‖(g.det : 𝕜)‖ : ℂ) ^ s :=
  coe_normCpowCharacter_apply 𝕜 s g.det

/-- The absolute value of `normDetCpowCharacter n 𝕜 s` at `g` is `‖det g‖ ^ re s`. -/
theorem norm_coe_normDetCpowCharacter_apply (s : ℂ) (g : GL n 𝕜) :
    ‖(normDetCpowCharacter n 𝕜 s g : ℂ)‖ = ‖(g.det : 𝕜)‖ ^ s.re :=
  norm_coe_normCpowCharacter_apply 𝕜 s g.det

variable (n)

/-- The exponent `0` gives the trivial character. -/
@[simp]
theorem normDetCpowCharacter_zero : normDetCpowCharacter n 𝕜 0 = 1 :=
  ContinuousMonoidHom.ext fun g ↦ Units.ext <| by simp

/-- Adding exponents multiplies the characters. -/
@[simp]
theorem normDetCpowCharacter_add (s t : ℂ) :
    normDetCpowCharacter n 𝕜 (s + t) = normDetCpowCharacter n 𝕜 s * normDetCpowCharacter n 𝕜 t :=
  ContinuousMonoidHom.ext fun g ↦ by
    simp only [normDetCpowCharacter, normCpowCharacter_add, ContinuousMonoidHom.coe_comp,
      Function.comp_apply, mul_apply]

end Matrix.GeneralLinearGroup
