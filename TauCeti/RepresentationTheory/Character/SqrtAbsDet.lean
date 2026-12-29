/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
import TauCeti.Analysis.Complex.Sqrt

/-!
# The positive square root of the absolute determinant character

Compose the real determinant character with the character `x ↦ |x| ^ (1 / 2)` of
the real units. This gives a complex character with positive real values even
when the representation has elements of negative determinant.
-/

public noncomputable section

namespace Representation

open TauCeti

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V)

/-- The complex character given by the positive square root of the absolute determinant. -/
def sqrtAbsDetChar : G →* ℂˣ :=
  (normCpowCharacter ℝ (1 / 2)).toMonoidHom.comp ρ.detChar

/-- The character at `g` is the positive real square root of `|det ρ(g)|`. -/
@[simp]
theorem coe_sqrtAbsDetChar_apply (g : G) :
    (ρ.sqrtAbsDetChar g : ℂ) = Real.sqrt |LinearMap.det (ρ g)| := by
  rw [sqrtAbsDetChar, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass, coe_normCpowCharacter_apply, coe_detChar_apply,
    Real.norm_eq_abs, Complex.ofReal_sqrt_eq_cpow (abs_nonneg _)]

/-- Squaring the character recovers the absolute value of the determinant. -/
theorem sqrtAbsDetChar_sq (g : G) :
    (ρ.sqrtAbsDetChar g : ℂ) ^ 2 = (|LinearMap.det (ρ g)| : ℝ) := by
  rw [coe_sqrtAbsDetChar_apply, Complex.sq_ofReal_sqrt (abs_nonneg _)]

end Representation
