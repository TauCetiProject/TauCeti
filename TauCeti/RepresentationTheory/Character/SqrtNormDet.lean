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
# The square root of the norm of the determinant character

For a representation over a seminormed commutative ring with multiplicative norm,
compose the determinant character with the character `x ↦ ‖x‖ ^ (1 / 2)` on units.
This gives a complex character with positive real values. Over the reals it
takes the value `√|det ρ(g)|` even on elements of negative determinant.
-/

public noncomputable section

namespace Representation

open TauCeti

variable {𝕜 G V : Type*} [SeminormedCommRing 𝕜] [NormOneClass 𝕜] [NormMulClass 𝕜]
  [Group G] [AddCommGroup V] [Module 𝕜 V] (ρ : Representation 𝕜 G V)

/-- The complex character given by the positive square root of the norm of the determinant. -/
def sqrtNormDetChar : G →* ℂˣ :=
  (normCpowCharacter 𝕜 (1 / 2)).toMonoidHom.comp ρ.detChar

/-- The value at `g` is the positive real square root of `‖det ρ(g)‖`. -/
@[simp]
theorem coe_sqrtNormDetChar_apply (g : G) :
    (ρ.sqrtNormDetChar g : ℂ) = Real.sqrt ‖LinearMap.det (ρ g)‖ := by
  rw [sqrtNormDetChar, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass, coe_normCpowCharacter_apply, coe_detChar_apply,
    Complex.ofReal_sqrt_eq_cpow (norm_nonneg _)]

/-- Squaring the character recovers the norm of the determinant. -/
theorem sqrtNormDetChar_sq (g : G) :
    (ρ.sqrtNormDetChar g : ℂ) ^ 2 = (‖LinearMap.det (ρ g)‖ : ℝ) := by
  rw [coe_sqrtNormDetChar_apply, Complex.sq_ofReal_sqrt (norm_nonneg _)]

variable (𝕜 G V) in
/-- For a trivial representation the character is trivial. -/
@[simp]
theorem sqrtNormDetChar_trivial : (trivial 𝕜 G V).sqrtNormDetChar = 1 := by
  rw [sqrtNormDetChar, detChar_trivial, MonoidHom.comp_one]

/-- The square root of the determinant norm commutes with precomposition. -/
@[simp]
theorem sqrtNormDetChar_comp {H : Type*} [Group H] (f : H →* G) :
    sqrtNormDetChar (ρ.comp f) = ρ.sqrtNormDetChar.comp f := by
  unfold sqrtNormDetChar
  rw [detChar_comp, MonoidHom.comp_assoc]

variable {W : Type*} [AddCommGroup W] [Module 𝕜 W]

/-- Isomorphic representations give the same square root of the determinant norm. -/
theorem Equiv.sqrtNormDetChar_eq {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}
    (φ : ρ.Equiv σ) : ρ.sqrtNormDetChar = σ.sqrtNormDetChar := by
  unfold sqrtNormDetChar
  rw [φ.detChar_eq]

/-- On a direct sum of finite free representations the character is the product of the
characters of the summands. -/
@[simp]
theorem sqrtNormDetChar_prod [Module.Free 𝕜 V] [Module.Finite 𝕜 V]
    [Module.Free 𝕜 W] [Module.Finite 𝕜 W] (σ : Representation 𝕜 G W) :
    (ρ.prod σ).sqrtNormDetChar = ρ.sqrtNormDetChar * σ.sqrtNormDetChar := by
  unfold sqrtNormDetChar
  rw [detChar_prod, MonoidHom.comp_mul]

end Representation
