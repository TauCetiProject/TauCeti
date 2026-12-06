/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.IdealClassBridge
public import TauCeti.NumberTheory.NumberField.Global.Orders.RayClass

/-!
# Elliptic invariants of invertible ideal classes

## Provenance

Based on Xiangmiao Yin’s [finite-exception argument for Cox (11.31)](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L230-L260).
-/

public noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields.IdealClassMonoid

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}

/-- The elliptic invariant of an invertible ideal class of the oriented quadratic order. -/
def picJInvariant (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : Pic O) : ℂ :=
  ((picEquivUnits O c : (IdealClassMonoid O)ˣ) : IdealClassMonoid O).jInvariant hK hσ

/-- The elliptic invariant of an invertible class is an algebraic integer. -/
theorem isIntegral_picJInvariant (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : Pic O) :
    IsIntegral ℤ (picJInvariant hK hσ c) :=
  isIntegral_jInvariant (O := O) hK hσ ((picEquivUnits O c).val)

/-- Invertible classes are distinguished by their elliptic invariants. -/
theorem picJInvariant_injective (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) : Function.Injective (picJInvariant (O := O) hK hσ) :=
  (jInvariant_injective hK hσ).comp (Units.val_injective.comp (picEquivUnits O).injective)

/-- On the class of an invertible ideal, the Picard invariant is its fractional-ideal invariant. -/
@[simp]
theorem picJInvariant_mkPic (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.invertibleProperFractionalIdeals) :
    picJInvariant hK hσ (O.mkPic I) =
      O.jInvariant hK hσ ⟨I, I.isUnit.mem_nonZeroDivisors⟩ := by
  rw [picJInvariant, picEquivUnits_mkPic, coe_unitsMk, jInvariant_mk]

end TauCeti.GlobalNumberFields.IdealClassMonoid
