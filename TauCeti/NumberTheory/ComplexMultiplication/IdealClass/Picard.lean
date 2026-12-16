/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Period
public import TauCeti.NumberTheory.ComplexMultiplication.HomothetyClass

/-!
# Elliptic invariants of invertible ideal classes

The identification of the Picard group with the units of the ideal-class monoid gives an
injective map from invertible ideal classes to their elliptic invariants. These values are
algebraic integers, and the map agrees with the invariant of a representative fractional ideal
and with the invariant of the homothety class of lattices attached to the Picard class
(`TauCeti.GlobalNumberFields.NumberFieldOrder.j_picEquivHomothetyClass`).

## Provenance

Xiangmiao Yin proves that the elliptic invariant distinguishes invertible ideal classes in
[the formalization of Cox, Theorem 10.9](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Orders.lean#L1307-L1319).
-/

public noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields

namespace IdealClassMonoid

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}

/-- The elliptic invariant of an invertible ideal class of `O` at the nonreal embedding `σ`. -/
def picJInvariant (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : Pic O) : ℂ :=
  ((picEquivUnits O c : (IdealClassMonoid O)ˣ) : IdealClassMonoid O).jInvariant hK hσ

/-- The Picard invariant agrees with the ideal-class invariant through the identification of
the Picard group with the units of the ideal-class monoid. -/
theorem picJInvariant_def (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : Pic O) :
    picJInvariant hK hσ c = (picEquivUnits O c).val.jInvariant hK hσ :=
  (rfl)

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
  rw [picJInvariant_def, picEquivUnits_mkPic, coe_unitsMk, jInvariant_mk]

end IdealClassMonoid

namespace NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}

/-- The homothety class of lattices attached to a Picard class has the elliptic invariant of
that class. -/
@[simp↓]
theorem j_picEquivHomothetyClass (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ}
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : Pic O) :
    (picEquivHomothetyClass hK hσ c : PeriodPairHomothetyClass).j =
      IdealClassMonoid.picJInvariant hK hσ c := by
  rw [coe_picEquivHomothetyClass, IdealClassMonoid.j_homothetyClass,
    IdealClassMonoid.picJInvariant_def]

end NumberFieldOrder

end TauCeti.GlobalNumberFields
