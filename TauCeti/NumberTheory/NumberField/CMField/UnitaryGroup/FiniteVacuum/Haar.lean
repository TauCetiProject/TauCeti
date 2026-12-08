/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import TauCeti.NumberTheory.NumberField.Countable

/-!
# The finite vacuum for the normalized product Haar measure

The product of the Haar measures on the finite adeles normalized by the integral adeles gives
the lattice `Ôⁿ` mass one. Thus `TauCeti.WeilData.isVacuum_finiteVacuum` supplies the instance
`TauCeti.WeilData.isVacuum_finiteVectorMeasure`, making the reproducing model of the finite
datum and finite vacuum available for this measure.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

omit [IsCMField E] [DecidableEq n] in
/-- The lattice `Ôⁿ` has mass one for the finite vector measure. -/
theorem finiteVectorMeasure_piIntegralAdeles :
    finiteVectorMeasure (𝓞 E) E n (piIntegralAdeles (𝓞 E) E n) = 1 := by
  rw [coe_piIntegralAdeles]
  exact finiteVectorMeasure_integral _ _ _

omit [IsCMField E] [DecidableEq n] in
/-- The lattice `Ôⁿ` has real mass one for the finite vector measure. -/
theorem measureReal_piIntegralAdeles :
    (finiteVectorMeasure (𝓞 E) E n).real (piIntegralAdeles (𝓞 E) E n) = 1 := by
  rw [Measure.real, finiteVectorMeasure_piIntegralAdeles, ENNReal.toReal_one]

omit [IsCMField E] [DecidableEq n] in
/-- A function that is constantly `c` on `Ôⁿ` has mean `c` over `Ôⁿ`. -/
theorem setIntegral_piIntegralAdeles_of_forall_eq {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {g : (n → FiniteAdeleRing (𝓞 E) E) → Y} {c : Y}
    (hc : ∀ x ∈ piIntegralAdeles (𝓞 E) E n, g x = c) :
    ∫ x in (piIntegralAdeles (𝓞 E) E n : Set (n → FiniteAdeleRing (𝓞 E) E)), g x
      ∂finiteVectorMeasure (𝓞 E) E n = c := by
  rw [setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet hc, setIntegral_const,
    measureReal_piIntegralAdeles, one_smul]

/-- The finite vacuum is a vacuum for the finite datum and the finite vector measure
`finiteVectorMeasure (𝓞 E) E n`, the product of the Haar measures of the finite adeles
normalized by `Ô`, which gives `Ôⁿ` mass one. -/
instance isVacuum_finiteVectorMeasure :
    (W.finiteDatum n).IsVacuum (finiteVectorMeasure (𝓞 E) E n) (W.finiteVacuum n) :=
  W.isVacuum_finiteVacuum finiteVectorMeasure_piIntegralAdeles

end TauCeti.WeilData
