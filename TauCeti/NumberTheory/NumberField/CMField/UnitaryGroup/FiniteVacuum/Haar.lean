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
`TauCeti.WeilData.isVacuum_finiteVacuum_pi`, making the reproducing model of the finite datum
and finite vacuum available for this measure.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The finite vacuum is a vacuum for the finite datum and the product `λ` of the Haar measures
of the finite adeles normalized by `Ô`, so that `λ(Ôⁿ) = 1`. -/
instance isVacuum_finiteVacuum_pi :
    (W.finiteDatum n).IsVacuum
      (Measure.pi fun _ : n ↦ Measure.addHaarMeasure (integralAdelesPositiveCompacts (𝓞 E) E))
      (W.finiteVacuum n) :=
  W.isVacuum_finiteVacuum <| by
    rw [coe_piIntegralAdeles, Measure.pi_pi]
    simp [← coe_integralAdelesPositiveCompacts, Measure.addHaarMeasure_self]

end TauCeti.WeilData
