/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
import TauCeti.MeasureTheory.Measure.Haar.ContinuousMulEquiv

/-!
# The compact-dual Haar measure on the archimedean adelic unitary group

Let `E` be a CM field with CM type `Φ`, `s ∈ {±1}^n` a sign vector and `G_∞(s)` the archimedean
adelic unitary group (`TauCeti.infiniteAdelicUnitaryGroup`). This file defines the product of the
compact-dual Haar measures (`Matrix.unitaryGroupOf.compactDualMeasure`) on `G_∞(s)`, transported
along `(TauCeti.fockUnitaryEquiv Φ s).symm`. This is the Haar measure on `G_∞(s)` for which the
formal degrees of discrete-series representations are normalised.

## Main definitions

* `TauCeti.CMType.compactDualMeasure Φ s`: the product of the compact-dual measures on `G_∞(s)`
  transported along `(TauCeti.fockUnitaryEquiv Φ s).symm`.

## Main results

* `TauCeti.CMType.compactDualMeasure_def`: unfolding lemma for `compactDualMeasure`.
* `TauCeti.CMType.measurePreserving_fockUnitaryEquiv_compactDualMeasure`:
  `TauCeti.fockUnitaryEquiv Φ s` carries `compactDualMeasure` to the product of the local
  compact-dual measures.
* `TauCeti.CMType.isHaarMeasure_compactDualMeasure`: `compactDualMeasure` is a Haar measure on
  `G_∞(s)`.
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E) {n : ℕ}
  (s : Fin n → ℤˣ) [MeasurableSpace (Fock.unitaryGroup s)]

/-- The **compact-dual measure** on `G_∞(s)`: the product over the infinite places of the
compact-dual measures `Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)` of
`Fock.unitaryGroup s`, transported along `(fockUnitaryEquiv Φ s).symm`. This is the Haar measure
for which the formal degrees of discrete-series representations are normalised. -/
def compactDualMeasure [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] :
    Measure (infiniteAdelicUnitaryGroup E s) :=
  (Measure.pi fun _ : InfinitePlace E ↦
    Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)).map (fockUnitaryEquiv Φ s).symm

/-- Unfolding lemma for `TauCeti.CMType.compactDualMeasure`. -/
theorem compactDualMeasure_def [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] :
    Φ.compactDualMeasure s = (Measure.pi fun _ : InfinitePlace E ↦
      Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)).map
      (fockUnitaryEquiv Φ s).symm :=
  (rfl)

/-- `fockUnitaryEquiv Φ s` carries `Φ.compactDualMeasure s` to the product of the compact-dual
measures at the infinite places. -/
theorem measurePreserving_fockUnitaryEquiv_compactDualMeasure
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (Fock.unitaryGroup s)] :
    MeasurePreserving (fockUnitaryEquiv Φ s) (Φ.compactDualMeasure s)
      (Measure.pi fun _ : InfinitePlace E ↦
        Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)) := by
  set e := fockUnitaryEquiv Φ s
  refine ⟨(map_continuous e).measurable, ?_⟩
  rw [compactDualMeasure_def,
    Measure.map_map (map_continuous e).measurable (map_continuous e.symm).measurable,
    show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]

/-- The compact-dual measure on `G_∞(s)` is a Haar measure. -/
instance isHaarMeasure_compactDualMeasure [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (Fock.unitaryGroup s)] :
    (Φ.compactDualMeasure s).IsHaarMeasure :=
  haveI := Matrix.unitaryGroupOf.isHaarMeasure_compactDualMeasure
    (Fock.conjTranspose_signMatrix (ε := s)) (Fock.isUnit_signMatrix (ε := s))
  haveI := Measure.pi.isHaarMeasure fun _ : InfinitePlace E ↦
    Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)
  (fockUnitaryEquiv Φ s).symm.isHaarMeasure_map _

end TauCeti.CMType
