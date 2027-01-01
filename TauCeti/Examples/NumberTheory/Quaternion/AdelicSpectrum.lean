/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Adelic.Spectrum
import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units

/-!
# Checks: an invariant measure on the adelic quotient of a quaternion division algebra

The spectral theorems for a quaternion division algebra `D` take a finite right invariant measure on
`Dˣ \ D(𝔸)¹`. The general theorem on compact quotients by discrete subgroups applies to this
quotient, so there is a nonzero one.
-/

public section

open MeasureTheory MulAction NumberField TauCeti.GlobalNumberFields TauCeti.QuaternionAlgebra
open scoped NumberField.AdeleRing Quaternion

namespace TauCeti.Examples.AdelicSpectrum

example {F : Type*} [Field F] [NumberField F] (a b : Fˣ) [IsDomain ℍ[F,(a : F),(b : F)]]
    [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
    [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
    [MeasurableSpace (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])]
    [BorelSpace (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])] :
    ∃ ν : Measure (orbitRel.Quotient (rationalUnitsSubgroupOfNormOne a b)
        (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])),
      SMulInvariantMeasure (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])ᵐᵒᵖ
        _ ν ∧ IsFiniteMeasure ν ∧ ν ≠ 0 :=
  (rationalUnitsSubgroupOfNormOne a b).exists_smulInvariantMeasure_isFiniteMeasure_ne_zero

end TauCeti.Examples.AdelicSpectrum
