/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SquareRoot

/-!
# The bounded commutant of a positive self-adjoint square root

A bounded operator intertwines a positive self-adjoint partial operator with itself
exactly when it intertwines its positive square root with itself. Both sides include
preservation of the entire operator domain and equality of the actions there.

The forward direction uses the square-root pushforward of the original spectral PVM.
The reverse direction uses the squaring pushforward and the full adjoint-product
identity. The square-root domain may be larger than the original operator domain.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space* (2012),
  Sections 5.3 and 5.5, for positive square roots and spectral calculus.
-/

public section

noncomputable section

open MeasureTheory TauCeti

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- A positive self-adjoint operator and its positive square root have the same bounded
commutant, with domain preservation and action equality on their respective full domains. -/
theorem intertwines_sqrtPosPart_iff (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) (X : H →L[ℂ] H) :
    (A.sqrtPosPart hA).Intertwines (A.sqrtPosPart hA) X ↔ A.Intertwines A X := by
  let Q := A.sqrtPosPart hA
  have hQ : IsSelfAdjoint Q := hA.isSelfAdjoint_sqrtPosPart
  have hroot : Q.spectralPVM hQ = (A.spectralPVM hA).map
      (fun t : ℝ ↦ Real.sqrt (max t 0)) ((measurable_id.max measurable_const).sqrt) :=
    hQ.spectralPVM_eq_map_of_spectralIntegral_ofReal_eq _ _
      hA.sqrtPosPart_eq_spectralIntegral_ofReal.symm
  have hsq : Q.adjointComp = A := hA.adjointComp_sqrtPosPart hpos
  have hsquare : A.spectralPVM hA = (Q.spectralPVM hQ).map
      (fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2) := by
    simpa only [hsq] using hQ.spectralPVM_adjointComp_eq_map_sq
  constructor
  · intro h
    have hc := (hQ.intertwines_iff_forall_commute_spectralPVM_proj X).mp h
    apply (hA.intertwines_iff_forall_commute_spectralPVM_proj X).mpr
    intro B hB
    rw [hsquare, ProjValMeasure.map_proj]
    exact hc _ _
  · intro h
    have hc := (hA.intertwines_iff_forall_commute_spectralPVM_proj X).mp h
    apply (hQ.intertwines_iff_forall_commute_spectralPVM_proj X).mpr
    intro B hB
    rw [hroot, ProjValMeasure.map_proj]
    exact hc _ _

end IsSelfAdjoint
