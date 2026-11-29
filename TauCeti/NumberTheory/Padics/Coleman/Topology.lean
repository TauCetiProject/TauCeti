/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.Padics.Coleman.Norm
public import TauCeti.RingTheory.Norm.Units

import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.Group.Units

/-!
# Continuity of Coleman operators

For a prime `p` and `(p)`-adically complete ring `O` equipped with its `(p)`-adic topology, this
file proves continuity of Coleman's multiplication matrix `leftMulMatrix`, trace `trace`, norm
`norm`, and unit norm `@TauCeti.Algebra.normUnits O⟦X⟧ _ O⟦X⟧ _ (frobeniusAlgebra O p)` in the
coefficientwise topology `PowerSeries.WithPiTopology` on `O⟦X⟧`. (Continuity of
`PowerSeries.frobeniusSubst` and `PowerSeries.frobeniusCoord` sits in
`TauCeti.RingTheory.PowerSeries.FrobeniusBasis`.)

## Main results

* `TauCeti.Coleman.continuous_leftMulMatrix`: `leftMulMatrix p O` is continuous for the
  coefficientwise topology on `O⟦X⟧` when `O` has its `(p)`-adic topology.
* `TauCeti.Coleman.continuous_trace`: `trace p O` is continuous for the coefficientwise topology
  on `O⟦X⟧` when `O` has its `(p)`-adic topology.
* `TauCeti.Coleman.continuous_norm`: `norm p O` is continuous for the coefficientwise topology on
  `O⟦X⟧` when `O` has its `(p)`-adic topology.
* `TauCeti.Coleman.continuous_normUnits`: `TauCeti.Algebra.normUnits` for `frobeniusAlgebra O p`
  is continuous for the coefficientwise topology on `O⟦X⟧` when `O` has its `(p)`-adic topology.

## References

* R. F. Coleman, *Division Values in Local Fields*, Invent. Math. 53 (1979), §§II, IV.
* R. Sharifi, *Iwasawa Theory*, §5.4.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions* (2025), Ch. 10.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology Topology

namespace TauCeti.Coleman

variable {p : ℕ} {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- Coleman's left-multiplication matrix `leftMulMatrix p O` is continuous for the coefficientwise
topology on `O⟦X⟧` when `O` has its `(p)`-adic topology. -/
theorem continuous_leftMulMatrix (hAdic : IsAdic (Ideal.span {(p : O)})) :
    Continuous (leftMulMatrix p O) :=
  continuous_matrix fun i j ↦ by
    simp_rw [leftMulMatrix_apply]
    split_ifs
    · exact PowerSeries.continuous_frobeniusCoord hAdic _
    · exact (PowerSeries.continuous_frobeniusCoord hAdic _).mul continuous_const

/-- Coleman's trace operator is continuous for the coefficientwise topology on `O⟦X⟧` when `O` has
its `(p)`-adic topology. -/
theorem continuous_trace (hAdic : IsAdic (Ideal.span {(p : O)})) : Continuous (trace p O) :=
  (continuous_const.mul (PowerSeries.continuous_frobeniusCoord hAdic _)).congr fun f ↦
    (trace_eq_p_mul_frobeniusCoord_zero f).symm

/-- Coleman's norm operator is continuous for the coefficientwise topology on `O⟦X⟧` when `O` has
its `(p)`-adic topology. -/
theorem continuous_norm (hAdic : IsAdic (Ideal.span {(p : O)})) : Continuous (norm p O) :=
  (continuous_leftMulMatrix hAdic).matrix_det.congr fun f ↦ (norm_eq_det_leftMulMatrix f).symm

/-- Coleman's norm on units `@TauCeti.Algebra.normUnits O⟦X⟧ _ O⟦X⟧ _ (frobeniusAlgebra O p)`
is continuous for the coefficientwise topology on `O⟦X⟧` when `O` has its `(p)`-adic
topology. -/
theorem continuous_normUnits (hAdic : IsAdic (Ideal.span {(p : O)})) :
    Continuous (@TauCeti.Algebra.normUnits O⟦X⟧ _ O⟦X⟧ _ (frobeniusAlgebra O p)) :=
  (Units.continuous_map (continuous_norm hAdic)).congr fun f ↦ Units.ext <| by
    rw [Units.coe_map, @TauCeti.Algebra.coe_normUnits O⟦X⟧ _ O⟦X⟧ _ (frobeniusAlgebra O p),
      norm_eq_algebraNorm]

end TauCeti.Coleman
