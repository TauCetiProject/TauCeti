/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.Equivalence
import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.GlobalGauge

/-!
# Global potentials of rough connections

In dimension `d ≥ 3`, every rough connection (`TauCeti.CompactMatrixStructureGroup.RoughConnection`)
on a ball, or on the whole space, is equivalent to the connection of a global potential
`A ∈ W^{1,d/2}_loc(X)` on the trivial bundle. The same holds on every open set `X` with a `C²`
diffeomorphism onto a finite-dimensional vector space. This follows from the existence of global
gauges (`ClosedSubgroup.RoughBundle.isEquivalent_trivial_of_chart`).

The statements are qualitative. Bounds for `A` in terms of the local potentials are in
`TauCeti.Analysis.PDE.YangMills.Rough.Connection.GlobalPotential.Bounds`.

## Main results

* `TauCeti.CompactMatrixStructureGroup.RoughConnection.exists_isEquivalent_ofPotential_of_chart`
* `TauCeti.CompactMatrixStructureGroup.RoughConnection.exists_isEquivalent_ofPotential_of_top`
* `TauCeti.CompactMatrixStructureGroup.RoughConnection.exists_isEquivalent_ofPotential_of_ball`

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace ClosedSubgroup

namespace TauCeti.CompactMatrixStructureGroup.RoughConnection

universe w₁ w₂

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {X : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Global potentials on an open set diffeomorphic to a vector space.** In dimension `d ≥ 3`, let
`χ` be a `C²` diffeomorphism from `X` onto a finite-dimensional normed space `F`. Then every rough
connection on `X` is equivalent to the one of a global potential of class `W^{1,d/2}_loc(X)`. -/
theorem exists_isEquivalent_ofPotential_of_chart {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (D : RoughConnection.{w₁} S X μ)
    (hd : 3 ≤ finrank ℝ E) (χ : OpenPartialHomeomorph E F) (hs : χ.source = X)
    (ht : χ.target = univ) (hχ : ContDiffOn ℝ 2 χ X) (hχ' : ContDiff ℝ 2 χ.symm) :
    ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra) (hA : S.IsRoughPotential X A μ),
      D.IsEquivalent (ofPotential.{w₂} hA) :=
  (isEquivalent_bundle_trivial_iff hd).1 (D.bundle.isEquivalent_trivial_of_chart hd χ hs ht hχ hχ')

/-- **Global potentials on the whole space.** In dimension `d ≥ 3`, every rough connection on `E` is
equivalent to the one of a global potential of class `W^{1,d/2}_loc(E)`. -/
theorem exists_isEquivalent_ofPotential_of_top (D : RoughConnection.{w₁} S (⊤ : Opens E) μ)
    (hd : 3 ≤ finrank ℝ E) :
    ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra) (hA : S.IsRoughPotential ⊤ A μ),
      D.IsEquivalent (ofPotential.{w₂} hA) :=
  (isEquivalent_bundle_trivial_iff hd).1 (D.bundle.isEquivalent_trivial_of_top hd)

/-- **Global potentials on balls.** In dimension `d ≥ 3`, every rough connection on a ball `B` is
equivalent to the one of a global potential of class `W^{1,d/2}_loc(B)`. -/
theorem exists_isEquivalent_ofPotential_of_ball {c : E} {r : ℝ}
    (D : RoughConnection.{w₁} S ⟨Metric.ball c r, Metric.isOpen_ball⟩ μ) (hd : 3 ≤ finrank ℝ E) :
    ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra)
      (hA : S.IsRoughPotential ⟨Metric.ball c r, Metric.isOpen_ball⟩ A μ),
      D.IsEquivalent (ofPotential.{w₂} hA) :=
  (isEquivalent_bundle_trivial_iff hd).1 (D.bundle.isEquivalent_trivial_of_ball hd)

end TauCeti.CompactMatrixStructureGroup.RoughConnection
