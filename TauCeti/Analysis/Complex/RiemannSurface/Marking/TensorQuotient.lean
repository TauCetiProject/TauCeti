/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Marking
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Isotopy

/-!
# The marked-surface quotient in tensor isotopy orbits

A marking pulls the canonical almost complex structure of its carrier back to the reference
surface. Two marked surfaces are equivalent exactly when their pulled-back structures are
related by a pullback along a diffeomorphism smoothly ambient isotopic to the identity.

## Main declarations

* `TauCeti.MarkedRiemannSurface.toTensorIsotopyQuotient` embeds marked classes into the quotient
  by `I.almostComplexIsotopySetoid S` on the reference surface `S`.
* `TauCeti.MarkedRiemannSurface.toTensorIsotopyQuotient_mk` computes the image of a representative.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Chapter 1, §§1.4–1.5.
* The quotient descent and injectivity parallel `toRawMetricStrongQuotient` and
  `toRawMetricStrongQuotient_injective` in the Apache-2.0-licensed
  [MarkedMetricQuotient.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/MarkedMetricQuotient.lean#L165-L185).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.MarkedRiemannSurface

universe v uE uH uS

variable {E : Type uE} {H : Type uH} {S : Type uS}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] (o : Manifold.Orientation I S (Fin 2))

/-- Pullback along the marking embeds the marked-surface quotient into the isotopy orbit quotient
of smooth almost complex structures on the reference surface. -/
def toTensorIsotopyQuotient :
    Quotient (setoid.{v} o) ↪ Quotient (I.almostComplexIsotopySetoid S) := by
  have hRel (X Y : MarkedRiemannSurface.{v} o) :
      (setoid o).r X Y ↔
        (I.almostComplexIsotopySetoid S).r
          X.pullbackComplexStructure Y.pullbackComplexStructure := by
    rw [setoid_r_iff, ModelWithCorners.almostComplexIsotopySetoid_r_iff,
      ← equivalent_iff_pullbackComplexStructure Y X]
    exact ⟨Equivalent.symm, Equivalent.symm⟩
  refine ⟨Quotient.map pullbackComplexStructure (fun {X Y} hXY ↦ (hRel X Y).mp hXY), ?_⟩
  intro p q
  refine Quotient.inductionOn₂ p q fun X Y hXY ↦ ?_
  simp only [Quotient.map_mk] at hXY
  exact Quotient.sound ((hRel X Y).mpr (Quotient.exact hXY))

/-- The image of a marked representative is the isotopy orbit of its pulled-back structure. -/
@[simp]
theorem toTensorIsotopyQuotient_mk (X : MarkedRiemannSurface.{v} o) :
    toTensorIsotopyQuotient o (Quotient.mk (setoid o) X) =
      Quotient.mk (I.almostComplexIsotopySetoid S) X.pullbackComplexStructure :=
  (rfl)

end TauCeti.MarkedRiemannSurface
