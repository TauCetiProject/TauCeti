/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Interface.Graph
public import TauCeti.Analysis.InnerProductSpace.Euclidean.InterfaceOperator

/-!
# The interface quadratic form of a cluster

For a cluster `Ω` with interface areas `A_ij` (`TauCeti.Cluster.interfaceArea`), the interface
quadratic form is `⟨a, L_A a⟩ = Σ_{i<j} A_ij (a_i − a_j)²`, with `L_A` the interface operator
(`TauCeti.interfaceOperator`) of the real numbers `A_ij`. For a `C¹` weight in dimension `n ≥ 2`,
if every cell has positive weighted measure, `L_A` is positive definite on the tangent space
`E^{(q−1)}` of the simplex (`TauCeti.Cluster.inner_interfaceOperator_self_pos`): the interface
graph is connected (`TauCeti.Cluster.interfaceGraph_connected`), and the interface areas are
finite, being bounded by the total perimeter, so positive along its edges.

When the weighted measure is a probability measure, every cell having positive measure says that
the vector of cell measures lies in the relative interior of the simplex `Δ^{(q−1)}`.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*, Ann. of Math.
  (2022), Lemma 3.4.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : E → ℝ} {q : ℕ}

namespace Cluster

/-- The interface areas `A_ij` of a cluster as real numbers. -/
def interfaceAreaReal (Ω : Cluster W q) (i j : Fin q) : ℝ :=
  (Ω.interfaceArea i j).toReal

theorem interfaceAreaReal_def (Ω : Cluster W q) (i j : Fin q) :
    Ω.interfaceAreaReal i j = (Ω.interfaceArea i j).toReal :=
  (rfl)

/-- For a `C¹` weight, in dimension `n ≥ 2`, an interface area `A_ij` with `i ≠ j` is finite. -/
theorem interfaceArea_ne_top (hW : ContDiff ℝ 1 W) (hn : 2 ≤ finrank ℝ E) (Ω : Cluster W q)
    {i j : Fin q} (hij : i ≠ j) : Ω.interfaceArea i j ≠ ⊤ :=
  ((Ω.interfaceArea_le_perimeter hW hn hij).trans_lt Ω.perimeter_lt_top).ne

/-- **Positive definiteness of the interface quadratic form.** For a `C¹` weight, in dimension
`n ≥ 2`, if every cell of a cluster has positive weighted measure, then the interface operator
`L_A` of its interface areas is positive definite on the tangent space `E^{(q−1)}` of the
simplex. -/
theorem inner_interfaceOperator_self_pos (hW : ContDiff ℝ 1 W) (hn : 2 ≤ finrank ℝ E)
    [NeZero q] (Ω : Cluster W q) (hpos : ∀ i, weightedMeasure W (Ω.cell i) ≠ 0)
    {a : EuclideanSpace ℝ (Fin q)} (ha : a ∈ simplexTangent q) (ha0 : a ≠ 0) :
    0 < ⟪a, interfaceOperator q Ω.interfaceAreaReal a⟫_ℝ :=
  TauCeti.inner_interfaceOperator_self_pos (fun _ _ _ => ENNReal.toReal_nonneg)
    (Ω.interfaceGraph_connected hW hn hpos) (fun _ _ _ hadj => by
      rw [interfaceGraph_adj] at hadj
      exact ENNReal.toReal_pos hadj.2 (Ω.interfaceArea_ne_top hW hn hadj.1)) ha ha0

end Cluster

end TauCeti
