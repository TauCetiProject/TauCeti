/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Area

/-!
# The perimeter of the canonical Gaussian model clusters

For distinct labels the model interface areas `A^m_ij(x)` are positive real numbers
(`TauCeti.modelInterfaceArea_ne_top`, `TauCeti.toReal_modelInterfaceArea_pos`), and for `2 ≤ q` the
total Gaussian perimeter of the translated model cluster is their sum,
`P_γ(x + Ω^m) = Σ_{i<j} A^m_ij(x)` (`TauCeti.modelCluster_perimeter`).

Both statements hold because the model interface areas are the interface areas of the model
cluster (`TauCeti.modelCluster_interfaceArea`), which has finite perimeter and whose perimeter is
the sum of its interface areas.
-/

public section

open scoped ENNReal

namespace TauCeti

/-- For distinct labels, the model interface area is finite: it is an interface area of the model
cluster, which has finite perimeter. -/
theorem modelInterfaceArea_ne_top {q : ℕ} (x : simplexTangent (Fin q)) {i j : Fin q}
    (hij : i ≠ j) : modelInterfaceArea q i j x ≠ ∞ := by
  have hq : 2 ≤ q := by omega
  rw [← modelCluster_interfaceArea hq x hij]
  exact (modelCluster hq x).interfaceArea_ne_top contDiff_gaussianWeight hij

/-- For distinct labels, the model interface area is a positive real number. -/
theorem toReal_modelInterfaceArea_pos {q : ℕ} (x : simplexTangent (Fin q)) {i j : Fin q}
    (hij : i ≠ j) : 0 < (modelInterfaceArea q i j x).toReal :=
  ENNReal.toReal_pos (modelInterfaceArea_pos x hij).ne' (modelInterfaceArea_ne_top x hij)

/-- **The total Gaussian perimeter of the model cluster** is the sum of its model interface
areas: `P_γ(x + Ω^m) = Σ_{i<j} A^m_ij(x)`. -/
theorem modelCluster_perimeter {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent (Fin q)) :
    (modelCluster hq x).perimeter = ∑ i, ∑ j ∈ Finset.Ioi i, modelInterfaceArea q i j x := by
  rw [Cluster.perimeter_eq_sum_interfaceArea contDiff_gaussianWeight]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
    modelCluster_interfaceArea hq x (Finset.mem_Ioi.1 hj).ne

end TauCeti
