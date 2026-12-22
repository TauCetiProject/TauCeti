/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Area
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.TwoCells

/-!
# The perimeter of the canonical Gaussian model clusters

For distinct labels the model interface areas `A^m_ij(x)` are positive real numbers
(`TauCeti.modelInterfaceArea_ne_top`, `TauCeti.toReal_modelInterfaceArea_pos`), and for `2 ≤ q` the
total Gaussian perimeter of the translated model cluster is their sum,
`P_γ(x + Ω^m) = Σ_{i<j} A^m_ij(x)` (`TauCeti.modelCluster_perimeter`).

For `3 ≤ q` the model interface areas are the interface areas of the model cluster
(`TauCeti.modelCluster_interfaceArea`), which determine its perimeter. For `q = 2` the tangent space
is a line, and both statements follow from the explicit cluster of `Model/TwoCells.lean`.
-/

public section

open Module
open scoped ENNReal

namespace TauCeti

/-- For distinct labels, the model interface area is finite. -/
theorem modelInterfaceArea_ne_top {q : ℕ} (x : simplexTangent (Fin q)) {i j : Fin q}
    (hij : i ≠ j) : modelInterfaceArea q i j x ≠ ∞ := by
  have hq : 2 ≤ q := by
    have := Fin.val_ne_of_ne hij
    omega
  obtain rfl | hq := hq.eq_or_lt
  · have h : modelInterfaceArea 2 0 1 x ≠ ∞ := by
      rw [modelInterfaceArea_two]
      exact ENNReal.ofReal_ne_top
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 => exact h
    | 1, 0 => rwa [modelInterfaceArea_comm]
    | 1, 1 => exact absurd rfl hij
  · have hn : 2 ≤ finrank ℝ (simplexTangent (Fin q)) :=
      two_le_finrank_simplexTangent (by rwa [Fintype.card_fin])
    rw [← modelCluster_interfaceArea hq x hij]
    exact (modelCluster (Nat.le_of_succ_le hq) x).interfaceArea_ne_top contDiff_gaussianWeight
      hn hij

/-- For distinct labels, the model interface area is a positive real number. -/
theorem toReal_modelInterfaceArea_pos {q : ℕ} (x : simplexTangent (Fin q)) {i j : Fin q}
    (hij : i ≠ j) : 0 < (modelInterfaceArea q i j x).toReal :=
  ENNReal.toReal_pos (modelInterfaceArea_pos x hij).ne' (modelInterfaceArea_ne_top x hij)

/-- **The total Gaussian perimeter of the model cluster** is the sum of its model interface
areas: `P_γ(x + Ω^m) = Σ_{i<j} A^m_ij(x)`. -/
theorem modelCluster_perimeter {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent (Fin q)) :
    (modelCluster hq x).perimeter = ∑ i, ∑ j ∈ Finset.Ioi i, modelInterfaceArea q i j x := by
  obtain rfl | hq3 := hq.eq_or_lt
  · have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [modelCluster_two_perimeter, Fin.sum_univ_two, h0, h1, Finset.sum_singleton,
      Finset.sum_empty, add_zero]
  · have hn : 2 ≤ finrank ℝ (simplexTangent (Fin q)) :=
      two_le_finrank_simplexTangent (by rwa [Fintype.card_fin])
    rw [Cluster.perimeter_eq_sum_interfaceArea contDiff_gaussianWeight hn]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      modelCluster_interfaceArea hq3 x (Finset.mem_Ioi.1 hj).ne

end TauCeti
