/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Expansive
import TauCeti.Dynamics.Entropy.Pressure.Window
import TauCeti.Dynamics.Expansive.FiniteWindow

/-!
# Pressure of expansive maps at a single scale

An expansive homeomorphism `T` of a compact metric space, with expansive constant `δ`, has its
pressure computed at any single scale `0 < ε ≤ δ`: for a continuous potential `φ`, the topological
pressure is the growth rate of the pressure sums of `φ` over the dynamical nets for the closed
entourage `{p | dist p.1 p.2 ≤ ε}`. The same holds for positively expansive continuous maps.

The proof compares scales through the finite-window form of expansiveness
(`TauCeti.IsExpansive.exists_window`), using the comparison of pressure sums
`TauCeti.pressureNetSum_le_pressureNetSum_add_of_window`. The zero potential gives the topological
entropy (`TauCeti.Dynamics.Expansive.Entropy`).

## Main results

* `TauCeti.IsExpansive.topologicalPressure_eq_netPressureEntourage`: for an expansive homeomorphism
  of a compact metric space with constant `δ` and `0 < ε ≤ δ`, the pressure of a continuous
  potential is the growth rate of its pressure sums at the closed scale `ε`.
* `TauCeti.IsPositivelyExpansive.topologicalPressure_eq_netPressureEntourage`: the same for
  positively expansive maps.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, proof of Theorem 7.11, for the zero potential.
-/

public section

open Dynamics Set

namespace TauCeti

variable {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y] {δ ε : ℝ}

/-- **Pressure of an expansive homeomorphism at a single scale.** If `T` is an expansive
homeomorphism of a compact metric space with constant `δ`, then for every `0 < ε ≤ δ` the pressure
of a continuous potential is the growth rate of its pressure sums at the closed entourage
`{p | dist p.1 p.2 ≤ ε}`. -/
theorem IsExpansive.topologicalPressure_eq_netPressureEntourage {T : Equiv.Perm Y}
    (h : IsExpansive T δ) (hT : Continuous T) (hT' : Continuous T.symm) (φ : C(Y, ℝ))
    (hε : 0 < ε) (hεδ : ε ≤ δ) :
    topologicalPressure T φ = netPressureEntourage T φ {p | dist p.1 p.2 ≤ ε} :=
  topologicalPressure_eq_netPressureEntourage_of_window Metric.uniformity_basis_dist
    (Metric.uniformity_basis_dist_le.mem_of_mem hε)
    (fun x ↦ neg_le_iff_add_nonneg.1 (φ.neg_norm_le_apply x)) fun _ hη ↦
      let ⟨N, hN⟩ := (h.mono hεδ).exists_window hT hT' hη
      ⟨2 * N, pressureNetSum_le_pressureNetSum_add_of_window T
        (fun x ↦ neg_le_iff_add_nonneg.1 (φ.neg_norm_le_apply x)) hN⟩

/-- **Pressure of a positively expansive map at a single scale.** If a continuous map `T` of a
compact metric space is positively expansive with constant `δ`, then for every `0 < ε ≤ δ` the
pressure of a continuous potential is the growth rate of its pressure sums at the closed entourage
`{p | dist p.1 p.2 ≤ ε}`. -/
theorem IsPositivelyExpansive.topologicalPressure_eq_netPressureEntourage {T : Y → Y}
    (h : IsPositivelyExpansive T δ) (hT : Continuous T) (φ : C(Y, ℝ)) (hε : 0 < ε) (hεδ : ε ≤ δ) :
    topologicalPressure T φ = netPressureEntourage T φ {p | dist p.1 p.2 ≤ ε} :=
  topologicalPressure_eq_netPressureEntourage_of_window Metric.uniformity_basis_dist
    (Metric.uniformity_basis_dist_le.mem_of_mem hε)
    (fun x ↦ neg_le_iff_add_nonneg.1 (φ.neg_norm_le_apply x)) fun _ hη ↦
      let ⟨N, hN⟩ := (h.mono hεδ).exists_window hT hη
      ⟨N, pressureNetSum_le_pressureNetSum_add_of_forward_window T
        (fun x ↦ neg_le_iff_add_nonneg.1 (φ.neg_norm_le_apply x)) hN⟩

end TauCeti
