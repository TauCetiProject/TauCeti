/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MoorePenrose
public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Combinatorics.ElectricalNetwork.Energy

/-!
# Effective resistances and the Laplacian pseudoinverse: the Kirchhoff index

On a preconnected network with Laplacian `L`, the effective resistance between two vertices is
the quadratic form of the Moore–Penrose inverse `L⁺` at the difference of their indicator
vectors: `R(a ↔ z) = (δ_a - δ_z) ⬝ᵥ L⁺ (δ_a - δ_z)`. This is the definition of effective
resistance used in spectral graph theory, here derived from the definition through the inverse of
the grounded Laplacian: the voltage `v` of a unit current from `a` to `z` has Laplacian
`δ_a - δ_z`, and `L L⁺ L = L`.

Summing over ordered pairs of vertices, the diagonal of `L⁺` contributes `2 n tr L⁺`, and the
remaining terms are the entries of `L⁺ 𝟙`, which vanishes since `L 𝟙 = 0`. Hence
`∑ a, ∑ z, R(a ↔ z) = 2 n tr L⁺`. For the network `SimpleGraph.unitNetwork G` of a simple graph
with unit conductances, the Laplacian is `G.lapMatrix ℝ`, and `tr L⁺` is the sum of the reciprocals
of its nonzero eigenvalues. On a connected graph this gives the **Kirchhoff index formula**
`∑ a, ∑ z, R(a ↔ z) = 2 n ∑ 1 / νᵢ`, the sum over the nonzero Laplacian eigenvalues `νᵢ`; summed
over unordered pairs, `Kf(G) = n ∑ 1 / νᵢ`.

## Main definitions

* `SimpleGraph.unitNetwork`: the electrical network of a simple graph with unit conductances.

## Main results

* `TauCeti.ElectricalNetwork.moorePenroseInverse_laplacian_mulVec_one`: `L⁺ 𝟙 = 0`.
* `TauCeti.ElectricalNetwork.effResistance_eq_dotProduct_moorePenroseInverse`: on a preconnected
  network, `R(a ↔ z) = (δ_a - δ_z) ⬝ᵥ L⁺ (δ_a - δ_z)`.
* `TauCeti.ElectricalNetwork.sum_effResistance_eq_mul_trace`: on a preconnected network, the sum
  of the effective resistances over ordered pairs of vertices is `2 n tr L⁺`.
* `SimpleGraph.laplacian_unitNetwork`: the Laplacian of the unit network is `G.lapMatrix ℝ`.
* `SimpleGraph.sum_effResistance_eq`: the Kirchhoff index formula.

## References

* D. J. Klein and M. Randić, *Resistance distance*, J. Math. Chem. **12** (1993), 81–95.
* I. Gutman and B. Mohar, *The quasi-Wiener and the Kirchhoff indices coincide*,
  J. Chem. Inf. Comput. Sci. **36** (1996), 982–985.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, 2019, Claim 11.8.2 and §12.1.
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V)

/-- The Moore–Penrose inverse of the Laplacian vanishes on constant potentials: `L⁺ 𝟙 = 0`. -/
theorem moorePenroseInverse_laplacian_mulVec_one :
    N.laplacian.moorePenroseInverse *ᵥ 1 = 0 := by
  have hL := N.posSemidef_laplacian
  -- A positive semidefinite matrix commutes with its pseudoinverse, so `L⁺ = L⁺ L L⁺ = L⁺ L⁺ L`.
  have hc : Commute N.laplacian N.laplacian.moorePenroseInverse := by
    simpa only [covariancePseudoInverse_eq_moorePenroseInverse hL] using
      commute_covariancePseudoInverse N.laplacian
  calc N.laplacian.moorePenroseInverse *ᵥ 1
      = (N.laplacian.moorePenroseInverse * (N.laplacian.moorePenroseInverse * N.laplacian)) *ᵥ
          1 := by
        rw [← hc.eq, ← Matrix.mul_assoc, moorePenroseInverse_mul_self_mul]
    _ = 0 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, laplacian_mulVec_one, mulVec_zero, mulVec_zero]

/-- **Effective resistance through the Laplacian pseudoinverse**: on a preconnected network the
effective resistance `R(a ↔ z)` is the quadratic form `(δ_a - δ_z) ⬝ᵥ L⁺ (δ_a - δ_z)` of the
Moore–Penrose inverse `L⁺` of the Laplacian. -/
theorem effResistance_eq_dotProduct_moorePenroseInverse (hN : N.graph.Preconnected) (a z : V) :
    N.effResistance a z = (Pi.single a 1 - Pi.single z 1) ⬝ᵥ
      (N.laplacian.moorePenroseInverse *ᵥ (Pi.single a 1 - Pi.single z 1)) := by
  have hv := N.laplacian_mulVec_voltage hN a z
  rw [← hv, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, N.isSymm_laplacian.eq,
    mulVec_mulVec, mulVec_mulVec, mul_moorePenroseInverse_mul_self, hv]
  simp [effResistance_def, sub_dotProduct]

/-- On a preconnected network on `n` vertices, the sum of the effective resistances over all
ordered pairs of vertices is `2 n tr L⁺`, where `L⁺` is the Moore–Penrose inverse of the
Laplacian. -/
theorem sum_effResistance_eq_mul_trace (hN : N.graph.Preconnected) :
    ∑ a, ∑ z, N.effResistance a z =
      2 * Fintype.card V * N.laplacian.moorePenroseInverse.trace := by
  -- Expanding the quadratic forms, `R(a ↔ z) = L⁺ a a - L⁺ z a - (L⁺ a z - L⁺ z z)`.
  have hR (a z : V) : N.effResistance a z =
      N.laplacian.moorePenroseInverse a a - N.laplacian.moorePenroseInverse z a -
        (N.laplacian.moorePenroseInverse a z - N.laplacian.moorePenroseInverse z z) := by
    rw [N.effResistance_eq_dotProduct_moorePenroseInverse hN]
    simp [mulVec_sub, sub_dotProduct]
  set P := N.laplacian.moorePenroseInverse
  -- The row sums of `L⁺` are the entries of `L⁺ 𝟙 = 0`.
  have hrow (a : V) : ∑ z, P a z = 0 := by
    simpa [mulVec, dotProduct] using congrFun N.moorePenroseInverse_laplacian_mulVec_one a
  simp only [hR, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hrow]
  rw [sum_comm]
  simp [hrow, trace, ← mul_sum]
  ring

end TauCeti.ElectricalNetwork

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The electrical network of a simple graph with unit conductances: the conductance between `x`
and `y` is `1` when they are adjacent and `0` otherwise. -/
def unitNetwork : TauCeti.ElectricalNetwork V where
  cond x y := if G.Adj x y then 1 else 0
  symm x y := by simp only [G.adj_comm]
  nonneg x y := by split_ifs <;> norm_num

/-- The conductance of the unit network is `1` on the edges of the graph and `0` elsewhere. -/
@[simp]
theorem unitNetwork_cond (x y : V) : G.unitNetwork.cond x y = if G.Adj x y then 1 else 0 := (rfl)

/-- The graph of the unit network of `G` is `G`. -/
@[simp]
theorem graph_unitNetwork : G.unitNetwork.graph = G := by
  ext x y
  simp only [TauCeti.ElectricalNetwork.graph_adj, unitNetwork_cond]
  split_ifs with h
  · simp [h, h.ne]
  · simp [h]

variable [Fintype V]

/-- The weight of a vertex in the unit network of `G` is its degree in `G`. -/
@[simp]
theorem weight_unitNetwork (x : V) : G.unitNetwork.weight x = G.degree x := by
  simp [TauCeti.ElectricalNetwork.weight_def, G.degree_eq_sum_if_adj (R := ℝ) x]

variable [DecidableEq V]

/-- The Laplacian of the unit network of `G` is the Laplacian matrix `G.lapMatrix ℝ` of `G`. -/
@[simp]
theorem laplacian_unitNetwork : G.unitNetwork.laplacian = G.lapMatrix ℝ := by
  have h : of G.unitNetwork.cond = G.adjMatrix ℝ := by
    ext x y
    simp [adjMatrix_apply]
  rw [TauCeti.ElectricalNetwork.laplacian_def, h, laplacian_adjMatrix]

/-- **The Kirchhoff index formula**: on a connected graph on `n` vertices, the sum of the effective
resistances `R(a ↔ z)` of the unit network over all ordered pairs of vertices is `2 n ∑ 1 / νᵢ`,
the sum running over the indices `i` with `i + 1 < n`, which carry exactly the nonzero Laplacian
eigenvalues `νᵢ`. Summed over unordered pairs, the Kirchhoff index is `n ∑ 1 / νᵢ`. -/
theorem sum_effResistance_eq (hG : G.Connected) :
    ∑ a, ∑ z, G.unitNetwork.effResistance a z =
      2 * Fintype.card V *
        ∑ i ∈ univ.filter (fun i : Fin (Fintype.card V) => (i : ℕ) + 1 < Fintype.card V),
          (G.lapEigenvalues i)⁻¹ := by
  have hL := posSemidef_lapMatrix ℝ G
  rw [G.unitNetwork.sum_effResistance_eq_mul_trace (by simpa using hG.preconnected),
    laplacian_unitNetwork, ← covariancePseudoInverse_eq_moorePenroseInverse hL,
    covariancePseudoInverse_of_posSemidef hL, hL.isHermitian.trace_cfc_eq_sum_eigenvalues₀]
  -- The only index excluded from the sum is `n - 1`, which carries the eigenvalue `0`.
  rw [sum_filter_of_ne fun i _ hi => ?_]
  · simp [lapEigenvalues_def]
  · by_contra h
    exact hi (by rw [G.lapEigenvalues_eq_zero_of_add_one_eq (by omega), _root_.inv_zero])

end SimpleGraph
