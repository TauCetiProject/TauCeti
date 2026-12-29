/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Dirichlet.Problem
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Voltages and effective resistance of an electrical network

The Laplacian of a network with conductances `c` is the matrix `diag(c x) - (c x y)`; it sends a
potential `f` to the current `∑ y, c x y * (f x - f y)` leaving each vertex `x`, and a potential is
harmonic at `x` exactly when this current vanishes. Grounding a vertex `z`, that is deleting the row
and the column of `z`, gives the grounded Laplacian. It is invertible exactly when the network is
connected: on a connected network a potential vanishing at `z` and harmonic elsewhere vanishes by
the maximum principle, while on a disconnected network the indicator of a component avoiding `z`
lies in its kernel.

The voltage `v = voltage a z` is the column of `a` of the inverse of the grounded Laplacian,
extended by `0` at `z`. On a connected network with `a ≠ z` it is the potential that vanishes at
`z`, is harmonic away from `a` and `z`, and sends a unit current out of `a`. The effective
resistance `R(a ↔ z) = effResistance a z` is its value `v a` at `a`, the voltage drop across the
network when a unit current flows from `a` to `z`. Every potential harmonic away from `a` and `z`
is an affine function of `v`, so the effective resistance is the voltage drop divided by the
current of any such potential (`TauCeti.ElectricalNetwork.effResistance_eq_div`).

The voltage grounds the network at the second terminal `z`, but every grounding computes the
same effective resistance: for any vertex `z`, the quadratic form of the inverse of the grounded
Laplacian at `z` takes the value `R(x ↔ y)` at `δ_x - δ_y` with the coordinate `z` deleted. This
is the grounded form of Spielman's definition of effective resistance as
`(δ_x - δ_y)ᵀ L⁺ (δ_x - δ_y)` through the pseudoinverse `L⁺` of the Laplacian.

The definitions take junk values off the connected case: `R(a ↔ a) = 0`, and on a disconnected
network the inverse of the grounded Laplacian is Mathlib's junk value `0`, so every voltage and
every effective resistance vanishes.

Deleting the rows and the columns of a finite set `B` of vertices instead of a single vertex gives
the Green function `g_B` of the Dirichlet problem outside `B`, the inverse of the Laplacian
restricted to the vertices outside `B`, a symmetric matrix. When every vertex can reach `B` it
recovers each potential vanishing on `B` from its Laplacian outside `B`. For `B = {z}` it is the
inverse of the grounded Laplacian at `z`, so its columns are voltages and its diagonal entries are
effective resistances.

The edge-indexed `TauCeti.ResistorNetwork.effectiveResistance` is defined for a family of
resistors through a choice of potential; here the voltage is the explicit column of an inverse
matrix, so that it is a function of the conductances alone. On a connected network the two agree
for a resistor family with the corresponding conductances, but their junk values differ otherwise:
the resistor-network version takes its junk value `0` only when no unit current can flow from `a`
to `z`, that is when they lie in different components, while `effResistance` vanishes on every
disconnected network, even between two vertices of one component.

## Main definitions

* `TauCeti.ElectricalNetwork.laplacian`: the Laplacian `diag(c x) - (c x y)`, the combinatorial
  Laplacian `TauCeti.WeightedGraph.laplacian` of the conductance matrix.
* `TauCeti.ElectricalNetwork.groundedLaplacian`: the Laplacian with the row and the column of a
  vertex deleted.
* `TauCeti.ElectricalNetwork.voltage`: the voltage of a unit current from `a` to `z`.
* `TauCeti.ElectricalNetwork.effResistance`: the effective resistance `R(a ↔ z)`.
* `TauCeti.ElectricalNetwork.dirichletGreen`: the Green function `g_B` of the Dirichlet problem
  outside `B`.

## Main results

* `TauCeti.ElectricalNetwork.existsUnique_eqOn_laplacian_mulVec_eq`: the Dirichlet problem for
  Poisson's equation, boundary values on `B` and the Laplacian outside `B` determine a unique
  potential when every vertex can reach `B`.
* `TauCeti.ElectricalNetwork.rank_laplacian_lt_card`: the rank of the Laplacian of a nonempty
  network is less than the number of vertices.
* `TauCeti.ElectricalNetwork.laplacian_eq_sum_edgeCond_smul_edgeLapMatrix`: the Laplacian is the
  sum over the unordered pairs `s(x, y)` of `c x y • (δ_x - δ_y) (δ_x - δ_y)ᵀ`.
* `TauCeti.ElectricalNetwork.isUnit_det_laplacian_submatrix`: a principal submatrix of the
  Laplacian is invertible when every vertex can reach one of the deleted vertices.
* `TauCeti.ElectricalNetwork.isUnit_det_groundedLaplacian_iff`: the grounded Laplacian is invertible
  exactly when the network is connected.
* `TauCeti.ElectricalNetwork.voltage_apply_comm`: reciprocity, the voltage at `x` of a unit current
  from `a` to `z` is the voltage at `a` of a unit current from `x` to `z`.
* `TauCeti.ElectricalNetwork.harmonicAt_voltage` and
  `TauCeti.ElectricalNetwork.sum_cond_mul_voltage_sub_eq_one`: the voltage is harmonic away from `a`
  and `z` and sends a unit current out of `a`.
* `TauCeti.ElectricalNetwork.effResistance_pos`: effective resistances between distinct vertices
  of a connected network are positive.
* `TauCeti.ElectricalNetwork.voltage_eq_of_harmonicAt`: the voltage is the only potential that
  vanishes at `z`, is harmonic away from `a` and `z` and sends a unit current out of `a`.
* `TauCeti.ElectricalNetwork.effResistance_eq_div`: the effective resistance is the voltage drop
  over the current of any potential harmonic away from `a` and `z`.
* `TauCeti.ElectricalNetwork.laplacian_mulVec_voltage`: on a preconnected network the Laplacian of
  the voltage is `δ_a - δ_z`.
* `TauCeti.ElectricalNetwork.voltage_nonneg` and
  `TauCeti.ElectricalNetwork.voltage_le_effResistance`: the voltage takes its values in
  `[0, R(a ↔ z)]`.
* `TauCeti.ElectricalNetwork.cond_mul_effResistance_le_one`: `c(a, z) R(a ↔ z) ≤ 1`, so the
  effective resistance between the ends of an edge is at most the inverse of its conductance.
* `TauCeti.ElectricalNetwork.sub_eq_voltage_sub_of_laplacian_mulVec_eq` and
  `TauCeti.ElectricalNetwork.sub_eq_effResistance_of_laplacian_mulVec_eq`: on a preconnected
  network every potential with Laplacian `δ_a - δ_z` has the voltage drops of the unit current from
  `a` to `z`, and drops by `R(a ↔ z)` from `a` to `z`.
* `TauCeti.ElectricalNetwork.voltage_reweight_const` and
  `TauCeti.ElectricalNetwork.effResistance_reweight_const`: multiplying all conductances by `c`
  divides voltages and effective resistances by `c`.
* `TauCeti.ElectricalNetwork.dotProduct_inv_groundedLaplacian_mulVec_eq_voltage_sub`: **voltage
  drops through any grounding**, `b_{xy}ᵀ (L_z)⁻¹ b_{ab} = v_{ab}(x) - v_{ab}(y)` for
  `b_{xy} = δ_x - δ_y` with the coordinate `z` deleted.
* `TauCeti.ElectricalNetwork.dotProduct_inv_groundedLaplacian_mulVec`: **effective resistance
  through any grounding**, `bᵀ (L_z)⁻¹ b = R(x ↔ y)` for `b = δ_x - δ_y` with the coordinate `z`
  deleted, whatever the grounded vertex `z`.
* `TauCeti.ElectricalNetwork.dirichletGreen_mulVec_laplacian_mulVec`: the Green function solves
  the Dirichlet problem.
* `TauCeti.ElectricalNetwork.dirichletGreen_singleton_apply` and
  `TauCeti.ElectricalNetwork.dirichletGreen_singleton_apply_self`: for `B = {z}` the Green function
  is given by voltages, with diagonal entries `R(a ↔ z)`.
* `SimpleGraph.laplacian_unitNetwork`: the Laplacian of the unit network of a simple graph `G` is
  `G.lapMatrix ℝ`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, §9.4, (9.11).
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.2, (2.4), and Exercise 2.62.
* D. A. Spielman, *Spectral and algebraic graph theory*, draft of April 2, 2025, §12.1.
* P. G. Doyle and J. L. Snell, *Random walks and electric networks*, Carus Mathematical
  Monographs 22, Mathematical Association of America, 1984, §1.3.4.
-/

public section

open Finset Matrix
open scoped NNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V) {f : V → ℝ} {a z x : V}

/-! ### The Laplacian -/

/-- The Laplacian `diag(c x) - (c x y)` of a network: the combinatorial Laplacian
`TauCeti.WeightedGraph.laplacian` of its matrix of conductances, whose degrees are the weights
`c x`. A loop at `x` contributes `c x x` to the weight and to the conductance matrix, so it cancels
on the diagonal. -/
def laplacian : Matrix V V ℝ :=
  WeightedGraph.laplacian (of N.cond)

/-- The Laplacian of a network is the combinatorial Laplacian of its conductance matrix. -/
theorem laplacian_def : N.laplacian = WeightedGraph.laplacian (of N.cond) := (rfl)

/-- The diagonal entries of the Laplacian: a loop at `x` cancels against its contribution to the
weight. -/
@[simp]
theorem laplacian_apply_self (x : V) : N.laplacian x x = N.weight x - N.cond x x := by
  simp [laplacian_def, WeightedGraph.degree_def, weight_eq_sum]

/-- The off-diagonal entries of the Laplacian are the negated conductances. -/
@[simp]
theorem laplacian_apply_of_ne {x y : V} (h : x ≠ y) : N.laplacian x y = -N.cond x y := by
  simp [laplacian_def, h]

/-- The constant potential `1` lies in the kernel of the Laplacian; by linearity, so does every
constant potential. -/
@[simp]
theorem laplacian_mulVec_one : N.laplacian *ᵥ 1 = 0 :=
  WeightedGraph.laplacian_mulVec_one _

/-- The Laplacian of a network with at least one vertex does not have full rank, since it
annihilates the constant potentials. -/
theorem rank_laplacian_lt_card [Nonempty V] : N.laplacian.rank < Fintype.card V :=
  WeightedGraph.rank_laplacian_lt_card _

/-- The Laplacian is the conductance-weighted sum of the edge Laplacians
`(δ_x - δ_y) (δ_x - δ_y)ᵀ` over all unordered pairs `s(x, y)` of vertices. Only the edges of the
network contribute: distinct vertices that are not adjacent have conductance zero, and a loop has
edge Laplacian zero. -/
theorem laplacian_eq_sum_edgeCond_smul_edgeLapMatrix :
    N.laplacian = ∑ e : Sym2 V, N.edgeCond e • e.edgeLapMatrix ℝ := by
  simpa only [laplacian_def, edgeCond_mk] using
    WeightedGraph.laplacian_eq_sum_smul_edgeLapMatrix N.edgeCond

/-- The Laplacian sends a potential `f` to the current `∑ y, c x y * (f x - f y)` leaving `x`. -/
theorem laplacian_mulVec_apply (f : V → ℝ) (x : V) :
    (N.laplacian *ᵥ f) x = ∑ y, N.cond x y * (f x - f y) := by
  simp [laplacian_def, WeightedGraph.laplacian_mulVec_apply]

/-- The current leaving a vertex is the negative of the net current flowing into it. -/
theorem laplacian_mulVec_apply_eq_neg_netInwardCurrent (f : V → ℝ) (x : V) :
    (N.laplacian *ᵥ f) x = -N.netInwardCurrent x f := by
  rw [laplacian_mulVec_apply, netInwardCurrent_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- A potential is harmonic at a vertex exactly when its Laplacian vanishes there. -/
theorem harmonicAt_iff_laplacian_mulVec_apply_eq_zero :
    N.HarmonicAt f x ↔ (N.laplacian *ᵥ f) x = 0 := by
  rw [laplacian_mulVec_apply_eq_neg_netInwardCurrent, neg_eq_zero,
    harmonicAt_iff_netInwardCurrent_eq_zero]

/-- **The Dirichlet problem for Poisson's equation.** If every vertex can reach the boundary `B`,
then for any boundary values `φ` and any `ρ` there is exactly one potential equal to `φ` on `B`
whose Laplacian agrees with `ρ` at every vertex outside `B`. -/
theorem existsUnique_eqOn_laplacian_mulVec_eq {B : Set V}
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (φ ρ : V → ℝ) :
    ∃! f : V → ℝ, Set.EqOn f φ B ∧ ∀ x ∉ B, (N.laplacian *ᵥ f) x = ρ x := by
  simpa [laplacian_mulVec_apply_eq_neg_netInwardCurrent, neg_eq_iff_eq_neg] using
    N.existsUnique_eqOn_netInwardCurrent_eq hB φ (-ρ)

/-- The Laplacian of a network is symmetric. -/
theorem isSymm_laplacian : N.laplacian.IsSymm :=
  WeightedGraph.isSymm_laplacian (IsSymm.ext fun x y => by simp [N.symm x y])

/-- The currents that a potential sends out of all the vertices sum to `0`: the entries of the
Laplacian of any potential sum to `0`. -/
@[simp]
theorem sum_laplacian_mulVec_apply (f : V → ℝ) : ∑ x, (N.laplacian *ᵥ f) x = 0 := by
  rw [← one_dotProduct, dotProduct_mulVec, ← mulVec_transpose, N.isSymm_laplacian.eq,
    laplacian_mulVec_one, zero_dotProduct]

/-- If the Laplacian of a potential `f` agrees with `w` away from one vertex `z` and the entries of
`w` sum to `0`, then the Laplacian of `f` is `w`: the current leaving `z` is forced by
`TauCeti.ElectricalNetwork.sum_laplacian_mulVec_apply`. -/
theorem laplacian_mulVec_eq_of_forall_ne {w : V → ℝ} (z : V)
    (hoff : ∀ x ≠ z, (N.laplacian *ᵥ f) x = w x) (hw : ∑ x, w x = 0) :
    N.laplacian *ᵥ f = w := by
  funext x
  rcases eq_or_ne x z with rfl | hx
  · have hsum : ∑ y, (N.laplacian *ᵥ f) y = ∑ y, w y := by
      rw [N.sum_laplacian_mulVec_apply, hw]
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
      sum_congr rfl fun y hy => hoff y (ne_of_mem_erase hy)] at hsum
    exact add_right_cancel hsum
  · exact hoff x hx

/-- Scaling all conductances by `c` scales the Laplacian by the same factor. -/
@[simp]
theorem laplacian_reweight_const (c : ℝ≥0) :
    (N.reweight fun _ => c).laplacian = (c : ℝ) • N.laplacian := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [laplacian_apply_self, Matrix.smul_apply, smul_eq_mul, reweight_cond,
      weight_eq_sum, ← Finset.mul_sum, mul_sub]
  · simp only [laplacian_apply_of_ne _ h, Matrix.smul_apply, smul_eq_mul, reweight_cond, mul_neg]

/-- Multiplying all factors of a reweighting by `c` scales the Laplacian of the reweighted network
by `c`. -/
@[simp]
theorem laplacian_reweight_const_mul (c : ℝ≥0) (s : Sym2 V → ℝ≥0) :
    (N.reweight fun e => c * s e).laplacian = (c : ℝ) • (N.reweight s).laplacian := by
  rw [← reweight_reweight, laplacian_reweight_const]

/-! ### Principal submatrices of the Laplacian -/

/-- The principal submatrix of the Laplacian on the vertices satisfying `p` acts on a function on
those vertices as the Laplacian acts on its extension by `0` to the other vertices. -/
theorem laplacian_submatrix_mulVec_apply (p : V → Prop) [DecidablePred p] (g : {x // p x} → ℝ)
    (x : {x // p x}) :
    (N.laplacian.submatrix Subtype.val Subtype.val *ᵥ g) x =
      (N.laplacian *ᵥ Function.extend Subtype.val g 0) x :=
  (dotProduct_extend_zero Subtype.val_injective (fun y => N.laplacian x y) g).symm

/-- The principal submatrix of the Laplacian on the vertices satisfying `p` is invertible when every
vertex can reach a vertex outside `p`: a potential vanishing outside `p` and harmonic on `p`
vanishes by the maximum principle. -/
theorem isUnit_det_laplacian_submatrix {p : V → Prop} [DecidablePred p]
    (hp : ∀ v, ∃ b, ¬p b ∧ N.graph.Reachable v b) :
    IsUnit (N.laplacian.submatrix (Subtype.val : {x // p x} → V) Subtype.val).det := by
  rw [isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨g, hg0, hg⟩
  have hext : Function.extend Subtype.val g 0 = 0 :=
    N.eq_of_eqOn_of_harmonicAt (B := {x | ¬p x})
      (fun x hx => Function.extend_val_apply' (p := p) hx)
      (fun x hx => by
        rw [harmonicAt_iff_laplacian_mulVec_apply_eq_zero,
          ← N.laplacian_submatrix_mulVec_apply p g ⟨x, not_not.1 hx⟩, hg, Pi.zero_apply])
      (fun x _ => N.harmonicAt_const 0 x) fun x => (hp x).imp fun _ hb => hb
  exact hg0 (funext fun x => by simpa [Function.extend_val_apply x.property] using congrFun hext x)

/-! ### The grounded Laplacian -/

/-- The grounded Laplacian at `z`: the Laplacian with the row and the column of `z` deleted. -/
def groundedLaplacian (z : V) : Matrix {x // x ≠ z} {x // x ≠ z} ℝ :=
  N.laplacian.submatrix Subtype.val Subtype.val

/-- The grounded Laplacian at `z` is the principal submatrix of the Laplacian on the vertices other
than `z`. -/
theorem groundedLaplacian_def (z : V) :
    N.groundedLaplacian z = N.laplacian.submatrix Subtype.val Subtype.val := (rfl)

/-- The entries of the grounded Laplacian are those of the Laplacian. -/
@[simp]
theorem groundedLaplacian_apply (z : V) (x y : {x // x ≠ z}) :
    N.groundedLaplacian z x y = N.laplacian x y := (rfl)

/-- The grounded Laplacian at `z` is symmetric. -/
theorem isSymm_groundedLaplacian (z : V) : (N.groundedLaplacian z).IsSymm :=
  N.isSymm_laplacian.submatrix _

/-- On a preconnected network the grounded Laplacian at any vertex is invertible: a potential
vanishing at the grounded vertex and harmonic elsewhere vanishes by the maximum principle. -/
theorem isUnit_det_groundedLaplacian (hN : N.graph.Preconnected) (z : V) :
    IsUnit (N.groundedLaplacian z).det :=
  N.isUnit_det_laplacian_submatrix (p := (· ≠ z)) fun x => ⟨z, fun h => h rfl, hN x z⟩

/-- On a disconnected network the grounded Laplacian at any vertex is singular: the indicator of
a component not containing the grounded vertex lies in its kernel. -/
theorem det_groundedLaplacian_eq_zero_of_not_connected (hN : ¬N.graph.Connected) (z : V) :
    (N.groundedLaplacian z).det = 0 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, ¬N.graph.Reachable u z := by
    obtain ⟨u, hu⟩ := (by simpa [SimpleGraph.connected_iff_exists_forall_reachable] using hN :
      ∀ v, ∃ w, ¬N.graph.Reachable v w) z
    exact ⟨u, mt SimpleGraph.Reachable.symm hu⟩
  have huz : u ≠ z := fun h => hu (h ▸ .rfl)
  -- The indicator of the component of `u`, which does not contain `z`.
  let g : {x // x ≠ z} → ℝ := fun x => if N.graph.Reachable u x then 1 else 0
  have hext :
      Function.extend Subtype.val g 0 = fun x => if N.graph.Reachable u x then 1 else 0 := by
    funext x
    by_cases hx : x = z
    · simp [hx, hu]
    · exact Function.extend_val_apply (p := (· ≠ z)) hx
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨g, fun h => by simpa [g] using congrFun h ⟨u, huz⟩, funext fun x => ?_⟩
  rw [groundedLaplacian_def, N.laplacian_submatrix_mulVec_apply, hext, laplacian_mulVec_apply,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rcases (N.nonneg x y).eq_or_lt with hc | hc
  · simp [← hc]
  have hreach : N.graph.Reachable x y := N.reachable_of_cond_pos hc
  have hiff : N.graph.Reachable u x ↔ N.graph.Reachable u y :=
    ⟨fun h => h.trans hreach, fun h => h.trans hreach.symm⟩
  simp [hiff]

/-- The grounded Laplacian at a vertex is invertible exactly when the network is connected. -/
theorem isUnit_det_groundedLaplacian_iff (z : V) :
    IsUnit (N.groundedLaplacian z).det ↔ N.graph.Connected := by
  refine ⟨fun h => ?_, fun hN => N.isUnit_det_groundedLaplacian hN.preconnected z⟩
  by_contra hN
  simp [N.det_groundedLaplacian_eq_zero_of_not_connected hN] at h

/-! ### Voltages -/

/-- The voltage `v` of a unit current from `a` to `z`: it vanishes at `z`, and at `x ≠ z` it is the
entry in row `x` and column `a` of the inverse of the grounded Laplacian at `z`. It is `0` when
`a = z`. It is harmonic away from `a` and `z` (`TauCeti.ElectricalNetwork.harmonicAt_voltage`)
and, on a connected network with `a ≠ z`, sends a unit current out of `a`
(`TauCeti.ElectricalNetwork.sum_cond_mul_voltage_sub_eq_one`). -/
noncomputable def voltage (a z x : V) : ℝ :=
  if ha : a = z then 0 else if hx : x = z then 0 else (N.groundedLaplacian z)⁻¹ ⟨x, hx⟩ ⟨a, ha⟩

/-- Away from `z`, the voltage from `a ≠ z` to `z` is an entry of the inverse of the grounded
Laplacian. -/
theorem voltage_apply_of_ne (ha : a ≠ z) (hx : x ≠ z) :
    N.voltage a z x = (N.groundedLaplacian z)⁻¹ ⟨x, hx⟩ ⟨a, ha⟩ := by
  simp [voltage, ha, hx]

/-- The voltage from a vertex to itself is `0`. -/
@[simp]
theorem voltage_self (a : V) : N.voltage a a = 0 := by
  funext x
  simp [voltage]

/-- The voltage vanishes at the vertex `z` where the current leaves. -/
@[simp]
theorem voltage_apply_right (a z : V) : N.voltage a z z = 0 := by
  simp [voltage]

/-- On a disconnected network every voltage vanishes. -/
theorem voltage_eq_zero_of_not_connected (hN : ¬N.graph.Connected) (a z : V) :
    N.voltage a z = 0 := by
  have h : ¬IsUnit (N.groundedLaplacian z).det := by
    rwa [isUnit_det_groundedLaplacian_iff]
  funext x
  simp [voltage, nonsing_inv_apply_not_isUnit _ h]

/-- **Reciprocity of voltages**: the voltage at `x` of a unit current from `a` to `z` is the voltage
at `a` of a unit current from `x` to `z`, since the grounded Laplacian at `z`, and with it its
inverse, is symmetric. No connectivity is assumed. -/
theorem voltage_apply_comm (a z x : V) : N.voltage a z x = N.voltage x z a := by
  rcases eq_or_ne a z with rfl | ha
  · simp
  rcases eq_or_ne x z with rfl | hx
  · simp
  rw [N.voltage_apply_of_ne ha hx, N.voltage_apply_of_ne hx ha]
  exact (N.isSymm_groundedLaplacian z).inv.apply _ _

/-- The voltage from `a ≠ z` to `z` is the column of `a` of the inverse of the grounded Laplacian,
extended by `0` at `z`. -/
private theorem voltage_eq_extend (ha : a ≠ z) :
    N.voltage a z =
      Function.extend Subtype.val (fun x => (N.groundedLaplacian z)⁻¹ x ⟨a, ha⟩) (0 : V → ℝ) := by
  funext x
  by_cases hx : x = z
  · rw [hx, voltage_apply_right,
      Function.extend_val_apply' (p := (· ≠ z)) (b := z) (fun h => h rfl), Pi.zero_apply]
  · rw [N.voltage_apply_of_ne ha hx, Function.extend_val_apply (p := (· ≠ z)) hx]

/-- On a preconnected network, the voltage from `a` to `z` solves the voltage problem: away from
`z`, its Laplacian is `1` at `a` and `0` elsewhere. -/
theorem laplacian_mulVec_voltage_apply (hN : N.graph.Preconnected) (hx : x ≠ z) :
    (N.laplacian *ᵥ N.voltage a z) x = if x = a then 1 else 0 := by
  rcases eq_or_ne a z with rfl | ha
  · simp [hx]
  rw [N.voltage_eq_extend ha, ← N.laplacian_submatrix_mulVec_apply (· ≠ z) _ ⟨x, hx⟩,
    ← groundedLaplacian_def]
  have h := congrFun (congrFun (mul_nonsing_inv _ (N.isUnit_det_groundedLaplacian hN z))
    ⟨x, hx⟩) ⟨a, ha⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [mulVec, dotProduct] using h

/-- The voltage from `a` to `z` is harmonic at every vertex other than `a` and `z`. -/
theorem harmonicAt_voltage (hx : x ∉ ({a, z} : Set V)) : N.HarmonicAt (N.voltage a z) x := by
  by_cases hN : N.graph.Connected
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [harmonicAt_iff_laplacian_mulVec_apply_eq_zero,
      N.laplacian_mulVec_voltage_apply hN.preconnected hx.2]
    simp [hx.1]
  · rw [N.voltage_eq_zero_of_not_connected hN]
    exact N.harmonicAt_const 0 x

/-- On a preconnected network, the voltage from `a ≠ z` to `z` sends a unit current out of `a`. -/
theorem sum_cond_mul_voltage_sub_eq_one (hN : N.graph.Preconnected) (ha : a ≠ z) :
    ∑ y, N.cond a y * (N.voltage a z a - N.voltage a z y) = 1 := by
  rw [← laplacian_mulVec_apply, N.laplacian_mulVec_voltage_apply hN ha]
  simp

/-! ### Effective resistance -/

/-- The effective resistance `R(a ↔ z)` between two vertices: the value at `a` of the voltage of a
unit current from `a` to `z`. It is `0` when `a = z` and on a disconnected network. -/
noncomputable def effResistance (a z : V) : ℝ :=
  N.voltage a z a

/-- The effective resistance is the voltage at `a` of a unit current from `a` to `z`. -/
theorem effResistance_def (a z : V) : N.effResistance a z = N.voltage a z a := (rfl)

/-- The effective resistance between a vertex and itself is `0`. -/
@[simp]
theorem effResistance_self (a : V) : N.effResistance a a = 0 := by
  simp [effResistance_def]

/-- On a disconnected network every effective resistance is `0`. -/
theorem effResistance_eq_zero_of_not_connected (hN : ¬N.graph.Connected) (a z : V) :
    N.effResistance a z = 0 := by
  simp [effResistance_def, N.voltage_eq_zero_of_not_connected hN]

/-- On a preconnected network the effective resistance between distinct vertices is positive. -/
theorem effResistance_pos (hN : N.graph.Preconnected) (ha : a ≠ z) : 0 < N.effResistance a z := by
  rw [effResistance_def]
  by_contra! hneg
  -- By the minimum principle the voltage is at least its boundary minimum `v a`, so no current
  -- leaves `a`, against the unit current of the voltage.
  have hle (y : V) : N.voltage a z a ≤ N.voltage a z y := by
    obtain ⟨b, hb, -, hby⟩ := N.exists_mem_le_of_harmonicAt (f := -N.voltage a z)
      (B := {a, z}) y ⟨z, by simp, hN y z⟩
      fun w _ hw => N.harmonicAt_neg_iff.2 (N.harmonicAt_voltage hw)
    rcases hb with rfl | hb
    · simpa using hby
    · rw [Set.mem_singleton_iff.1 hb] at hby
      simp only [Pi.neg_apply, voltage_apply_right, neg_zero, Left.neg_nonpos_iff] at hby
      linarith
  have hsum : ∑ y, N.cond a y * (N.voltage a z a - N.voltage a z y) ≤ 0 :=
    Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (N.nonneg a y)
      (sub_nonpos.2 (hle y))
  linarith [N.sum_cond_mul_voltage_sub_eq_one hN ha]

/-- On a preconnected network, every potential `W` harmonic away from `a` and `z` is the affine
function `W z + (W a - W z) / R(a ↔ z) * v` of the voltage `v` from `a` to `z`. For `a = z` this
says that `W` is constant. -/
theorem apply_eq_add_div_effResistance_mul_voltage (hN : N.graph.Preconnected) {W : V → ℝ}
    (hW : ∀ x ∉ ({a, z} : Set V), N.HarmonicAt W x) (x : V) :
    W x = W z + (W a - W z) / N.effResistance a z * N.voltage a z x := by
  have hWa : W a = (((W a - W z) / N.effResistance a z) • N.voltage a z) a + W z := by
    rcases eq_or_ne a z with rfl | ha
    · simp
    · simp [← effResistance_def, (N.effResistance_pos hN ha).ne']
  have hWz : W z = (((W a - W z) / N.effResistance a z) • N.voltage a z) z + W z := by simp
  have hu : ∀ y ∉ ({a, z} : Set V),
      N.HarmonicAt (fun w => (((W a - W z) / N.effResistance a z) • N.voltage a z) w + W z) y :=
    fun y hy => (N.harmonicAt_add_const_iff _).2 ((N.harmonicAt_voltage hy).const_smul _)
  have h := N.eq_of_eqOn_of_harmonicAt (B := {a, z}) (f := W) ?_ hW hu
    fun v => ⟨z, by simp, hN v z⟩
  · simpa [add_comm] using congrFun h x
  rintro y (rfl | rfl)
  exacts [hWa, hWz]

/-- **Effective resistance as voltage drop over current**: on a preconnected network, for every
potential `W` harmonic away from `a` and `z` with `W a ≠ W z`, the effective resistance
`R(a ↔ z)` is the voltage drop `W a - W z` divided by the current `∑ y, c a y * (W a - W y)` that
`W` sends out of `a`. -/
theorem effResistance_eq_div (hN : N.graph.Preconnected) {W : V → ℝ}
    (hW : ∀ x ∉ ({a, z} : Set V), N.HarmonicAt W x) (hWaz : W a ≠ W z) :
    N.effResistance a z = (W a - W z) / ∑ y, N.cond a y * (W a - W y) := by
  have ha : a ≠ z := fun h => hWaz (h ▸ rfl)
  have hrep := N.apply_eq_add_div_effResistance_mul_voltage hN hW
  have hsum : ∑ y, N.cond a y * (W a - W y) = (W a - W z) / N.effResistance a z := by
    calc ∑ y, N.cond a y * (W a - W y)
        = (W a - W z) / N.effResistance a z *
            ∑ y, N.cond a y * (N.voltage a z a - N.voltage a z y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          conv_lhs => rw [hrep a, hrep y]
          ring
      _ = (W a - W z) / N.effResistance a z := by
          rw [N.sum_cond_mul_voltage_sub_eq_one hN ha, mul_one]
  rw [hsum, div_div_cancel₀ (sub_ne_zero.2 hWaz)]

/-- **Uniqueness of the voltage**: on a preconnected network, a potential `W` that is harmonic
away from `a` and `z`, vanishes at `z` and sends a unit current `∑ y, c a y * (W a - W y) = 1` out
of `a` is the voltage of the unit current from `a` to `z`. The hypotheses force `a ≠ z`. -/
theorem voltage_eq_of_harmonicAt (hN : N.graph.Preconnected) {W : V → ℝ}
    (hW : ∀ x ∉ ({a, z} : Set V), N.HarmonicAt W x) (hWz : W z = 0)
    (hWa : ∑ y, N.cond a y * (W a - W y) = 1) : N.voltage a z = W := by
  have hrep := N.apply_eq_add_div_effResistance_mul_voltage hN hW
  -- A potential with `W a = W z` is constant by `hrep`, so it sends no current out of `a`.
  have hne : W a ≠ 0 := by
    intro h
    have hc (y : V) : W y = 0 := by rw [hrep y, h, hWz]; ring
    simp [hc] at hWa
  have hR := N.effResistance_eq_div hN hW (hWz ▸ hne)
  rw [hWa, div_one, hWz, sub_zero] at hR
  funext x
  rw [hrep x, hR, hWz, sub_zero, div_self hne]
  ring

/-! ### The Laplacian and the range of the voltage -/

/-- Effective resistance is nonnegative. -/
theorem effResistance_nonneg (a z : V) : 0 ≤ N.effResistance a z := by
  by_cases hN : N.graph.Connected
  · rcases eq_or_ne a z with rfl | ha
    · simp
    · exact (N.effResistance_pos hN.preconnected ha).le
  · simp [N.effResistance_eq_zero_of_not_connected hN]

/-- On a preconnected network the Laplacian of the voltage of a unit current from `a` to `z` is
`δ_a - δ_z`. For `a = z` both sides are `0`. -/
theorem laplacian_mulVec_voltage (hN : N.graph.Preconnected) (a z : V) :
    N.laplacian *ᵥ N.voltage a z = Pi.single a 1 - Pi.single z 1 := by
  refine N.laplacian_mulVec_eq_of_forall_ne z (fun x hx => ?_) (by simp [sum_sub_distrib])
  rw [N.laplacian_mulVec_voltage_apply hN hx]
  simp [Pi.single_apply, hx]

/-- The voltage of a unit current from `a` to `z` is nonnegative. -/
theorem voltage_nonneg (a z x : V) : 0 ≤ N.voltage a z x := by
  by_cases hN : N.graph.Connected
  swap
  · simp [N.voltage_eq_zero_of_not_connected hN]
  -- By the minimum principle the voltage is at least its value at `a` or at `z`.
  obtain ⟨b, hb, -, hxb⟩ := N.exists_mem_le_of_harmonicAt (f := -N.voltage a z) (B := {a, z}) x
    ⟨z, by simp, hN.preconnected x z⟩ fun w _ hw => N.harmonicAt_neg_iff.2 (N.harmonicAt_voltage hw)
  rcases hb with rfl | rfl
  · have := N.effResistance_nonneg b z
    rw [effResistance_def] at this
    simp only [Pi.neg_apply, neg_le_neg_iff] at hxb
    linarith
  · simpa using hxb

/-- The voltage of a unit current from `a` to `z` is at most the effective resistance
`R(a ↔ z)`, its value at `a`. -/
theorem voltage_le_effResistance (a z x : V) : N.voltage a z x ≤ N.effResistance a z := by
  by_cases hN : N.graph.Connected
  swap
  · simp [N.voltage_eq_zero_of_not_connected hN, N.effResistance_eq_zero_of_not_connected hN]
  -- By the maximum principle the voltage is at most its value at `a` or at `z`.
  obtain ⟨b, hb, -, hxb⟩ := N.exists_mem_le_of_harmonicAt (f := N.voltage a z) (B := {a, z}) x
    ⟨z, by simp, hN.preconnected x z⟩ fun w _ hw => N.harmonicAt_voltage hw
  rcases hb with rfl | rfl
  · rwa [effResistance_def]
  · exact hxb.trans ((N.voltage_apply_right _ _).trans_le (N.effResistance_nonneg _ _))

/-- The normalized resistance of an edge is at most `1`: `c(a, z) R(a ↔ z) ≤ 1` for all vertices
`a` and `z`. It is the current through the edge from `a` to `z` when a unit current flows from `a`
to `z`. For `c(a, z) > 0` this is the bound `R(a ↔ z) ≤ 1 / c(a, z)`. -/
theorem cond_mul_effResistance_le_one (a z : V) : N.cond a z * N.effResistance a z ≤ 1 := by
  by_cases hN : N.graph.Connected
  swap
  · simp [N.effResistance_eq_zero_of_not_connected hN]
  rcases eq_or_ne a z with rfl | ha
  · simp
  -- The currents from `a` to its neighbours are nonnegative and add up to `1`.
  have h := single_le_sum (f := fun y => N.cond a y * (N.effResistance a z - N.voltage a z y))
    (fun y _ => mul_nonneg (N.nonneg a y) (sub_nonneg.2 (N.voltage_le_effResistance a z y)))
    (mem_univ z)
  rw [effResistance_def, N.sum_cond_mul_voltage_sub_eq_one hN.preconnected ha] at h
  simpa [effResistance_def] using h

/-! ### Effective resistance through any grounding -/

/-- On a preconnected network, every potential `W` whose Laplacian is `δ_a - δ_z` has the voltage
drops of the unit current from `a` to `z`: `W x - W y = v(x) - v(y)` for all vertices `x` and `y`.
Such a potential differs from that voltage by a constant. -/
theorem sub_eq_voltage_sub_of_laplacian_mulVec_eq (hN : N.graph.Preconnected) {W : V → ℝ}
    (hW : N.laplacian *ᵥ W = Pi.single a 1 - Pi.single z 1) (x y : V) :
    W x - W y = N.voltage a z x - N.voltage a z y := by
  -- `W - v` has Laplacian `0`, so it is harmonic everywhere and hence constant.
  have hharm (x : V) : N.HarmonicAt (W - N.voltage a z) x := by
    rw [harmonicAt_iff_laplacian_mulVec_apply_eq_zero, mulVec_sub, hW,
      N.laplacian_mulVec_voltage hN, sub_self, Pi.zero_apply]
  have h := N.eq_of_eqOn_of_harmonicAt (B := {z}) (f := W - N.voltage a z)
    (g := fun _ => (W - N.voltage a z) z) (fun v hv => by rw [Set.mem_singleton_iff.1 hv])
    (fun v _ => hharm v) (fun v _ => N.harmonicAt_const _ v) fun v => ⟨z, rfl, hN v z⟩
  have hx := congrFun h x
  have hy := congrFun h y
  simp only [Pi.sub_apply] at hx hy
  linarith

/-- On a preconnected network, every potential `W` whose Laplacian is `δ_a - δ_z` drops by the
effective resistance from `a` to `z`: `W a - W z = R(a ↔ z)`. Such a potential differs from the
voltage of a unit current from `a` to `z` by a constant. -/
theorem sub_eq_effResistance_of_laplacian_mulVec_eq (hN : N.graph.Preconnected) {W : V → ℝ}
    (hW : N.laplacian *ᵥ W = Pi.single a 1 - Pi.single z 1) :
    W a - W z = N.effResistance a z := by
  rw [N.sub_eq_voltage_sub_of_laplacian_mulVec_eq hN hW, voltage_apply_right, sub_zero,
    effResistance_def]

/-- Multiplying all conductances by `c` divides the voltage of a unit current by `c`. No
connectivity is assumed, and for `c = 0` both sides are `0`. -/
@[simp]
theorem voltage_reweight_const (c : ℝ≥0) (a z : V) :
    (N.reweight fun _ => c).voltage a z = (c : ℝ)⁻¹ • N.voltage a z := by
  by_cases hN' : (N.reweight fun _ => c).graph.Connected
  · have hN : N.graph.Connected := hN'.mono (N.graph_reweight_le _)
    rcases eq_or_ne c 0 with rfl | hc
    · -- A connected network without edges has one vertex.
      have hL := (N.reweight fun _ => (0 : ℝ≥0)).laplacian_mulVec_voltage
        hN'.preconnected (a := a) (z := z)
      have ha : a = z := by
        by_contra ha
        simpa [ha] using congrFun hL a
      simp [ha]
    · have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
      funext x
      have h := (N.reweight fun _ => c).sub_eq_voltage_sub_of_laplacian_mulVec_eq
        hN'.preconnected (W := (c : ℝ)⁻¹ • N.voltage a z) (a := a) (z := z)
        (by rw [laplacian_reweight_const, smul_mulVec, mulVec_smul, smul_inv_smul₀ hc',
          N.laplacian_mulVec_voltage hN.preconnected]) x z
      simpa using h.symm
  · rw [voltage_eq_zero_of_not_connected _ hN']
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [N.graph_reweight_of_pos _ fun _ _ => pos_iff_ne_zero.2 hc] at hN'
      rw [N.voltage_eq_zero_of_not_connected hN', smul_zero]

/-- Pulling a constant factor `c` out of a reweighting divides the voltage of a unit current by
`c`. This is the form of `voltage_reweight_const` that applies to a network already reweighted. -/
@[simp]
theorem voltage_reweight_const_mul (c : ℝ≥0) (s : Sym2 V → ℝ≥0) (a z : V) :
    (N.reweight fun e => c * s e).voltage a z = (c : ℝ)⁻¹ • (N.reweight s).voltage a z := by
  rw [← reweight_reweight, voltage_reweight_const]

/-- Multiplying all conductances by `c` divides every effective resistance by `c`. No connectivity
is assumed, and for `c = 0` both sides are `0`. -/
@[simp]
theorem effResistance_reweight_const (c : ℝ≥0) (a z : V) :
    (N.reweight fun _ => c).effResistance a z = (c : ℝ)⁻¹ * N.effResistance a z := by
  simp [effResistance_def]

/-- Pulling a constant factor `c` out of a reweighting divides every effective resistance by `c`.
This is the form of `effResistance_reweight_const` that applies to a network already
reweighted. -/
@[simp]
theorem effResistance_reweight_const_mul (c : ℝ≥0) (s : Sym2 V → ℝ≥0) (a z : V) :
    (N.reweight fun e => c * s e).effResistance a z =
      (c : ℝ)⁻¹ * (N.reweight s).effResistance a z := by
  rw [← reweight_reweight, effResistance_reweight_const]

/-- On a preconnected network, the inverse of the grounded Laplacian at `z` solves the Poisson
equation `L W = f` for every `f` whose entries sum to `0`: extending `(L_z)⁻¹ f` by `0` at `z`
gives a potential whose Laplacian is `f`. -/
theorem laplacian_mulVec_extend_inv_groundedLaplacian_mulVec (hN : N.graph.Preconnected) (z : V)
    (hf : ∑ x, f x = 0) :
    N.laplacian *ᵥ Function.extend Subtype.val
      ((N.groundedLaplacian z)⁻¹ *ᵥ (f ∘ (Subtype.val : {x // x ≠ z} → V))) 0 = f := by
  refine N.laplacian_mulVec_eq_of_forall_ne z (fun x hx => ?_) hf
  rw [← N.laplacian_submatrix_mulVec_apply (· ≠ z) _ ⟨x, hx⟩, ← groundedLaplacian_def,
    mulVec_mulVec, mul_nonsing_inv _ (N.isUnit_det_groundedLaplacian hN z), one_mulVec,
    Function.comp_apply]

/-- **Voltage drops through the grounded Green function.** For all vertices `z`, `x`, `y`, `a`,
`b`, let `b_{xy}` be `δ_x - δ_y` with the coordinate `z` deleted, and let `L_z` be the grounded
Laplacian at `z`. Then `b_{xy}ᵀ (L_z)⁻¹ b_{ab} = v_{ab}(x) - v_{ab}(y)`, the voltage drop from `x`
to `y` of the unit current from `a` to `b`. The grounded vertex `z` is arbitrary. No connectivity
is assumed: on a disconnected network `(L_z)⁻¹` is Mathlib's junk value `0` and every voltage is
`0`. -/
theorem dotProduct_inv_groundedLaplacian_mulVec_eq_voltage_sub (z x y a b : V) :
    ((Pi.single x 1 - Pi.single y 1 : V → ℝ) ∘ (Subtype.val : {t // t ≠ z} → V)) ⬝ᵥ
        (N.groundedLaplacian z)⁻¹ *ᵥ ((Pi.single a 1 - Pi.single b 1 : V → ℝ) ∘ Subtype.val) =
      N.voltage a b x - N.voltage a b y := by
  set d : V → ℝ := Pi.single a 1 - Pi.single b 1 with hd
  by_cases hN : N.graph.Connected
  swap
  · have h : ¬IsUnit (N.groundedLaplacian z).det := by
      rwa [isUnit_det_groundedLaplacian_iff]
    simp [nonsing_inv_apply_not_isUnit _ h, N.voltage_eq_zero_of_not_connected hN]
  -- `W`, the extension of `(L_z)⁻¹ b_{ab}` by `0` at `z`, has Laplacian `δ_a - δ_b`.
  set W : V → ℝ := Function.extend Subtype.val
    ((N.groundedLaplacian z)⁻¹ *ᵥ (d ∘ (Subtype.val : {t // t ≠ z} → V))) 0 with hW
  have hLW : N.laplacian *ᵥ W = d :=
    N.laplacian_mulVec_extend_inv_groundedLaplacian_mulVec hN.preconnected z
      (by simp [hd, sum_sub_distrib])
  rw [← N.sub_eq_voltage_sub_of_laplacian_mulVec_eq hN.preconnected hLW,
    ← dotProduct_extend_zero Subtype.val_injective, ← hW, sub_dotProduct,
    single_one_dotProduct, single_one_dotProduct]

/-- **Effective resistance through any grounding.** For all vertices `z`, `x`, `y`, let `b` be
`δ_x - δ_y` with the coordinate `z` deleted, and let `L_z` be the grounded Laplacian at `z`. Then
`bᵀ (L_z)⁻¹ b = R(x ↔ y)`. The grounded vertex `z` need not be `x` or `y`. No connectivity is
assumed: on a disconnected network `(L_z)⁻¹` is Mathlib's junk value `0` and every effective
resistance is `0`. -/
theorem dotProduct_inv_groundedLaplacian_mulVec (z x y : V) :
    ((Pi.single x 1 - Pi.single y 1 : V → ℝ) ∘ (Subtype.val : {t // t ≠ z} → V)) ⬝ᵥ
        (N.groundedLaplacian z)⁻¹ *ᵥ ((Pi.single x 1 - Pi.single y 1 : V → ℝ) ∘ Subtype.val) =
      N.effResistance x y := by
  rw [dotProduct_inv_groundedLaplacian_mulVec_eq_voltage_sub, voltage_apply_right, sub_zero,
    effResistance_def]

/-! ### The Green function of the Dirichlet problem -/

section DirichletGreen

variable {N} {B : Finset V}

variable (N) in
/-- The Green function `g_B` of the Dirichlet problem outside a finite set `B` of vertices: the
inverse of the Laplacian with the rows and the columns of the vertices of `B` deleted, a matrix
indexed by the vertices outside `B`. When every vertex can reach `B` it inverts the restricted
Laplacian (`TauCeti.ElectricalNetwork.dirichletGreen_mul_laplacian_submatrix`) and
`g_B x y = P_y(τ_x < τ_B) / cap({x}, B)` (`TauCeti.ElectricalNetwork.dirichletGreen_apply`).
When the restricted Laplacian is singular, for instance when `B` is empty, `g_B` is Mathlib's junk
value `0`. -/
noncomputable def dirichletGreen (B : Finset V) : Matrix {x // x ∉ B} {x // x ∉ B} ℝ :=
  (N.laplacian.submatrix Subtype.val Subtype.val)⁻¹

variable (N) in
/-- The Green function outside `B` is the inverse of the Laplacian restricted to the vertices
outside `B`. -/
theorem dirichletGreen_def (B : Finset V) :
    N.dirichletGreen B = (N.laplacian.submatrix Subtype.val Subtype.val)⁻¹ := (rfl)

/-- The Green function is a symmetric matrix, since the Laplacian is. No connectivity is
assumed. -/
theorem isSymm_dirichletGreen (B : Finset V) : (N.dirichletGreen B).IsSymm :=
  (N.isSymm_laplacian.submatrix _).inv

/-- **Symmetry of the Green function**: `g_B x y = g_B y x`. No connectivity is assumed. -/
theorem dirichletGreen_apply_comm (B : Finset V) (x y : {x // x ∉ B}) :
    N.dirichletGreen B x y = N.dirichletGreen B y x :=
  (isSymm_dirichletGreen B).apply y x

/-- The Laplacian restricted to the vertices outside `B` is invertible when every vertex can
reach `B`. -/
private theorem isUnit_det_laplacian_submatrix_compl (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) :
    IsUnit (N.laplacian.submatrix (Subtype.val : {x // x ∉ B} → V) Subtype.val).det :=
  N.isUnit_det_laplacian_submatrix fun v => (hB v).imp fun _ hb => ⟨not_not.2 hb.1, hb.2⟩

/-- If every vertex can reach `B`, the Green function outside `B` is a right inverse of the
restricted Laplacian. -/
@[simp]
theorem laplacian_submatrix_mul_dirichletGreen (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) :
    N.laplacian.submatrix Subtype.val Subtype.val * N.dirichletGreen B = 1 :=
  mul_nonsing_inv _ (isUnit_det_laplacian_submatrix_compl hB)

/-- If every vertex can reach `B`, the Green function outside `B` is a left inverse of the
restricted Laplacian. -/
@[simp]
theorem dirichletGreen_mul_laplacian_submatrix (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) :
    N.dirichletGreen B * N.laplacian.submatrix Subtype.val Subtype.val = 1 :=
  nonsing_inv_mul _ (isUnit_det_laplacian_submatrix_compl hB)

/-- **The Green function solves the Dirichlet problem.** If every vertex can reach `B`, a potential
`f` vanishing on `B` is recovered outside `B` from its Laplacian there:
`f x = ∑_{y ∉ B} g_B x y (L f) y` for every `x ∉ B`. -/
@[simp]
theorem dirichletGreen_mulVec_laplacian_mulVec (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b)
    {f : V → ℝ} (hf : ∀ x ∈ B, f x = 0) :
    N.dirichletGreen B *ᵥ ((N.laplacian *ᵥ f) ∘ Subtype.val) = f ∘ Subtype.val := by
  have hext : Function.extend Subtype.val (f ∘ Subtype.val : {x // x ∉ B} → ℝ) 0 = f := by
    funext v
    by_cases hv : v ∈ B
    · rw [Function.extend_val_apply' (p := (· ∉ B)) (not_not.2 hv), Pi.zero_apply, hf v hv]
    · exact Function.extend_val_apply (p := (· ∉ B)) hv
  have hL : (N.laplacian *ᵥ f) ∘ Subtype.val =
      N.laplacian.submatrix Subtype.val Subtype.val *ᵥ (f ∘ Subtype.val : {x // x ∉ B} → ℝ) :=
    funext fun x => by rw [Function.comp_apply, N.laplacian_submatrix_mulVec_apply, hext]
  rw [hL, mulVec_mulVec, dirichletGreen_mul_laplacian_submatrix hB, one_mulVec]

/-- **The Green function outside a vertex is given by voltages.** For `B = {z}` and vertices `x`,
`a` other than `z`, `g_{{z}} x a` is the voltage at `x` of a unit current from `a` to `z`. No
connectivity is assumed. -/
theorem dirichletGreen_singleton_apply (z : V) (x a : {x // x ∉ ({z} : Finset V)}) :
    N.dirichletGreen {z} x a = N.voltage a z x := by
  have ha : (a : V) ≠ z := Finset.mem_singleton.not.1 a.property
  have hx : (x : V) ≠ z := Finset.mem_singleton.not.1 x.property
  let e : {x // x ∉ ({z} : Finset V)} ≃ {x // x ≠ z} :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_singleton.not
  have hL : N.laplacian.submatrix (Subtype.val : {x // x ∉ ({z} : Finset V)} → V) Subtype.val =
      (N.groundedLaplacian z).submatrix e e := by
    ext
    simp [e]
  rw [dirichletGreen_def, hL, inv_submatrix_equiv, submatrix_apply, N.voltage_apply_of_ne ha hx,
    Equiv.subtypeEquivRight_apply, Equiv.subtypeEquivRight_apply]

/-- The diagonal entries of the Green function outside a vertex `z` are effective resistances:
`g_{{z}} a a = R(a ↔ z)`. No connectivity is assumed. -/
theorem dirichletGreen_singleton_apply_self (z : V) (a : {x // x ∉ ({z} : Finset V)}) :
    N.dirichletGreen {z} a a = N.effResistance a z := by
  rw [dirichletGreen_singleton_apply, effResistance_def]

end DirichletGreen

end TauCeti.ElectricalNetwork

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Laplacian of the unit network of `G` is the Laplacian matrix `G.lapMatrix ℝ` of `G`. -/
@[simp]
theorem laplacian_unitNetwork : G.unitNetwork.laplacian = G.lapMatrix ℝ := by
  have h : of G.unitNetwork.cond = G.adjMatrix ℝ := by
    ext x y
    simp [adjMatrix_apply]
  rw [TauCeti.ElectricalNetwork.laplacian_def, h, laplacian_adjMatrix]

end SimpleGraph
