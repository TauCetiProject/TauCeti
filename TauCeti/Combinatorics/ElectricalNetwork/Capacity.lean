/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability

/-!
# Capacities between sets of vertices

For finite sets `A` and `B` of vertices of a finite electrical network, the capacity
`cap(A, B) = ∑ x ∈ A, c x * P_x(τ_B < τ_A⁺)` weighs the escape probability from each vertex of
`A` to `B` by the weight `c x` of the vertex. It is the potential-theoretic quantity through which
hitting times and hitting probabilities of the random walk between `A` and `B` are estimated, and
the normalized weights `c x * P_x(τ_B < τ_A⁺) / cap(A, B)` form the equilibrium measure on `A`.
For two vertices `a ≠ z` of a preconnected network the capacity is the effective conductance
`1 / R(a ↔ z)`.

For disjoint `A` and `B`, the capacity is the Dirichlet energy of the equilibrium potential
`h = P_·(τ_A < τ_B)`, with no connectivity assumed. Summing by parts, `E(h) = ∑ x, h x * (L h) x`,
where the Laplacian `L h` vanishes off `A ∪ B` by harmonicity, `h` vanishes on `B`, and at a vertex
`x` of `A` the potential is `1` and `(L h) x = c x * P_x(τ_B < τ_A⁺)` is the current leaving `x`
(`TauCeti.ElectricalNetwork.sum_cond_mul_sub_hitBefore`). On a component meeting `A ∪ B` the
potential `P_·(τ_B < τ_A)` is `1 - h`, and on any other component both potentials are constant, so
the two potentials have the same energy and the capacity is symmetric. On a preconnected network
the capacity is positive when `A` and `B` are both nonempty, since `h` is then not constant.

The equilibrium potential is harmonic off `A ∪ B`, so it has the least energy among the potentials
equal to `1` on `A` and `0` on `B`. This is **Dirichlet's principle for sets**: the capacity is
the least such energy, and on a preconnected network with `A ∪ B` nonempty the equilibrium
potential is the only potential attaining it. Shrinking the admissible set shows that the capacity
grows with `A` and with `B`, and raising the conductances raises every energy and hence every
capacity.

Capacities from a single vertex `y` also bound the equilibrium potential at `y`: the walk from `y`
starts afresh at each return to `y`, so it enters `A` before `B` with probability at most
`cap({y}, A) / cap({y}, B)`. The proof given here compares potentials instead of paths: by the
maximum principle, `P_·(τ_A < τ_B) ≤ P_·(τ_A < τ_y) + P_y(τ_A < τ_B) * (1 - P_·(τ_B < τ_y))` on the
component of `y`, and the weighted average over the first step from `y` is the bound.

## Main definitions

* `TauCeti.ElectricalNetwork.capacity`: the capacity `cap(A, B)`.
* `TauCeti.ElectricalNetwork.equilibriumMeasure`: the equilibrium measure on `A`, with mass
  `c x * P_x(τ_B < τ_A⁺) / cap(A, B)` at `x ∈ A`.

## Main results

* `TauCeti.ElectricalNetwork.isProbabilityMeasure_equilibriumMeasure`: the equilibrium measure is
  a probability measure when the capacity is positive.
* `TauCeti.ElectricalNetwork.capacity_eq_sum_cond_mul_of_harmonicAt`: the capacity is the current
  that a potential equal to `1` on `A`, to `0` on `B` and harmonic elsewhere sends out of `A`.
* `TauCeti.ElectricalNetwork.capacity_singleton_union_of_forall_mem_support`: the capacities from a
  cut vertex `x` to sets on two different sides of it add up.
* `TauCeti.ElectricalNetwork.capacity_eq_dirichletEnergy`: the capacity is the Dirichlet energy of
  the equilibrium potential.
* `TauCeti.ElectricalNetwork.capacity_comm` and
  `TauCeti.ElectricalNetwork.capacity_pos_of_reachable`: the capacity between disjoint sets is
  symmetric, and positive when a vertex of one can reach a vertex of the other;
  `TauCeti.ElectricalNetwork.capacity_pos` is the case of a preconnected network.
* `TauCeti.ElectricalNetwork.isLeast_dirichletEnergy_capacity`: **Dirichlet's principle for
  sets**, and `TauCeti.ElectricalNetwork.dirichletEnergy_eq_capacity_iff`: the equilibrium
  potential is its only minimizer.
* `TauCeti.ElectricalNetwork.capacity_mono_left`, `TauCeti.ElectricalNetwork.capacity_mono_right`
  and `TauCeti.ElectricalNetwork.capacity_le_of_cond_le`: monotonicity in the sets and Rayleigh's
  monotonicity law.
* `TauCeti.ElectricalNetwork.capacity_singleton`: the capacity between two vertices is the
  effective conductance, and `TauCeti.ElectricalNetwork.hitBefore_singleton_div_capacity`: the
  equilibrium potential between them divided by the capacity is the voltage of a unit current.
* `TauCeti.ElectricalNetwork.dirichletGreen_apply`: **the Green function through capacities**,
  `g_B x y = P_y(τ_x < τ_B) / cap({x}, B)` for the Green function
  `g_B = TauCeti.ElectricalNetwork.dirichletGreen B` of the Dirichlet problem outside `B`.
* `TauCeti.ElectricalNetwork.hitBefore_le_capacity_div`: **the renewal bound**
  `P_y(τ_A < τ_B) ≤ cap({y}, A) / cap({y}, B)` for a vertex `y` that can reach `B`, and
  `TauCeti.ElectricalNetwork.hitBefore_mul_capacity_le`, its product form for every vertex;
  `TauCeti.ElectricalNetwork.hitBefore_mul_capacity_le_of_subset` allows the capacity to any finite
  subset of `A ∪ B` in place of `cap({y}, B)`.
* `TauCeti.ElectricalNetwork.hitBefore_le_of_capacity_le` and
  `TauCeti.ElectricalNetwork.one_sub_le_hitBefore_of_capacity_le`: `P_y(τ_A < τ_B)` is at most `δ`
  when `cap({y}, A) ≤ δ * cap({y}, B)`, and at least `1 - δ` when
  `cap({y}, B) ≤ δ * cap({y}, A)`.

## References

* C. Landim, *Metastable Markov chains*, Probab. Surveys 16 (2019), 143–227, §14, (14.1), (14.2),
  (14.6), (14.7), (14.11) and Theorem 14.2.
* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Comm. Math. Phys. 228 (2002), 219–255, §2 and Theorem 3.1.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.2 and §2.4.
-/

public section

open MeasureTheory Finset

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V)

/-- The capacity `cap(A, B) = ∑ x ∈ A, c x * P_x(τ_B < τ_A⁺)` between finite sets `A` and `B` of
vertices: the escape probabilities from the vertices of `A` to `B`, weighted by the weights of the
vertices. -/
noncomputable def capacity (A B : Finset V) : ℝ :=
  ∑ x ∈ A, N.weight x * N.escapeProb A B x

/-- The defining formula of the capacity. -/
theorem capacity_def (A B : Finset V) :
    N.capacity A B = ∑ x ∈ A, N.weight x * N.escapeProb A B x := (rfl)

/-- The equilibrium measure on `A` relative to `B`: the measure with mass
`c x * P_x(τ_B < τ_A⁺) / cap(A, B)` at each `x ∈ A` and no mass off `A`. It is a probability
measure when the capacity is positive, and the zero measure when the capacity vanishes. -/
noncomputable def equilibriumMeasure (A B : Finset V) : Measure V :=
  ∑ x ∈ A, ENNReal.ofReal (N.weight x * N.escapeProb A B x / N.capacity A B) • Measure.dirac x

variable {N} {A A' B B' : Finset V} {x : V}

/-- Capacities are nonnegative. -/
theorem capacity_nonneg (A B : Finset V) : 0 ≤ N.capacity A B :=
  sum_nonneg fun x _ => mul_nonneg (N.weight_nonneg x) (escapeProb_nonneg _ _ x)

/-- The capacity of a single vertex is its weight times its escape probability. -/
theorem capacity_singleton_left (x : V) (B : Finset V) :
    N.capacity {x} B = N.weight x * N.escapeProb {x} B x := by
  simp [capacity_def]

/-- The capacity from a set is at most the total weight of its vertices. -/
theorem capacity_le_sum_weight (A B : Finset V) : N.capacity A B ≤ ∑ x ∈ A, N.weight x :=
  sum_le_sum fun x _ => mul_le_of_le_one_right (N.weight_nonneg x) (escapeProb_le_one _ _ x)

/-- The capacity from a set to a set containing it is the total weight of its vertices. -/
@[simp]
theorem capacity_eq_sum_weight_of_subset (hAB : A ⊆ B) :
    N.capacity A B = ∑ x ∈ A, N.weight x :=
  sum_congr rfl fun x hx => by rw [escapeProb_eq_one_of_mem (mem_coe.2 (hAB hx)), mul_one]

/-- **The capacity as a current.** If the potential `f` is `1` on `A`, `0` on `B` and harmonic
elsewhere, then `cap(A, B)` is the current that `f` sends out of `A`. No connectivity is assumed:
on the components that do not meet `A ∪ B` the potential `f` need not be the equilibrium potential,
but no current flows there from `A`. -/
theorem capacity_eq_sum_cond_mul_of_harmonicAt {f : V → ℝ}
    (hfA : ∀ x ∈ A, f x = 1) (hfB : ∀ x ∈ B, f x = 0)
    (hf : ∀ x ∉ (A ∪ B : Set V), N.HarmonicAt f x) :
    N.capacity A B = ∑ x ∈ A, ∑ y, N.cond x y * (1 - f y) := by
  have hd : Disjoint (A : Set V) B := Set.disjoint_left.2 fun x hA hB =>
    one_ne_zero ((hfA x hA).symm.trans (hfB x hB))
  rw [capacity_def]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_cond_mul_sub_hitBefore hd (mem_coe.2 hx),
    hitBefore_eq_one_of_mem_of_disjoint hd (mem_coe.2 hx)]
  refine sum_congr rfl fun y _ => ?_
  rcases (N.nonneg x y).eq_or_lt with hc | hc
  · simp [← hc]
  -- The component of a neighbour `y` of `x` meets `A`, so `f` is the equilibrium potential at `y`.
  rw [N.apply_eq_of_eqOn_of_harmonicAt y
    ⟨x, Or.inl (mem_coe.2 hx), (N.reachable_of_cond_pos hc).symm⟩
    ((eqOn_hitBefore (fun v hv _ => hfA v hv) hfB).mono Set.inter_subset_left)
    (fun v _ hv => hf v hv) fun v _ hv => harmonicAt_hitBefore_of_notMem_union hv]

/-- Suppose that a set `S` of vertices containing `A` borders only on the vertex `x ∉ S`. The
potential `P_·(τ_x < τ_A)`, cut off to `1` outside `S`, is harmonic off `{x} ∪ A`. -/
private theorem harmonicAt_ite_hitBefore {S : Set V} [DecidablePred (· ∈ S)] (hxS : x ∉ S)
    (hAS : ∀ a ∈ A, a ∈ S) (hS : ∀ u ∈ S, ∀ v ∉ S, v ≠ x → N.cond u v = 0)
    {v : V} (hv : v ∉ (({x} : Finset V) ∪ A : Set V)) :
    N.HarmonicAt (fun u => if u ∈ S then N.hitBefore {x} A u else 1) v := by
  rw [Set.mem_union, coe_singleton, Set.mem_singleton_iff, not_or] at hv
  rw [harmonicAt_def]
  by_cases hvS : v ∈ S
  · refine (sum_congr rfl fun u _ => ?_).trans
      (sum_cond_mul_hitBefore_sub_eq_zero (N := N) (A := {x}) (B := A) hv.1 hv.2)
    rcases eq_or_ne u x with rfl | hux
    · simp [hvS, hxS, hitBefore_eq_one_of_mem_of_notMem (N := N) (Set.mem_singleton u)
        (mem_coe.not.2 fun hu => hxS (hAS u hu))]
    · by_cases huS : u ∈ S
      · simp [hvS, huS]
      · simp [hS v hvS u huS hux]
  · refine sum_eq_zero fun u _ => ?_
    by_cases huS : u ∈ S
    · simp [N.symm v u, hS u huS v hvS hv.1]
    · simp [hvS, huS]

/-- **Conductances in parallel at a cut vertex.** If every walk from a vertex of `A` to a vertex of
`B` passes through `x`, and `x` lies in neither set, then
`cap({x}, A ∪ B) = cap({x}, A) + cap({x}, B)`. No connectivity is assumed. -/
theorem capacity_singleton_union_of_forall_mem_support [DecidableEq V] (hxA : x ∉ A) (hxB : x ∉ B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ p : N.graph.Walk a b, x ∈ p.support) :
    N.capacity {x} (A ∪ B) = N.capacity {x} A + N.capacity {x} B := by
  classical
  -- `S` is the side of `A`: the vertices reached from `A` without meeting `x`.
  let S : Set V := {v | ∃ a ∈ A, ∃ p : N.graph.Walk a v, x ∉ p.support}
  have hxS : x ∉ S := fun ⟨_, _, p, hp⟩ => hp p.end_mem_support
  have hAS : ∀ a ∈ A, a ∈ S := fun a ha =>
    ⟨a, ha, .nil, by simpa using (ne_of_mem_of_not_mem ha hxA).symm⟩
  have hS : ∀ u ∈ S, ∀ v ∉ S, v ≠ x → N.cond u v = 0 := by
    rintro u ⟨a, ha, p, hp⟩ v hv hvx
    refine N.cond_eq_zero_of_not_adj (fun huv => hv (huv ▸ ⟨a, ha, p, hp⟩)) fun hadj => hv ?_
    exact ⟨a, ha, p.concat hadj, by simp [SimpleGraph.Walk.support_concat, hp, hvx.symm]⟩
  -- `T` is the rest of the network without `x`, which contains `B`.
  let T : Set V := {v | v ∉ S ∧ v ≠ x}
  have hxT : x ∉ T := fun hx => hx.2 rfl
  have hBT : ∀ b ∈ B, b ∈ T := fun b hb =>
    ⟨fun ⟨a, ha, p, hp⟩ => hp (h a ha b hb p), ne_of_mem_of_not_mem hb hxB⟩
  have hT : ∀ u ∈ T, ∀ v ∉ T, v ≠ x → N.cond u v = 0 := fun u hu v hv hvx => by
    rw [N.symm, hS v (by_contra fun hvS => hv ⟨hvS, hvx⟩) u hu.1 hu.2]
  let f (v : V) : ℝ := if v ∈ S then N.hitBefore {x} A v else 1
  let g (v : V) : ℝ := if v ∈ T then N.hitBefore {x} B v else 1
  have hf {v : V} (hv : v ∉ (({x} : Finset V) ∪ A : Set V)) : N.HarmonicAt f v :=
    harmonicAt_ite_hitBefore hxS hAS hS hv
  have hg {v : V} (hv : v ∉ (({x} : Finset V) ∪ B : Set V)) : N.HarmonicAt g v :=
    harmonicAt_ite_hitBefore hxT hBT hT hv
  have hfA : ∀ v ∈ A, f v = 0 := fun v hv => by simp [f, hAS v hv, hv]
  have hgB : ∀ v ∈ B, g v = 0 := fun v hv => by simp [g, hBT v hv, hv]
  have hfx : f x = 1 := ite_eq_right hxS
  have hgx : g x = 1 := ite_eq_right hxT
  -- `f + g - 1` is `1` at `x`, vanishes on `A ∪ B` and is harmonic elsewhere.
  rw [capacity_eq_sum_cond_mul_of_harmonicAt (f := fun v => (f + g) v + -1), sum_singleton,
    capacity_eq_sum_cond_mul_of_harmonicAt (f := f) (by simpa using hfx) hfA fun v => hf,
    capacity_eq_sum_cond_mul_of_harmonicAt (f := g) (by simpa using hgx) hgB fun v => hg,
    sum_singleton, sum_singleton, ← sum_add_distrib]
  · exact sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring
  · simp [hfx, hgx]
  · intro v hv
    rcases mem_union.1 hv with hv | hv
    · simp [hfA v hv, g, T, hAS v hv]
    · simp [hgB v hv, f, (hBT v hv).1]
  · intro v hv
    simp only [coe_union, Set.mem_union, not_or] at hv
    rw [harmonicAt_add_const_iff]
    exact (hf (by simp_all)).add (hg (by simp_all))

open Matrix in
/-- Outside `B`, the Laplacian of the equilibrium potential `P_·(τ_x < τ_B)` is `cap({x}, B)` at
`x` and `0` elsewhere: the potential is harmonic outside `B ∪ {x}` and sends the current
`cap({x}, B)` out of `x`. No connectivity is assumed. -/
theorem laplacian_mulVec_hitBefore_singleton_comp_val [DecidableEq V] (x : {x // x ∉ B}) :
    (N.laplacian *ᵥ N.hitBefore {(x : V)} B) ∘ Subtype.val =
      N.capacity {(x : V)} B • Pi.single x 1 := by
  funext w
  rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hw : w = x
  · subst hw
    rw [laplacian_mulVec_apply, Pi.single_eq_same, mul_one, capacity_singleton_left,
      ← sum_cond_mul_sub_hitBefore (Set.disjoint_singleton_left.2 w.property)
        (Set.mem_singleton _)]
  · rw [Pi.single_eq_of_ne hw, mul_zero,
      ← harmonicAt_iff_laplacian_mulVec_apply_eq_zero]
    exact harmonicAt_hitBefore (Set.mem_singleton_iff.not.2 (Subtype.coe_ne_coe.2 hw)) w.property

open Matrix in
/-- **The Green function through capacities.** If every vertex can reach `B`, as on a preconnected
network with `B` nonempty, then for vertices `x` and `y` outside `B`,
`g_B x y = P_y(τ_x < τ_B) / cap({x}, B)`. -/
theorem dirichletGreen_apply [DecidableEq V] (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b)
    (x y : {x // x ∉ B}) :
    N.dirichletGreen B x y = N.hitBefore {(x : V)} B y / N.capacity {(x : V)} B := by
  -- The column of `x` of `g_B`, scaled by `cap({x}, B)`, is the equilibrium potential.
  have hcol := dirichletGreen_mulVec_laplacian_mulVec hB (f := N.hitBefore {(x : V)} B)
    fun b hb => hitBefore_eq_zero_of_mem (Finset.mem_coe.2 hb)
  rw [laplacian_mulVec_hitBefore_singleton_comp_val, mulVec_smul, mulVec_single_one] at hcol
  have happ (w : {x // x ∉ B}) :
      N.capacity {(x : V)} B * N.dirichletGreen B w x = N.hitBefore {(x : V)} B w :=
    congrFun hcol w
  -- At `x` the potential is `1`, so the capacity does not vanish.
  have hcap : N.capacity {(x : V)} B ≠ 0 := by
    intro h
    have := happ x
    rw [h, zero_mul, hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton _) x.property] at this
    exact zero_ne_one this
  rw [dirichletGreen_apply_comm, eq_div_iff hcap, mul_comm, happ]

/-- The diagonal entries of the Green function are the inverse capacities:
`g_B x x = 1 / cap({x}, B)` when every vertex can reach `B`. -/
theorem dirichletGreen_apply_self [DecidableEq V] (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b)
    (x : {x // x ∉ B}) : N.dirichletGreen B x x = (N.capacity {(x : V)} B)⁻¹ := by
  rw [dirichletGreen_apply hB, hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton _) x.property,
    one_div]

/-- The capacity from the empty set vanishes. -/
theorem capacity_empty_left (B : Finset V) : N.capacity ∅ B = 0 := by
  simp

/-- The capacity to the empty set vanishes: the walk never enters it. -/
@[simp]
theorem capacity_empty_right (A : Finset V) : N.capacity A ∅ = 0 := by
  simp [capacity_def]

/-! ### The equilibrium measure -/

/-- The equilibrium measure gives the vertex `x ∈ A` the mass `c x * P_x(τ_B < τ_A⁺) / cap(A, B)`.
-/
theorem equilibriumMeasure_singleton_of_mem (hx : x ∈ A) :
    N.equilibriumMeasure A B {x} =
      ENNReal.ofReal (N.weight x * N.escapeProb A B x / N.capacity A B) := by
  rw [equilibriumMeasure, _root_.sum_apply, sum_eq_single_of_mem x hx]
  · simp
  · intro y _ hyx
    simp [hyx]

/-- The equilibrium measure on `A` gives no mass to vertices outside `A`. -/
theorem equilibriumMeasure_singleton_of_notMem (hx : x ∉ A) :
    N.equilibriumMeasure A B {x} = 0 := by
  rw [equilibriumMeasure, _root_.sum_apply]
  refine sum_eq_zero fun y hy => ?_
  simp [ne_of_mem_of_not_mem hy hx]

/-- The equilibrium measure is the zero measure when the capacity vanishes. -/
theorem equilibriumMeasure_eq_zero_of_capacity_eq_zero (h : N.capacity A B = 0) :
    N.equilibriumMeasure A B = 0 := by
  simp [equilibriumMeasure, h]

/-- For a vertex `x` of nonzero capacity to `B`, the equilibrium measure on `{x}` is the point mass
at `x`. -/
theorem equilibriumMeasure_singleton_left (h : N.capacity {x} B ≠ 0) :
    N.equilibriumMeasure {x} B = Measure.dirac x := by
  rw [equilibriumMeasure, sum_singleton, coe_singleton, ← capacity_singleton_left, div_self h,
    ENNReal.ofReal_one, one_smul]

/-- The equilibrium measure is a probability measure when the capacity is positive. -/
theorem isProbabilityMeasure_equilibriumMeasure (h : 0 < N.capacity A B) :
    IsProbabilityMeasure (N.equilibriumMeasure A B) := by
  constructor
  rw [equilibriumMeasure, _root_.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
      div_nonneg (mul_nonneg (N.weight_nonneg x) (escapeProb_nonneg _ _ x)) h.le,
    ← sum_div, ← capacity_def, div_self h.ne', ENNReal.ofReal_one]

/-! ### Capacity as energy -/

open Matrix in
/-- For disjoint `A` and `B`, the Laplacian pairing of the equilibrium potential
`h = P_·(τ_A < τ_B)` with a potential `f` vanishing on `B` is
`∑ x ∈ A, f x * (c x * P_x(τ_B < τ_A⁺))`: off `A ∪ B` the potential `h` is harmonic, and at a
vertex of `A` it sends out the current `c x * P_x(τ_B < τ_A⁺)`. No connectivity is assumed. -/
theorem dotProduct_laplacian_mulVec_hitBefore [DecidableEq V] (hAB : Disjoint A B) {f : V → ℝ}
    (hf : ∀ x ∈ B, f x = 0) :
    f ⬝ᵥ (N.laplacian *ᵥ N.hitBefore A B) =
      ∑ x ∈ A, f x * (N.weight x * N.escapeProb A B x) := by
  rw [dotProduct, ← sum_subset (subset_univ A) fun x _ hxA => ?_]
  · refine sum_congr rfl fun x hx => ?_
    rw [laplacian_mulVec_apply, sum_cond_mul_sub_hitBefore (disjoint_coe.2 hAB) hx]
  · by_cases hxB : x ∈ B
    · rw [hf x hxB, zero_mul]
    · rw [(harmonicAt_iff_laplacian_mulVec_apply_eq_zero N).1
        (harmonicAt_hitBefore (mem_coe.not.2 hxA) (mem_coe.not.2 hxB)), mul_zero]

/-- **Capacity as energy.** For disjoint `A` and `B`, the capacity is the Dirichlet energy of the
equilibrium potential `P_·(τ_A < τ_B)`. No connectivity is assumed. -/
theorem capacity_eq_dirichletEnergy (hAB : Disjoint A B) :
    N.capacity A B = N.dirichletEnergy (N.hitBefore A B) := by
  classical
  rw [dirichletEnergy_eq_dotProduct, capacity_def,
    dotProduct_laplacian_mulVec_hitBefore hAB fun x hx => hitBefore_eq_zero_of_mem (mem_coe.2 hx)]
  refine sum_congr rfl fun x hx => ?_
  rw [hitBefore_eq_one_of_mem_of_disjoint (disjoint_coe.2 hAB) (mem_coe.2 hx), one_mul]

/-- The equilibrium potentials `P_·(τ_A < τ_B)` and `P_·(τ_B < τ_A)` of disjoint sets have the same
Dirichlet energy. On a component meeting `A ∪ B` they add up to `1`, and on any other component
both are constant. -/
theorem dirichletEnergy_hitBefore_comm {A B : Set V} (hAB : Disjoint A B) :
    N.dirichletEnergy (N.hitBefore B A) = N.dirichletEnergy (N.hitBefore A B) := by
  simp only [dirichletEnergy_def]
  refine congrArg (· / 2) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  rcases (N.nonneg x y).eq_or_lt with hc | hc
  · simp [← hc]
  have hxy := N.reachable_of_cond_pos hc
  by_cases hx : ∃ b ∈ A ∪ B, N.graph.Reachable x b
  · have hy : ∃ b ∈ A ∪ B, N.graph.Reachable y b :=
      hx.imp fun b hb => ⟨hb.1, hxy.symm.trans hb.2⟩
    rw [eq_sub_of_add_eq' (hitBefore_add_hitBefore hAB hx),
      eq_sub_of_add_eq' (hitBefore_add_hitBefore hAB hy)]
    ring
  · push Not at hx
    rw [hitBefore_eq_of_reachable hx hxy, hitBefore_eq_of_reachable (fun b hb => hx b hb.symm) hxy,
      sub_self, sub_self]

/-- **Symmetry of the capacity.** The capacity between disjoint sets does not depend on their
order. No connectivity is assumed. -/
theorem capacity_comm (hAB : Disjoint A B) : N.capacity A B = N.capacity B A := by
  rw [capacity_eq_dirichletEnergy hAB, capacity_eq_dirichletEnergy hAB.symm,
    dirichletEnergy_hitBefore_comm (disjoint_coe.2 hAB)]

/-- **Positivity of the capacity.** The capacity between disjoint sets is positive when some
vertex of `A` can reach a vertex of `B`. -/
theorem capacity_pos_of_reachable (hAB : Disjoint A B) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hab : N.graph.Reachable a b) : 0 < N.capacity A B := by
  rw [capacity_eq_dirichletEnergy hAB]
  refine (N.dirichletEnergy_nonneg _).lt_of_ne' fun h => ?_
  -- An equilibrium potential of zero energy would agree at `a` and `b`, but it is `1` on `A` and
  -- `0` on `B`.
  have hab := apply_eq_of_dirichletEnergy_eq_zero h hab
  rw [hitBefore_eq_one_of_mem_of_disjoint (disjoint_coe.2 hAB) (mem_coe.2 ha),
    hitBefore_eq_zero_of_mem (mem_coe.2 hb)] at hab
  exact one_ne_zero hab

/-- On a preconnected network the capacity between disjoint nonempty sets is positive. -/
theorem capacity_pos (hN : N.graph.Preconnected) (hAB : Disjoint A B) (hA : A.Nonempty)
    (hB : B.Nonempty) : 0 < N.capacity A B :=
  let ⟨a, ha⟩ := hA
  let ⟨b, hb⟩ := hB
  capacity_pos_of_reachable hAB ha hb (hN a b)

/-- If every component meets `B`, the weight-scaled Green entry is the probability of reaching
the visited vertex before the boundary divided by the probability of escaping from it before
returning. -/
theorem dirichletGreen_mul_weight [DecidableEq V] (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b)
    (x y : {x // x ∉ B}) :
    N.dirichletGreen B x y * N.weight y =
      N.hitBefore {(y : V)} B x / N.escapeProb {(y : V)} B y := by
  -- `g_B x y = P_x(τ_y < τ_B) / cap({y}, B)`, and `cap({y}, B) = c y * P_y(τ_B < τ_y⁺)`.
  obtain ⟨b, hb, hyb⟩ := hB y
  have hcap := capacity_pos_of_reachable (disjoint_singleton_left.2 y.property)
    (mem_singleton_self (y : V)) hb hyb
  rw [capacity_singleton_left] at hcap
  rw [dirichletGreen_apply_comm, dirichletGreen_apply hB, capacity_singleton_left]
  rw [div_mul_eq_mul_div, mul_comm (N.weight y),
    mul_div_mul_right _ _ (left_ne_zero_of_mul hcap.ne')]

/-! ### The renewal bound -/

/-- On the component of `y ∉ A ∪ B`, for every `C ⊆ A ∪ B`,
`P_v(τ_A < τ_B) + P_y(τ_A < τ_B) * P_v(τ_C < τ_y) ≤ P_v(τ_A < τ_y) + P_y(τ_A < τ_B)`: the
difference of the two sides is harmonic off `A ∪ B ∪ {y}`, and the inequality holds there. -/
private theorem hitBefore_add_mul_hitBefore_le {A B C : Set V} {y v : V} (hC : C ⊆ A ∪ B)
    (hyA : y ∉ A) (hyB : y ∉ B) (hv : N.graph.Reachable y v) :
    N.hitBefore A B v + N.hitBefore A B y * N.hitBefore C {y} v ≤
      N.hitBefore A {y} v + N.hitBefore A B y := by
  obtain ⟨b, hb, -, hvb⟩ := N.exists_mem_le_of_harmonicAt (B := A ∪ B ∪ {y})
    (f := N.hitBefore A B - N.hitBefore A {y} + N.hitBefore A B y • N.hitBefore C {y}) v
    ⟨y, Or.inr rfl, hv.symm⟩ fun w _ hw => by
      have hwC : w ∉ C := fun h => hw (Or.inl (hC h))
      simp only [Set.mem_union, not_or] at hw
      exact ((harmonicAt_hitBefore hw.1.1 hw.1.2).sub (harmonicAt_hitBefore hw.1.1 hw.2)).add
        ((harmonicAt_hitBefore hwC hw.2).const_smul _)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hvb
  suffices N.hitBefore A B b - N.hitBefore A {y} b + N.hitBefore A B y * N.hitBefore C {y} b ≤
      N.hitBefore A B y by linarith
  by_cases hby : b ∈ ({y} : Set V)
  · obtain rfl := Set.mem_singleton_iff.1 hby
    simp
  have hmul := mul_le_of_le_one_right (N.hitBefore_nonneg A B y) (N.hitBefore_le_one C {y} b)
  by_cases hbB : b ∈ B
  · rw [hitBefore_eq_zero_of_mem hbB]
    linarith [N.hitBefore_nonneg A {y} b]
  · rw [hitBefore_eq_one_of_mem_of_notMem ((hb.resolve_right hby).resolve_right hbB) hby]
    linarith [N.hitBefore_le_one A B b]

/-- **The renewal bound**, in product form, with the capacity to any finite set `C ⊆ A ∪ B`:
`P_y(τ_A < τ_B) * cap({y}, C) ≤ cap({y}, A)`. No connectivity is assumed, `y` may be any vertex,
and `A` may meet `B`. -/
theorem hitBefore_mul_capacity_le_of_subset {A C : Finset V} {B : Set V}
    (hC : (C : Set V) ⊆ A ∪ B) (y : V) :
    N.hitBefore A B y * N.capacity {y} C ≤ N.capacity {y} A := by
  by_cases hyB : y ∈ B
  · simpa [hitBefore_eq_zero_of_mem hyB] using capacity_nonneg _ _
  by_cases hyA : y ∈ (A : Set V)
  · rw [capacity_eq_sum_weight_of_subset (singleton_subset_iff.2 (mem_coe.1 hyA))]
    exact (mul_le_of_le_one_left (capacity_nonneg _ _) (hitBefore_le_one _ _ y)).trans
      (capacity_le_sum_weight {y} C)
  have hyC : y ∉ (C : Set V) := fun h => (hC h).elim hyA hyB
  -- Average the comparison of potentials over the first step from `y`.
  have hsum := sum_le_sum fun v (_ : v ∈ univ) =>
    show N.cond y v * (N.hitBefore A B v + N.hitBefore A B y * N.hitBefore C {y} v) ≤
        N.cond y v * (N.hitBefore A {y} v + N.hitBefore A B y) by
      rcases (N.nonneg y v).eq_or_lt with hc | hc
      · simp [← hc]
      · exact mul_le_mul_of_nonneg_left
          (hitBefore_add_mul_hitBefore_le hC hyA hyB (N.reachable_of_cond_pos hc)) hc.le
  simp_rw [mul_add, sum_add_distrib, mul_left_comm (N.cond y _), ← mul_sum, ← sum_mul,
    ← N.weight_eq_sum] at hsum
  rw [N.harmonicAt_iff.1 (harmonicAt_hitBefore hyA hyB), ← weight_mul_escapeProb hyA,
    ← weight_mul_escapeProb hyC] at hsum
  rw [capacity_singleton_left, capacity_singleton_left]
  linarith

/-- **The renewal bound**, in product form: `P_y(τ_A < τ_B) * cap({y}, B) ≤ cap({y}, A)`. No
connectivity is assumed, `y` may be any vertex, and `A` may meet `B`. -/
theorem hitBefore_mul_capacity_le (A B : Finset V) (y : V) :
    N.hitBefore A B y * N.capacity {y} B ≤ N.capacity {y} A :=
  hitBefore_mul_capacity_le_of_subset Set.subset_union_right y

/-- **The renewal bound** (Bovier–Eckhoff–Gayrard–Klein, Corollary 2.3 and (2.14)). If `y` can
reach `B`, as on a connected network with `B` nonempty, then
`P_y(τ_A < τ_B) ≤ cap({y}, A) / cap({y}, B)`. -/
theorem hitBefore_le_capacity_div (A : Finset V) {y : V}
    (hy : ∃ b ∈ B, N.graph.Reachable y b) :
    N.hitBefore A B y ≤ N.capacity {y} A / N.capacity {y} B := by
  by_cases hyB : y ∈ B
  · rw [hitBefore_eq_zero_of_mem (mem_coe.2 hyB)]
    exact div_nonneg (capacity_nonneg _ _) (capacity_nonneg _ _)
  · obtain ⟨b, hb, hyb⟩ := hy
    rw [le_div_iff₀ (capacity_pos_of_reachable (disjoint_singleton_left.2 hyB)
      (mem_singleton_self y) hb hyb)]
    exact hitBefore_mul_capacity_le A B y

/-- If `y` can reach `B` and `cap({y}, A) ≤ δ * cap({y}, B)`, the walk from `y ∉ B` enters `A`
before `B` with probability at most `δ`. -/
theorem hitBefore_le_of_capacity_le {y : V} {δ : ℝ} (hyB : y ∉ B)
    (hy : ∃ b ∈ B, N.graph.Reachable y b)
    (h : N.capacity {y} A ≤ δ * N.capacity {y} B) : N.hitBefore A B y ≤ δ := by
  refine (hitBefore_le_capacity_div A hy).trans ?_
  obtain ⟨b, hb, hyb⟩ := hy
  exact (div_le_iff₀ (capacity_pos_of_reachable (disjoint_singleton_left.2 hyB)
    (mem_singleton_self y) hb hyb)).2 h

/-- If `y` can reach `B` and `cap({y}, B) ≤ δ * cap({y}, A)`, the walk from `y ∉ B` enters `A`
before `B` with probability at least `1 - δ`. The set `A` may meet `B`. -/
theorem one_sub_le_hitBefore_of_capacity_le {y : V} {δ : ℝ} (hyB : y ∉ B)
    (hy : ∃ b ∈ B, N.graph.Reachable y b)
    (h : N.capacity {y} B ≤ δ * N.capacity {y} A) : 1 - δ ≤ N.hitBefore A B y := by
  obtain ⟨b, hb, hyb⟩ := hy
  -- The capacity to `B` is positive, so the capacity to `A` does not vanish either.
  have hcap := capacity_pos_of_reachable (disjoint_singleton_left.2 hyB) (mem_singleton_self y)
    hb hyb
  have hcapA : 0 < N.capacity {y} A :=
    (capacity_nonneg _ _).lt_of_ne' fun h0 => by simp [h0] at h; exact h.not_gt hcap
  have hle : N.hitBefore B (A \ B) y ≤ δ :=
    le_of_mul_le_mul_right ((hitBefore_mul_capacity_le_of_subset
      (Set.union_sdiff_self.symm ▸ Set.subset_union_right) y).trans h) hcapA
  -- Entering `A \ B` before `B` is in particular entering `A` before `B`.
  have hmono : N.hitBefore (A \ B) B y ≤ N.hitBefore A B y :=
    hitBefore_mono_left Set.sdiff_subset B y
  linarith [hitBefore_add_hitBefore (N := N) (A := (A \ B : Set V)) (B := (B : Set V)) (x := y)
    Set.disjoint_sdiff_left ⟨b, Or.inr hb, hyb⟩]

/-! ### Dirichlet's principle for sets -/

/-- **Dirichlet's principle for sets.** For disjoint `A` and `B`, the capacity is the least
Dirichlet energy of a potential equal to `1` on `A` and `0` on `B`, and the equilibrium potential
attains it. No connectivity is assumed. -/
theorem isLeast_dirichletEnergy_capacity (hAB : Disjoint A B) :
    IsLeast (N.dirichletEnergy '' {f | (∀ x ∈ A, f x = 1) ∧ ∀ x ∈ B, f x = 0})
      (N.capacity A B) := by
  rw [capacity_eq_dirichletEnergy hAB]
  refine ⟨⟨_, ⟨fun x hx => ?_, fun x hx => ?_⟩, rfl⟩, ?_⟩
  · exact hitBefore_eq_one_of_mem_of_disjoint (disjoint_coe.2 hAB) hx
  · exact hitBefore_eq_zero_of_mem hx
  · rintro _ ⟨f, ⟨hfA, hfB⟩, rfl⟩
    exact N.dirichletEnergy_le_of_harmonicAt
      (fun x hx => harmonicAt_hitBefore_of_notMem_union hx)
      (eqOn_hitBefore (fun x hx _ => hfA x hx) hfB)

/-- **The minimizer in Dirichlet's principle for sets is unique.** On a preconnected network, for
disjoint `A` and `B` with `A ∪ B` nonempty, a potential equal to `1` on `A` and `0` on `B` has
energy `cap(A, B)` exactly when it is the equilibrium potential `P_·(τ_A < τ_B)`. -/
theorem dirichletEnergy_eq_capacity_iff (hN : N.graph.Preconnected) (hAB : Disjoint A B)
    (hne : ((A : Set V) ∪ B).Nonempty) {f : V → ℝ} (hfA : ∀ x ∈ A, f x = 1)
    (hfB : ∀ x ∈ B, f x = 0) :
    N.dirichletEnergy f = N.capacity A B ↔ f = N.hitBefore A B := by
  have hf := eqOn_hitBefore (N := N) (fun x hx _ => hfA x hx) hfB
  rw [capacity_eq_dirichletEnergy hAB, N.dirichletEnergy_eq_add_dirichletEnergy_sub
      (fun x hx => harmonicAt_hitBefore_of_notMem_union hx) hf, add_eq_left,
    N.dirichletEnergy_eq_zero_iff_of_preconnected hN, ← sub_eq_zero (a := f)]
  -- The difference vanishes on the nonempty set `A ∪ B`, so it is constant exactly when it is `0`.
  obtain ⟨b, hb⟩ := hne
  refine ⟨fun h => funext fun x => (h x b).trans ?_, fun h x y => by rw [h]; simp⟩
  simpa [sub_eq_zero] using hf hb

/-- **Monotonicity of the capacity in the first set.** Enlarging `A` within the complement of `B`
does not decrease `cap(A, B)`. -/
theorem capacity_mono_left (hA'B : Disjoint A' B) (hAA' : A ⊆ A') :
    N.capacity A B ≤ N.capacity A' B := by
  obtain ⟨⟨f, ⟨hfA, hfB⟩, hf⟩, -⟩ := isLeast_dirichletEnergy_capacity (N := N) hA'B
  rw [← hf]
  exact (isLeast_dirichletEnergy_capacity (hA'B.mono_left hAA')).2
    ⟨f, ⟨fun x hx => hfA x (hAA' hx), hfB⟩, rfl⟩

/-- **Monotonicity of the capacity in the second set.** Enlarging `B` within the complement of `A`
does not decrease `cap(A, B)`. -/
theorem capacity_mono_right (hAB' : Disjoint A B') (hBB' : B ⊆ B') :
    N.capacity A B ≤ N.capacity A B' := by
  obtain ⟨⟨f, ⟨hfA, hfB⟩, hf⟩, -⟩ := isLeast_dirichletEnergy_capacity (N := N) hAB'
  rw [← hf]
  exact (isLeast_dirichletEnergy_capacity (hAB'.mono_right hBB')).2
    ⟨f, ⟨hfA, fun x hx => hfB x (hBB' hx)⟩, rfl⟩

/-- **Rayleigh's monotonicity law for capacities.** If every conductance of `N'` is at least that
of `N`, then the capacity between disjoint sets is at least as large in `N'` as in `N`. -/
theorem capacity_le_of_cond_le {N N' : ElectricalNetwork V}
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (hAB : Disjoint A B) :
    N.capacity A B ≤ N'.capacity A B := by
  obtain ⟨⟨f, hf, hfE⟩, -⟩ := isLeast_dirichletEnergy_capacity (N := N') hAB
  rw [← hfE]
  exact ((isLeast_dirichletEnergy_capacity hAB).2 ⟨f, hf, rfl⟩).trans
    (dirichletEnergy_le_of_cond_le h f)

/-- **The capacity between two vertices is the effective conductance.** On a preconnected network
with `a ≠ z`, `cap({a}, {z}) = 1 / R(a ↔ z)`. -/
theorem capacity_singleton [DecidableEq V] (hN : N.graph.Preconnected) {a z : V} (ha : a ≠ z) :
    N.capacity {a} {z} = (N.effResistance a z)⁻¹ := by
  have : Nontrivial V := ⟨a, z, ha⟩
  rw [capacity_singleton_left, coe_singleton, escapeProb_eq hN ha, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (N.weight_pos_of_preconnected hN a).ne', one_mul]

/-- **The normalized equilibrium potential between two vertices is the voltage.** On a preconnected
network, `P_x(τ_a < τ_z) / cap({a}, {z})` is the voltage at `x` of a unit current from `a` to `z`.
For `a = z` both sides are `0`. -/
theorem hitBefore_singleton_div_capacity [DecidableEq V] (hN : N.graph.Preconnected) (a z x : V) :
    N.hitBefore {a} {z} x / N.capacity {a} {z} = N.voltage a z x := by
  rcases eq_or_ne a z with rfl | ha
  · simp
  rw [hitBefore_singleton_eq_voltage_div hN, capacity_singleton hN ha, div_inv_eq_mul,
    div_mul_cancel₀ _ (N.effResistance_pos hN ha).ne']

end TauCeti.ElectricalNetwork
