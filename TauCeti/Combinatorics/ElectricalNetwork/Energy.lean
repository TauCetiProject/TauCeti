/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Combinatorics.WeightedGraph.Cut
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The Dirichlet energy and Dirichlet's principle

The Dirichlet energy of a potential `f` on a network with conductances `c` is
`E(f) = ½ ∑ x, ∑ y, c x y * (f x - f y) ^ 2`, the energy dissipated by the currents that `f`
drives through the edges. Each edge appears twice in the double sum, which the factor `½`
compensates, and a loop contributes nothing. The energy is the quadratic form of the Laplacian,
`E(f) = f ⬝ᵥ L f`, by Green's identity.

A potential `u` harmonic away from a set `B` of vertices is orthogonal, for this quadratic form, to
every potential vanishing on `B`. So the energy of a potential `f` that agrees with `u` on `B`
splits as `E(f) = E(u) + E(f - u)`, and the harmonic extension of boundary values minimizes the
energy among all potentials with those boundary values. No connectivity is needed for this.

On a preconnected network and for `a ≠ z`, the harmonic potential equal to `1` at `a` and `0` at
`z` is `v / R(a ↔ z)`, where `v` is the voltage of a unit current from `a` to `z`, and its energy is
`1 / R(a ↔ z)`. This is **Dirichlet's principle**: the effective conductance `1 / R(a ↔ z)` is the
least energy of a potential equal to `1` at `a` and `0` at `z`, and `v / R(a ↔ z)` is the only
potential attaining it. It is the variational description of effective resistance from which
monotonicity in the conductances follows.

Rescaling a potential `f` with `f a ≠ f z` to the values `1` and `0` turns Dirichlet's principle
into the resistance estimate `(f a - f z) ^ 2 ≤ R(a ↔ z) * E(f)`. For a potential `d` vanishing on
a set `B` and at `z`, Green's identity bounds `E(d)` by the maximum of `|d|` times the total
current `∑ y ∉ B, |(L d) y|`; applied at a vertex where `|d|` is largest, the two estimates bound
`d` by the effective resistances to `z` times that total current. These are the a priori estimates
behind the convergence of discrete Dirichlet problems on graphs approximating a fractal.

## Main definitions

* `TauCeti.ElectricalNetwork.dirichletEnergy`: the Dirichlet energy
  `½ ∑ x, ∑ y, c x y * (f x - f y) ^ 2` of a potential.

## Main results

* `TauCeti.ElectricalNetwork.dotProduct_laplacian_mulVec`: Green's identity for the Laplacian of
  a network, and `TauCeti.ElectricalNetwork.dirichletEnergy_eq_dotProduct`: the energy is the
  quadratic form of the Laplacian.
* `TauCeti.ElectricalNetwork.dirichletEnergy_indicator`: the energy of the indicator of a set of
  vertices is the weight `TauCeti.WeightedGraph.cutWeight` of its cut.
* `TauCeti.ElectricalNetwork.posSemidef_laplacian`: the Laplacian is positive semidefinite.
* `TauCeti.ElectricalNetwork.posDef_groundedLaplacian_iff`: the grounded Laplacian is positive
  definite exactly when the network is connected.
* `TauCeti.ElectricalNetwork.dirichletEnergy_eq_zero_iff`: a potential has zero energy exactly
  when it is constant along every edge, and
  `TauCeti.ElectricalNetwork.apply_eq_of_dirichletEnergy_eq_zero`: it is then constant on every
  connected component.
* `TauCeti.ElectricalNetwork.dirichletEnergy_le_of_cond_le`: the energy of a potential does not
  decrease when the conductances increase.
* `TauCeti.ElectricalNetwork.reachable_of_forall_dirichletEnergy_eq_zero`: if the potentials of
  zero energy for `N` have zero energy for `N'`, then reachability in `N'` implies reachability in
  `N`.
* `TauCeti.ElectricalNetwork.preconnected_iff_forall_dirichletEnergy_eq_zero`: a network is
  preconnected exactly when its potentials of zero energy are constant.
* `TauCeti.ElectricalNetwork.dirichletEnergy_eq_add_dirichletEnergy_sub` and
  `TauCeti.ElectricalNetwork.dirichletEnergy_le_of_harmonicAt`: the energy of a potential splits
  over a harmonic potential with the same boundary values, which therefore has least energy.
* `TauCeti.ElectricalNetwork.dirichletEnergy_voltage`: the energy of the unit-current voltage is
  the effective resistance.
* `TauCeti.ElectricalNetwork.isLeast_dirichletEnergy`: **Dirichlet's principle**, the least energy
  of a potential equal to `1` at `a` and `0` at `z` is `1 / R(a ↔ z)`.
* `TauCeti.ElectricalNetwork.dirichletEnergy_eq_inv_effResistance_iff`: the minimizer is unique.
* `TauCeti.ElectricalNetwork.sq_sub_le_effResistance_mul_dirichletEnergy`: the resistance
  estimate `(f a - f z) ^ 2 ≤ R(a ↔ z) * E(f)`.
* `TauCeti.ElectricalNetwork.abs_le_mul_sum_abs_laplacian_mulVec` and
  `TauCeti.ElectricalNetwork.dirichletEnergy_le_mul_sq_sum_abs_laplacian_mulVec`: a potential
  vanishing on a set `B` and at `z` is bounded, in maximum norm and in energy, by the currents it
  sends out of the vertices outside `B` and the effective resistances to `z`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Exercise 9.9 (a).
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.4 and Exercise 2.13.
* J. Kigami, *Analysis on fractals*, Cambridge University Press, 2001, §2.3, for the resistance
  estimate.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  p. 1203, for the resistance estimate and its use on the Sierpiński gasket.
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] (N : ElectricalNetwork V) {f u : V → ℝ} {a z : V}

/-! ### The Dirichlet energy -/

/-- The Dirichlet energy `½ ∑ x, ∑ y, c x y * (f x - f y) ^ 2` of a potential `f`: the energy
dissipated by the currents `f` drives through the edges. Each edge appears twice in the double sum
and a loop contributes nothing. -/
noncomputable def dirichletEnergy (f : V → ℝ) : ℝ :=
  (∑ x, ∑ y, N.cond x y * (f x - f y) ^ 2) / 2

/-- The defining formula of the Dirichlet energy. -/
theorem dirichletEnergy_def (f : V → ℝ) :
    N.dirichletEnergy f = (∑ x, ∑ y, N.cond x y * (f x - f y) ^ 2) / 2 := (rfl)

/-- The Dirichlet energy is continuous in the potential. -/
theorem continuous_dirichletEnergy : Continuous N.dirichletEnergy := by
  simp only [funext N.dirichletEnergy_def]
  fun_prop

/-- The Dirichlet energy is nonnegative. -/
theorem dirichletEnergy_nonneg (f : V → ℝ) : 0 ≤ N.dirichletEnergy f :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (N.nonneg x y) (sq_nonneg _)) zero_le_two

/-- A constant potential has zero energy. -/
@[simp]
theorem dirichletEnergy_const (c : ℝ) : N.dirichletEnergy (fun _ => c) = 0 := by
  simp [dirichletEnergy_def]

/-- The zero potential has zero energy. -/
@[simp]
theorem dirichletEnergy_zero : N.dirichletEnergy 0 = 0 :=
  N.dirichletEnergy_const 0

/-- The energy is quadratic: scaling a potential by `c` scales its energy by `c ^ 2`. -/
@[simp]
theorem dirichletEnergy_smul (c : ℝ) (f : V → ℝ) :
    N.dirichletEnergy (c • f) = c ^ 2 * N.dirichletEnergy f := by
  simp only [dirichletEnergy_def, Pi.smul_apply, smul_eq_mul, mul_sum, ← mul_div_assoc]
  exact congrArg (· / 2) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)

/-- The energy sees only differences of a potential: adding a constant does not change it. -/
@[simp]
theorem dirichletEnergy_add_const (f : V → ℝ) (c : ℝ) :
    N.dirichletEnergy (fun x => f x + c) = N.dirichletEnergy f := by
  simp [dirichletEnergy_def]

/-- The energy of a fixed potential does not decrease when the conductances increase. -/
theorem dirichletEnergy_le_of_cond_le {N N' : ElectricalNetwork V}
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (f : V → ℝ) :
    N.dirichletEnergy f ≤ N'.dirichletEnergy f := by
  simp only [dirichletEnergy_def]
  gcongr with x _ y _
  exact h x y

/-- A potential has zero energy exactly when it takes the same value at the two ends of every
edge. -/
theorem dirichletEnergy_eq_zero_iff :
    N.dirichletEnergy f = 0 ↔ ∀ x y, N.graph.Adj x y → f x = f y := by
  have hterm (x y : V) : 0 ≤ N.cond x y * (f x - f y) ^ 2 := mul_nonneg (N.nonneg x y) (sq_nonneg _)
  simp only [dirichletEnergy_def, div_eq_zero_iff, two_ne_zero, or_false,
    sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => hterm x y,
    sum_eq_zero_iff_of_nonneg fun y _ => hterm _ y, mem_univ, true_implies, mul_eq_zero,
    pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  refine ⟨fun h x y hxy => (h x y).resolve_left (N.cond_pos_of_adj hxy).ne', fun h x y => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · exact .inr rfl
  rcases (N.nonneg x y).eq_or_lt with hc | hc
  · exact .inl hc.symm
  · exact .inr (h x y (N.graph_adj.2 ⟨hxy, hc⟩))

variable {N} in
/-- A potential of zero energy takes the same value at any two vertices joined by a walk in the
graph of the network. -/
theorem apply_eq_of_dirichletEnergy_eq_zero (hf : N.dirichletEnergy f = 0) {x y : V}
    (hxy : N.graph.Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (N.dirichletEnergy_eq_zero_iff.1 hf _ _ hadj).trans ih

/-- On a preconnected network, a potential has zero energy exactly when it is constant. -/
theorem dirichletEnergy_eq_zero_iff_of_preconnected (hN : N.graph.Preconnected) :
    N.dirichletEnergy f = 0 ↔ ∀ x y, f x = f y :=
  ⟨fun h x y => apply_eq_of_dirichletEnergy_eq_zero h (hN x y),
    fun h => N.dirichletEnergy_eq_zero_iff.2 fun x y _ => h x y⟩

open scoped Classical in
/-- The indicator of the vertices that are joined to `x` by a walk has zero energy. -/
@[simp]
theorem dirichletEnergy_indicator_reachable (x : V) :
    N.dirichletEnergy (fun y => if N.graph.Reachable x y then 1 else 0) = 0 :=
  N.dirichletEnergy_eq_zero_iff.2 fun y z hyz => by
    have hiff : N.graph.Reachable x y ↔ N.graph.Reachable x z :=
      ⟨fun h => h.trans hyz.reachable, fun h => h.trans hyz.symm.reachable⟩
    simp only [hiff]

/-- If every potential of zero energy in `N` has zero energy in `N'`, then two vertices joined by
a walk in the graph of `N'` are joined by a walk in the graph of `N`. -/
theorem reachable_of_forall_dirichletEnergy_eq_zero {N' : ElectricalNetwork V}
    (h : ∀ f, N.dirichletEnergy f = 0 → N'.dirichletEnergy f = 0) {x y : V}
    (hxy : N'.graph.Reachable x y) : N.graph.Reachable x y := by
  classical
  -- The indicator of the vertices reachable from `u` in `N` has zero energy in `N`, hence in
  -- `N'`, so it takes the value `1` at every neighbour of `u` in `N'`.
  have hadj (u w : V) (huw : N'.graph.Adj u w) : N.graph.Reachable u w := by
    set g : V → ℝ := fun v => if N.graph.Reachable u v then 1 else 0
    have hg := h g (N.dirichletEnergy_indicator_reachable u)
    have hguw := N'.dirichletEnergy_eq_zero_iff.1 hg u w huw
    by_contra hr
    simp [g, hr] at hguw
  exact SimpleGraph.Reachable.of_forall_adj_reachable (fun u w huw => hadj u w huw) hxy

/-- A network is preconnected exactly when its potentials of zero energy are constant. -/
theorem preconnected_iff_forall_dirichletEnergy_eq_zero :
    N.graph.Preconnected ↔ ∀ f, N.dirichletEnergy f = 0 → ∀ x y, f x = f y := by
  classical
  refine ⟨fun hN f => (N.dirichletEnergy_eq_zero_iff_of_preconnected hN).1, fun h x y => ?_⟩
  -- Every potential of zero energy has zero energy on the complete graph with unit conductances.
  refine N.reachable_of_forall_dirichletEnergy_eq_zero (N' := (⊤ : SimpleGraph V).unitNetwork)
    (fun f hf => (dirichletEnergy_eq_zero_iff _).2 fun x y _ => h f hf x y) ?_
  rw [SimpleGraph.graph_unitNetwork]
  exact SimpleGraph.preconnected_top x y

/-! ### The energy as the quadratic form of the Laplacian -/

section Laplacian

variable [DecidableEq V]

/-- **Green's identity**: the Laplacian pairing of two potentials is half the conductance-weighted
sum of the products of their differences. -/
theorem dotProduct_laplacian_mulVec (f g : V → ℝ) :
    f ⬝ᵥ (N.laplacian *ᵥ g) = (∑ x, ∑ y, N.cond x y * (f x - f y) * (g x - g y)) / 2 := by
  rw [laplacian_def, WeightedGraph.dotProduct_laplacian_mulVec (IsSymm.ext fun x y => by
    simp [N.symm x y])]
  simp

/-- The Dirichlet energy is the quadratic form of the Laplacian. -/
theorem dirichletEnergy_eq_dotProduct (f : V → ℝ) :
    N.dirichletEnergy f = f ⬝ᵥ (N.laplacian *ᵥ f) := by
  simp only [dotProduct_laplacian_mulVec, dirichletEnergy_def, sq, mul_assoc]

/-- The Dirichlet energy of the indicator of a set `S` of vertices is the weight
`∑ x ∈ S, ∑ y ∉ S, c x y` of the cut between `S` and its complement. -/
theorem dirichletEnergy_indicator (S : Finset V) :
    N.dirichletEnergy (fun x => if x ∈ S then 1 else 0) =
      WeightedGraph.cutWeight (of N.cond) S := by
  rw [dirichletEnergy_eq_dotProduct, laplacian_def,
    ← WeightedGraph.cutWeight_eq_dotProduct_laplacian_mulVec]

/-- The Laplacian of a network is positive semidefinite by nonnegativity of its Dirichlet energy. -/
theorem posSemidef_laplacian : N.laplacian.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr N.isSymm_laplacian, fun f => ?_⟩
  rw [star_trivial, ← N.dirichletEnergy_eq_dotProduct]
  exact N.dirichletEnergy_nonneg f

/-- The grounded Laplacian at any vertex is positive semidefinite, as a principal submatrix of the
positive semidefinite Laplacian. -/
theorem posSemidef_groundedLaplacian (z : V) : (N.groundedLaplacian z).PosSemidef :=
  N.groundedLaplacian_def z ▸ N.posSemidef_laplacian.submatrix _

/-- The grounded Laplacian at a vertex is positive definite exactly when the network is
connected. -/
theorem posDef_groundedLaplacian_iff (z : V) :
    (N.groundedLaplacian z).PosDef ↔ N.graph.Connected := by
  rw [(N.posSemidef_groundedLaplacian z).posDef_iff_isUnit, isUnit_iff_isUnit_det,
    isUnit_det_groundedLaplacian_iff]

/-- On a preconnected network the grounded Laplacian at any vertex is positive definite. -/
theorem posDef_groundedLaplacian (hN : N.graph.Preconnected) (z : V) :
    (N.groundedLaplacian z).PosDef :=
  (N.posDef_groundedLaplacian_iff z).2 { preconnected := hN, nonempty := ⟨z⟩ }

/-- The energy of a sum of two potentials: the cross term is twice their Laplacian pairing. -/
theorem dirichletEnergy_add (f g : V → ℝ) :
    N.dirichletEnergy (f + g) =
      N.dirichletEnergy f + N.dirichletEnergy g + 2 * (g ⬝ᵥ (N.laplacian *ᵥ f)) := by
  have hterm (x y : V) : N.cond x y * (f x + g x - (f y + g y)) ^ 2 =
      N.cond x y * (f x - f y) ^ 2 + N.cond x y * (g x - g y) ^ 2 +
        2 * (N.cond x y * (g x - g y) * (f x - f y)) := by ring
  simp only [dotProduct_laplacian_mulVec, dirichletEnergy_def, Pi.add_apply, hterm,
    sum_add_distrib, ← mul_sum]
  ring

/-- The energy of a potential `d` vanishing on a finite set `B` is at most a bound `M` for `|d|`
outside `B` times the total current `∑ y ∉ B, |(L d) y|` it sends out of the vertices outside
`B`. -/
theorem dirichletEnergy_le_mul_sum_abs_laplacian_mulVec {B : Finset V} {d : V → ℝ}
    (hd : ∀ y ∈ B, d y = 0) {M : ℝ} (hM : ∀ y ∉ B, |d y| ≤ M) :
    N.dirichletEnergy d ≤ M * ∑ y ∈ Bᶜ, |(N.laplacian *ᵥ d) y| := by
  -- In `E(d) = ∑ y, d y * (L d) y` the terms at the vertices of `B` vanish.
  rw [dirichletEnergy_eq_dotProduct, dotProduct, ← sum_compl_add_sum B,
    sum_eq_zero (s := B) fun y hy => by simp [hd y hy], add_zero, mul_sum]
  refine sum_le_sum fun y hy => ?_
  calc d y * (N.laplacian *ᵥ d) y ≤ |d y| * |(N.laplacian *ᵥ d) y| := by
        rw [← abs_mul]
        exact le_abs_self _
    _ ≤ M * |(N.laplacian *ᵥ d) y| :=
      mul_le_mul_of_nonneg_right (hM y (mem_compl.1 hy)) (abs_nonneg _)

end Laplacian

/-! ### Harmonic potentials minimize the energy -/

/-- **Pythagoras for the Dirichlet energy**: if `u` is harmonic at every vertex outside `B` and `f`
agrees with `u` on `B`, then the energy of `f` is the energy of `u` plus the energy of `f - u`. No
connectivity is assumed. -/
theorem dirichletEnergy_eq_add_dirichletEnergy_sub {B : Set V} (hu : ∀ x ∉ B, N.HarmonicAt u x)
    (hf : Set.EqOn f u B) :
    N.dirichletEnergy f = N.dirichletEnergy u + N.dirichletEnergy (f - u) := by
  classical
  -- The cross term `∑ x, (f - u) x * (L u) x` vanishes: `f - u` vanishes on `B` and `L u`
  -- vanishes off `B`.
  have hcross : (f - u) ⬝ᵥ (N.laplacian *ᵥ u) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ B
    · simp [hf hx]
    · simp [(N.harmonicAt_iff_laplacian_mulVec_apply_eq_zero.1 (hu x hx))]
  simpa [hcross] using N.dirichletEnergy_add u (f - u)

/-- **Dirichlet's principle**, general form: a potential harmonic at every vertex outside `B` has
the least energy among the potentials with the same values on `B`. No connectivity is assumed. -/
theorem dirichletEnergy_le_of_harmonicAt {B : Set V} (hu : ∀ x ∉ B, N.HarmonicAt u x)
    (hf : Set.EqOn f u B) : N.dirichletEnergy u ≤ N.dirichletEnergy f := by
  rw [N.dirichletEnergy_eq_add_dirichletEnergy_sub hu hf]
  exact le_add_of_nonneg_right (N.dirichletEnergy_nonneg _)

/-! ### Dirichlet's principle for effective resistance -/

section Voltage

variable [DecidableEq V]

/-- The energy of the voltage of a unit current from `a` to `z` is the effective resistance
`R(a ↔ z)`. This holds on every network, through the junk values `0` of both sides when `a = z`
or the network is disconnected. -/
@[simp]
theorem dirichletEnergy_voltage (a z : V) :
    N.dirichletEnergy (N.voltage a z) = N.effResistance a z := by
  by_cases hN : N.graph.Connected
  swap
  · simp [N.voltage_eq_zero_of_not_connected hN, N.effResistance_eq_zero_of_not_connected hN]
  rcases eq_or_ne a z with rfl | ha
  · simp
  -- In `v ⬝ᵥ L v`, only the term at `a` survives: `v z = 0`, and `L v` is `1` at `a` and `0` at
  -- the other vertices different from `z`.
  rw [dirichletEnergy_eq_dotProduct, dotProduct, sum_eq_single a, effResistance_def,
    N.laplacian_mulVec_voltage_apply hN.preconnected ha]
  · simp
  · intro x _ hxa
    rcases eq_or_ne x z with rfl | hxz
    · simp
    · simp [N.laplacian_mulVec_voltage_apply hN.preconnected hxz, hxa]
  · simp

/-- The potential `v / R(a ↔ z)`, for the voltage `v` of a unit current from `a` to `z`, has energy
`1 / R(a ↔ z)`. This holds on every network, through junk values when `R(a ↔ z) = 0`. -/
theorem dirichletEnergy_inv_effResistance_smul_voltage (a z : V) :
    N.dirichletEnergy ((N.effResistance a z)⁻¹ • N.voltage a z) = (N.effResistance a z)⁻¹ := by
  rw [dirichletEnergy_smul, dirichletEnergy_voltage, sq]
  simpa using mul_self_mul_inv (N.effResistance a z)⁻¹

/-- On a preconnected network and for `a ≠ z`, a potential equal to `1` at `a` and `0` at `z`
agrees on `{a, z}` with the harmonic potential `v / R(a ↔ z)`. -/
private theorem eqOn_inv_effResistance_smul_voltage (hN : N.graph.Preconnected) (ha : a ≠ z)
    (hfa : f a = 1) (hfz : f z = 0) :
    Set.EqOn f ((N.effResistance a z)⁻¹ • N.voltage a z) {a, z} := by
  rintro x (rfl | rfl)
  · simp [hfa, ← effResistance_def, (N.effResistance_pos hN ha).ne']
  · simp [hfz]

/-- **Dirichlet's principle**: on a preconnected network and for `a ≠ z`, the least Dirichlet
energy of a potential equal to `1` at `a` and `0` at `z` is the effective conductance
`1 / R(a ↔ z)`. -/
theorem isLeast_dirichletEnergy (hN : N.graph.Preconnected) (ha : a ≠ z) :
    IsLeast (N.dirichletEnergy '' {f | f a = 1 ∧ f z = 0}) (N.effResistance a z)⁻¹ := by
  have hu (x : V) (hx : x ∉ ({a, z} : Set V)) :=
    (N.harmonicAt_voltage hx).const_smul (N.effResistance a z)⁻¹
  refine ⟨⟨_, ?_, N.dirichletEnergy_inv_effResistance_smul_voltage a z⟩, ?_⟩
  · simp [← effResistance_def, (N.effResistance_pos hN ha).ne']
  · rintro _ ⟨f, ⟨hfa, hfz⟩, rfl⟩
    rw [← N.dirichletEnergy_inv_effResistance_smul_voltage a z]
    exact N.dirichletEnergy_le_of_harmonicAt hu
      (N.eqOn_inv_effResistance_smul_voltage hN ha hfa hfz)

/-- The minimizer in Dirichlet's principle is unique: on a preconnected network and for `a ≠ z`,
a potential equal to `1` at `a` and `0` at `z` has energy `1 / R(a ↔ z)` exactly when it is
`v / R(a ↔ z)`, for the voltage `v` of a unit current from `a` to `z`. -/
theorem dirichletEnergy_eq_inv_effResistance_iff (hN : N.graph.Preconnected) (ha : a ≠ z)
    (hfa : f a = 1) (hfz : f z = 0) :
    N.dirichletEnergy f = (N.effResistance a z)⁻¹ ↔
      f = (N.effResistance a z)⁻¹ • N.voltage a z := by
  set u := (N.effResistance a z)⁻¹ • N.voltage a z
  have hf := N.eqOn_inv_effResistance_smul_voltage hN ha hfa hfz
  rw [N.dirichletEnergy_eq_add_dirichletEnergy_sub
      (fun x hx => (N.harmonicAt_voltage hx).const_smul _) hf,
    N.dirichletEnergy_inv_effResistance_smul_voltage, add_eq_left,
    N.dirichletEnergy_eq_zero_iff_of_preconnected hN, ← sub_eq_zero (a := f)]
  -- The difference `f - u` vanishes at `a`, so it is constant exactly when it vanishes.
  refine ⟨fun h => funext fun x => (h x a).trans ?_, fun h x y => by rw [h]; simp⟩
  simpa [sub_eq_zero] using hf (Set.mem_insert a {z})

/-! ### Resistance estimates -/

/-- **The resistance estimate**: on a preconnected network, the values of a potential `f` at two
vertices differ by at most the square root of their effective resistance times the energy of `f`,
`(f a - f z) ^ 2 ≤ R(a ↔ z) * E(f)`. The voltage of a unit current from `a` to `z` attains
equality, by `TauCeti.ElectricalNetwork.dirichletEnergy_voltage`. -/
theorem sq_sub_le_effResistance_mul_dirichletEnergy (hN : N.graph.Preconnected) (f : V → ℝ)
    (a z : V) : (f a - f z) ^ 2 ≤ N.effResistance a z * N.dirichletEnergy f := by
  rcases eq_or_ne (f a) (f z) with h | h
  · rw [h, sub_self, sq, zero_mul]
    exact mul_nonneg (N.effResistance_nonneg a z) (N.dirichletEnergy_nonneg f)
  have ha : a ≠ z := fun haz => h (congrArg f haz)
  have hd : f a - f z ≠ 0 := sub_ne_zero.2 h
  have hR := N.effResistance_pos hN ha
  -- The potential `(f - f z) / (f a - f z)` is `1` at `a` and `0` at `z`, and has energy
  -- `E(f) / (f a - f z) ^ 2`, which is at least `1 / R(a ↔ z)` by Dirichlet's principle.
  have hle := (N.isLeast_dirichletEnergy hN ha).2
    ⟨(f a - f z)⁻¹ • fun x => f x + -f z, ⟨by simp [← sub_eq_add_neg, hd], by simp⟩, rfl⟩
  rw [dirichletEnergy_smul, dirichletEnergy_add_const, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at hle
  exact (inv_mul_le_iff₀ hR).1 hle

/-- **A maximum-norm estimate for potentials vanishing on a set.** On a preconnected network, let
`d` vanish on a finite set `B` and at a vertex `z`, and let every vertex outside `B` have effective
resistance at most `ρ` to `z`. Then `|d x| ≤ ρ * ∑ y ∉ B, |(L d) y|` at every vertex `x`: a
potential sending small currents out of the vertices outside `B` is small. -/
theorem abs_le_mul_sum_abs_laplacian_mulVec (hN : N.graph.Preconnected) {B : Finset V}
    {d : V → ℝ} (hd : ∀ y ∈ B, d y = 0) (hz : d z = 0) {ρ : ℝ}
    (hρ : ∀ y ∉ B, N.effResistance y z ≤ ρ) (x : V) :
    |d x| ≤ ρ * ∑ y ∈ Bᶜ, |(N.laplacian *ᵥ d) y| := by
  have : Nonempty V := ⟨z⟩
  -- Bound `|d|` at a vertex `x₀` where it is largest. If `d x₀ ≠ 0` then `x₀ ∉ B`, and
  -- `|d x₀| ^ 2 ≤ R(x₀ ↔ z) * E(d) ≤ ρ * |d x₀| * ∑ y ∉ B, |(L d) y|`.
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun y => |d y|
  refine (hx₀ x).trans ?_
  rcases (abs_nonneg (d x₀)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_sum]
    exact sum_nonneg fun y hy => mul_nonneg
      ((N.effResistance_nonneg y z).trans (hρ y (mem_compl.1 hy))) (abs_nonneg _)
  have hx₀B : x₀ ∉ B := fun hx₀B => hpos.ne' (by rw [hd x₀ hx₀B, abs_zero])
  have key : |d x₀| * |d x₀| ≤ |d x₀| * (ρ * ∑ y ∈ Bᶜ, |(N.laplacian *ᵥ d) y|) := by
    calc |d x₀| * |d x₀| = (d x₀ - d z) ^ 2 := by rw [hz, sub_zero, ← sq, sq_abs]
      _ ≤ N.effResistance x₀ z * N.dirichletEnergy d :=
        N.sq_sub_le_effResistance_mul_dirichletEnergy hN d x₀ z
      _ ≤ ρ * (|d x₀| * ∑ y ∈ Bᶜ, |(N.laplacian *ᵥ d) y|) :=
        mul_le_mul (hρ x₀ hx₀B)
          (N.dirichletEnergy_le_mul_sum_abs_laplacian_mulVec hd fun y _ => hx₀ y)
          (N.dirichletEnergy_nonneg d) ((N.effResistance_nonneg x₀ z).trans (hρ x₀ hx₀B))
      _ = |d x₀| * (ρ * ∑ y ∈ Bᶜ, |(N.laplacian *ᵥ d) y|) := by ring
  exact le_of_mul_le_mul_left key hpos

/-- **An energy estimate for potentials vanishing on a set.** On a preconnected network, let `d`
vanish on a finite set `B` and at a vertex `z`, and let every vertex outside `B` have effective
resistance at most `ρ` to `z`. Then `E(d) ≤ ρ * (∑ y ∉ B, |(L d) y|) ^ 2`. -/
theorem dirichletEnergy_le_mul_sq_sum_abs_laplacian_mulVec (hN : N.graph.Preconnected)
    {B : Finset V} {d : V → ℝ} (hd : ∀ y ∈ B, d y = 0) (hz : d z = 0) {ρ : ℝ}
    (hρ : ∀ y ∉ B, N.effResistance y z ≤ ρ) :
    N.dirichletEnergy d ≤ ρ * (∑ y ∈ Bᶜ, |(N.laplacian *ᵥ d) y|) ^ 2 := by
  calc N.dirichletEnergy d
      ≤ (ρ * ∑ y ∈ Bᶜ, |(N.laplacian *ᵥ d) y|) * ∑ y ∈ Bᶜ, |(N.laplacian *ᵥ d) y| :=
        N.dirichletEnergy_le_mul_sum_abs_laplacian_mulVec hd
          fun y _ => N.abs_le_mul_sum_abs_laplacian_mulVec hN hd hz hρ y
    _ = ρ * (∑ y ∈ Bᶜ, |(N.laplacian *ᵥ d) y|) ^ 2 := by ring

end Voltage

end TauCeti.ElectricalNetwork
