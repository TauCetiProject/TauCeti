/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Energy

/-!
# Rayleigh's monotonicity law and the resistance metric

On a preconnected network the Laplacian of the voltage `v` of a unit current from `a` to `z` is
`δ_a - δ_z` (`TauCeti.ElectricalNetwork.laplacian_mulVec_voltage`), and `v` takes its values
between `v z = 0` and `v a = R(a ↔ z)`. Voltages superpose: the voltages of unit
currents from `x` to `y` and from `y` to `z` add up, up to a constant, to the voltage of a unit
current from `x` to `z`. Evaluated at the terminals, this identity gives the symmetry and the
triangle inequality of effective resistance. Together with `R(a ↔ a) = 0` and
`TauCeti.ElectricalNetwork.effResistance_pos`, they say that effective resistance is a metric on
the vertices of a connected network. Symmetry and the triangle inequality need no connectivity,
since on a disconnected network every effective resistance is `0`.

Combined with the reciprocity of voltages (`TauCeti.ElectricalNetwork.voltage_apply_comm`),
superposition also expresses the voltage at every vertex `x` through three effective resistances,
`v x = (R(a ↔ z) + R(x ↔ z) - R(a ↔ x)) / 2`. This is the form in which voltages enter Tetali's
formula for mean hitting times.

Dirichlet's principle describes the effective conductance `1 / R(a ↔ z)` as a least energy. The
energy of a fixed potential does not decrease when the conductances increase, which gives
**Rayleigh's monotonicity law**.

More generally, Dirichlet's principle compares effective resistances in two networks `N` and `N'`
whose energies are related through a map `ι` from the vertices of `N` to those of `N'`. If `N` is
preconnected and `c E(g ∘ ι) ≤ E'(g)` for every potential `g` on the vertices of `N'`, then
`c R'(ι a ↔ ι z) ≤ R(a ↔ z)`; Rayleigh's law is the case of the identity map and `c = 1`. If `N'`
is preconnected and every potential `f` on the vertices of `N` is `g ∘ ι` for some `g` with
`E'(g) ≤ c E(f)`, then `R(a ↔ z) ≤ c R'(ι a ↔ ι z)`. When `N'` is preconnected and the least
energy in `N'` of a potential `g` with `g ∘ ι = f` is the energy of `f` in `N`, as for the trace
of a network on a set of vertices or for successive approximations of a self-similar set, the two
networks have the same effective resistances.

## Main statements

* `TauCeti.ElectricalNetwork.voltage_add_voltage`: superposition of voltages.
* `TauCeti.ElectricalNetwork.effResistance_comm`: effective resistance is symmetric.
* `TauCeti.ElectricalNetwork.voltage_eq_effResistance`: the voltage at a third vertex through
  three effective resistances.
* `TauCeti.ElectricalNetwork.voltage_sub_voltage_comm`: the four-point reciprocity of voltages.
* `TauCeti.ElectricalNetwork.effResistance_triangle`: the triangle inequality.
* `TauCeti.ElectricalNetwork.effResistance_le_of_cond_le`: **Rayleigh's monotonicity law**.
* `TauCeti.ElectricalNetwork.mul_effResistance_le_of_mul_dirichletEnergy_comp_le` and
  `TauCeti.ElectricalNetwork.effResistance_le_mul_of_exists_dirichletEnergy_le`: comparison of
  effective resistances through energies when `N` is preconnected, and through extensions of
  potentials when `N'` is preconnected.
* `TauCeti.ElectricalNetwork.effResistance_eq_of_isLeast_dirichletEnergy`: equal effective
  resistances when `N'` is preconnected and the least energy in `N'` of an extension of `f` is the
  energy of `f` in `N`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Theorem 9.12 and Exercise 9.8.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.4, Rayleigh's Monotonicity Principle, and Exercises 2.62 and 2.67.
* J. Kigami, *Analysis on fractals*, Cambridge University Press, 2001, Chapter 2, for compatible
  sequences of networks and their effective resistances.
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V)

/-- **Superposition of voltages**: the voltages of unit currents from `x` to `y` and from `y` to
`z` add up to the voltage of a unit current from `x` to `z` plus the constant `v₁ z`, where `v₁`
is the voltage from `x` to `y`. No connectivity is assumed: on a disconnected network every
voltage is `0`. -/
theorem voltage_add_voltage (x y z u : V) :
    N.voltage x y u + N.voltage y z u = N.voltage x z u + N.voltage x y z := by
  by_cases hN : N.graph.Connected
  swap
  · simp [N.voltage_eq_zero_of_not_connected hN]
  set W := N.voltage x y + N.voltage y z - N.voltage x z
  -- The Laplacian of `W` is `(δ_x - δ_y) + (δ_y - δ_z) - (δ_x - δ_z) = 0`, so `W` is constant.
  have hW (v : V) : N.HarmonicAt W v := by
    rw [harmonicAt_iff_laplacian_mulVec_apply_eq_zero, mulVec_sub, mulVec_add,
      N.laplacian_mulVec_voltage hN.preconnected, N.laplacian_mulVec_voltage hN.preconnected,
      N.laplacian_mulVec_voltage hN.preconnected]
    simp
  have h := N.eq_of_eqOn_of_harmonicAt (B := {z}) (f := W) (g := fun _ => W z)
    (fun v hv => by rw [Set.mem_singleton_iff.1 hv]) (fun v _ => hW v)
    (fun v _ => N.harmonicAt_const _ v) fun v => ⟨z, rfl, hN.preconnected v z⟩
  have hu := congrFun h u
  simp only [W, Pi.sub_apply, Pi.add_apply, voltage_apply_right] at hu
  linarith

/-- Effective resistance is symmetric. No connectivity is assumed: on a disconnected network
every effective resistance is `0`. -/
theorem effResistance_comm (a z : V) : N.effResistance a z = N.effResistance z a := by
  simpa [effResistance_def] using (N.voltage_add_voltage a z a z).symm

/-- **The voltage at a third vertex through effective resistances**: the voltage at `x` of the unit
current from `a` to `z` is `(R(a ↔ z) + R(x ↔ z) - R(a ↔ x)) / 2`. No connectivity is assumed: on
a disconnected network both sides are `0`. -/
theorem voltage_eq_effResistance (a z x : V) :
    N.voltage a z x = (N.effResistance a z + N.effResistance x z - N.effResistance a x) / 2 := by
  -- Superposition at `a` of the currents `a → z → x`, and of the currents `x → z → x`.
  have h₁ := N.voltage_add_voltage a z x a
  have h₂ := N.voltage_add_voltage x z x a
  rw [voltage_self, Pi.zero_apply, N.voltage_apply_comm x z a] at h₂
  simp only [effResistance_def]
  linarith

/-- **Reciprocity of voltages**, four-point form: the voltage drop from `x` to `y` of the unit
current from `a` to `b` is the voltage drop from `a` to `b` of the unit current from `x` to `y`.
No connectivity is assumed: on a disconnected network both sides are `0`. -/
theorem voltage_sub_voltage_comm (a b x y : V) :
    N.voltage a b x - N.voltage a b y = N.voltage x y a - N.voltage x y b := by
  rw [N.voltage_eq_effResistance a b x, N.voltage_eq_effResistance a b y,
    N.voltage_eq_effResistance x y a, N.voltage_eq_effResistance x y b,
    N.effResistance_comm x a, N.effResistance_comm b y]
  ring

/-- **The triangle inequality for effective resistance.** No connectivity is assumed: on a
disconnected network every effective resistance is `0`. -/
theorem effResistance_triangle (x y z : V) :
    N.effResistance x z ≤ N.effResistance x y + N.effResistance y z := by
  have h := N.voltage_add_voltage x y z x
  rw [← effResistance_def, ← effResistance_def] at h
  linarith [N.voltage_le_effResistance y z x, N.voltage_nonneg x y z]

section Comparison

variable {N} {W : Type*} [Fintype W] [DecidableEq W] {N' : ElectricalNetwork W} {ι : V → W}
  {c : ℝ}

/-- **Comparison of effective resistances through energies.** Let `ι` send the vertices of `N` to
those of `N'`, and let `c` be a constant such that `c E(g ∘ ι) ≤ E'(g)` for every potential `g` on
the vertices of `N'`, where `E` and `E'` are the Dirichlet energies of `N` and `N'`. If `N` is
preconnected, then `c R'(ι a ↔ ι z) ≤ R(a ↔ z)`. -/
theorem mul_effResistance_le_of_mul_dirichletEnergy_comp_le (hN : N.graph.Preconnected)
    (h : ∀ g : W → ℝ, c * N.dirichletEnergy (g ∘ ι) ≤ N'.dirichletEnergy g) (a z : V) :
    c * N'.effResistance (ι a) (ι z) ≤ N.effResistance a z := by
  have hR := N.effResistance_nonneg a z
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (N'.effResistance_nonneg _ _)).trans hR
  by_cases hN' : N'.graph.Connected
  swap
  · simpa [N'.effResistance_eq_zero_of_not_connected hN'] using hR
  rcases eq_or_ne (ι a) (ι z) with hι | hι
  · simpa [hι] using hR
  have ha : a ≠ z := fun h => hι (congrArg ι h)
  -- The minimizer `g` of the energy for `N'` gives the potential `g ∘ ι`, admissible for `N`.
  obtain ⟨⟨g, ⟨hga, hgz⟩, hgE⟩, -⟩ := N'.isLeast_dirichletEnergy hN'.preconnected hι
  have hle : (N.effResistance a z)⁻¹ ≤ N.dirichletEnergy (g ∘ ι) :=
    (N.isLeast_dirichletEnergy hN ha).2 ⟨g ∘ ι, ⟨hga, hgz⟩, rfl⟩
  have hpos := N.effResistance_pos hN ha
  have hpos' := N'.effResistance_pos hN'.preconnected hι
  have key : c * (N.effResistance a z)⁻¹ ≤ (N'.effResistance (ι a) (ι z))⁻¹ :=
    hgE ▸ (mul_le_mul_of_nonneg_left hle hc.le).trans (h g)
  rw [← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hpos'] at key
  linarith

/-- **Rayleigh's monotonicity law**: raising conductances does not raise effective resistances.
If `N` is preconnected and every conductance of `N'` is at least that of `N`, then
`R'(a ↔ z) ≤ R(a ↔ z)`. In particular, adding an edge or raising the conductance of one edge
does not raise any effective resistance. -/
theorem effResistance_le_of_cond_le {N N' : ElectricalNetwork V} (hN : N.graph.Preconnected)
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (a z : V) :
    N'.effResistance a z ≤ N.effResistance a z := by
  simpa using mul_effResistance_le_of_mul_dirichletEnergy_comp_le (ι := id) (c := 1) hN
    (fun g => by simpa using dirichletEnergy_le_of_cond_le h g) a z

/-- **Comparison of effective resistances through extensions.** Let `ι` send the vertices of `N`
to those of `N'`, and let `c` be a constant such that every potential `f` on the vertices of `N`
is `g ∘ ι` for a potential `g` with `E'(g) ≤ c E(f)`, where `E` and `E'` are the Dirichlet
energies of `N` and `N'`. If `N'` is preconnected, then `R(a ↔ z) ≤ c R'(ι a ↔ ι z)`. -/
theorem effResistance_le_mul_of_exists_dirichletEnergy_le (hN' : N'.graph.Preconnected)
    (h : ∀ f : V → ℝ, ∃ g : W → ℝ, g ∘ ι = f ∧ N'.dirichletEnergy g ≤ c * N.dirichletEnergy f)
    (a z : V) :
    N.effResistance a z ≤ c * N'.effResistance (ι a) (ι z) := by
  classical
  rcases eq_or_ne a z with rfl | ha
  · simp
  -- A potential `f` equal to `1` at `a` and `0` at `z`, of least energy when `N` is connected.
  obtain ⟨f, hfa, hfz, hf⟩ : ∃ f : V → ℝ, f a = 1 ∧ f z = 0 ∧
      N.effResistance a z * N.dirichletEnergy f ≤ 1 := by
    by_cases hN : N.graph.Connected
    · obtain ⟨⟨f, ⟨hfa, hfz⟩, hfE⟩, -⟩ := N.isLeast_dirichletEnergy hN.preconnected ha
      exact ⟨f, hfa, hfz, by rw [hfE, mul_inv_cancel₀ (N.effResistance_pos hN.preconnected ha).ne']⟩
    · exact ⟨fun x => if x = a then 1 else 0, by simp, by simp [ha.symm],
        by simp [N.effResistance_eq_zero_of_not_connected hN]⟩
  obtain ⟨g, rfl, hgE⟩ := h f
  have hι : ι a ≠ ι z := fun h => by
    simp only [Function.comp_apply, h] at hfa hfz
    linarith
  have hle : (N'.effResistance (ι a) (ι z))⁻¹ ≤ N'.dirichletEnergy g :=
    (N'.isLeast_dirichletEnergy hN' hι).2 ⟨g, ⟨hfa, hfz⟩, rfl⟩
  have hpos' := N'.effResistance_pos hN' hι
  have hR := N.effResistance_nonneg a z
  have hE := N.dirichletEnergy_nonneg (g ∘ ι)
  -- `R ≤ R R' E'(g) ≤ c R' (R E(g ∘ ι))`, and `R E(g ∘ ι) ≤ 1`.
  have key : 1 ≤ c * N.dirichletEnergy (g ∘ ι) * N'.effResistance (ι a) (ι z) := by
    rw [← inv_mul_cancel₀ hpos'.ne']
    exact mul_le_mul_of_nonneg_right (hle.trans hgE) hpos'.le
  have hc : 0 ≤ c * N'.effResistance (ι a) (ι z) := by
    by_contra! hc
    nlinarith
  nlinarith

/-- **Effective resistances of a network and of its refinements.** Let `ι` send the vertices of
`N` to those of `N'` so that, for every potential `f` on the vertices of `N`, the least Dirichlet
energy in `N'` of a potential `g` with `g ∘ ι = f` is the energy of `f` in `N`. If `N'` is
preconnected, then `R'(ι a ↔ ι z) = R(a ↔ z)` for all vertices `a` and `z` of `N`. -/
theorem effResistance_eq_of_isLeast_dirichletEnergy (hN' : N'.graph.Preconnected)
    (h : ∀ f : V → ℝ, IsLeast (N'.dirichletEnergy '' {g | g ∘ ι = f}) (N.dirichletEnergy f))
    (a z : V) :
    N'.effResistance (ι a) (ι z) = N.effResistance a z := by
  -- A potential of zero energy in `N` extends to one of zero energy in `N'`, which is constant.
  have hN : N.graph.Preconnected := N.preconnected_iff_forall_dirichletEnergy_eq_zero.2
    fun f hf x y => by
      obtain ⟨g, rfl, hg⟩ := (h f).1
      exact (N'.dirichletEnergy_eq_zero_iff_of_preconnected hN').1 (hg.trans hf) (ι x) (ι y)
  refine le_antisymm ?_ ?_
  · simpa using mul_effResistance_le_of_mul_dirichletEnergy_comp_le (c := 1) hN
      (fun g => by simpa using (h (g ∘ ι)).2 ⟨g, rfl, rfl⟩) a z
  · simpa using effResistance_le_mul_of_exists_dirichletEnergy_le (c := 1) hN'
      (fun f => by
        obtain ⟨g, hg, hgE⟩ := (h f).1
        exact ⟨g, hg, by simp [hgE]⟩) a z

end Comparison

end TauCeti.ElectricalNetwork
