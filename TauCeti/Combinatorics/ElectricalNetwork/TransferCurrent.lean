/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Flow
import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric

/-!
# The transfer-current matrix

The transfer current `Y(e, f)` between two ordered pairs `e` and `f` of vertices is the unit
current from `e.1` to `e.2`, evaluated across `f` from `f.1` to `f.2`. It is
`c(f) (v_e(f.1) - v_e(f.2))`, where `v_e` is the voltage of the unit current from `e.1` to `e.2`.

By the four-point reciprocity of voltages, also `Y(e, f) = c(f) (v_f(e.1) - v_f(e.2))`. Green's
identity and the Poisson equation `L v_f = δ_{f.1} - δ_{f.2}` then give the projection identity
`½ ∑_{x, y} Y(e, (x, y)) Y((x, y), f) = Y(e, f)`, where the sum runs over all ordered pairs. In
the basis of the edges, `Y` is the matrix of the orthogonal projection onto the star space.

## Main definitions

* `TauCeti.ElectricalNetwork.transferCurrent`: the transfer current `Y(e, f)`.

## Main statements

* `TauCeti.ElectricalNetwork.transferCurrent_self`: `Y(e, e) = c(e) R(e.1 ↔ e.2)`.
* `TauCeti.ElectricalNetwork.cond_mul_transferCurrent_comm`: the reciprocity law
  `c(e) Y(e, f) = c(f) Y(f, e)`.
* `TauCeti.ElectricalNetwork.sum_transferCurrent_mul_transferCurrent`: the projection identity.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016;
  corrected and updated paperback edition, author's version of 19 August 2026,
  `rdlyons.pages.iu.edu/prbtree/book.pdf`: §2.4, (2.11)-(2.12), pp. 34-35.
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V)

/-- The transfer current `Y(e, f)`: the unit current from `e.1` to `e.2`, evaluated across `f`
from `f.1` to `f.2`. -/
noncomputable def transferCurrent (e f : V × V) : ℝ :=
  N.current e.1 e.2 f.1 f.2

/-- The transfer current is the unit current from `e.1` to `e.2` across `f`. -/
theorem transferCurrent_def (e f : V × V) :
    N.transferCurrent e f = N.current e.1 e.2 f.1 f.2 := (rfl)

/-- Ohm's law for the transfer current: `Y(e, f) = c(f) (v_e(f.1) - v_e(f.2))`. -/
theorem transferCurrent_apply (e f : V × V) :
    N.transferCurrent e f =
      N.cond f.1 f.2 * (N.voltage e.1 e.2 f.1 - N.voltage e.1 e.2 f.2) :=
  N.current_apply e.1 e.2 f.1 f.2

/-- The transfer current through the voltage of `f`: `Y(e, f) = c(f) (v_f(e.1) - v_f(e.2))`. -/
theorem transferCurrent_eq_cond_mul_voltage_sub (e f : V × V) :
    N.transferCurrent e f =
      N.cond f.1 f.2 * (N.voltage f.1 f.2 e.1 - N.voltage f.1 f.2 e.2) := by
  rw [transferCurrent_apply, N.voltage_sub_voltage_comm]

/-- A loop `e` drives no transfer current. -/
@[simp]
theorem transferCurrent_self_left (a : V) (f : V × V) : N.transferCurrent (a, a) f = 0 := by
  simp [transferCurrent_def]

/-- No transfer current flows across a loop `f`. -/
@[simp]
theorem transferCurrent_self_right (e : V × V) (x : V) : N.transferCurrent e (x, x) = 0 := by
  simp [transferCurrent_apply]

/-- No transfer current flows across a pair `f` of zero conductance. -/
theorem transferCurrent_eq_zero_of_cond_eq_zero {f : V × V} (hf : N.cond f.1 f.2 = 0)
    (e : V × V) : N.transferCurrent e f = 0 := by
  simp [transferCurrent_apply, hf]

/-- On a disconnected network every transfer current is `0`. -/
theorem transferCurrent_eq_zero_of_not_connected (hN : ¬N.graph.Connected) (e f : V × V) :
    N.transferCurrent e f = 0 := by
  simp [transferCurrent_def, N.current_eq_zero_of_not_connected hN]

/-- Reversing `f` changes the sign of the transfer current. -/
theorem transferCurrent_swap_right (e f : V × V) :
    N.transferCurrent e f.swap = -N.transferCurrent e f := by
  rw [transferCurrent_apply, transferCurrent_apply, Prod.fst_swap, Prod.snd_swap, N.symm f.2 f.1]
  ring

/-- Reversing `e` changes the sign of the transfer current. -/
theorem transferCurrent_swap_left (e f : V × V) :
    N.transferCurrent e.swap f = -N.transferCurrent e f := by
  rw [transferCurrent_eq_cond_mul_voltage_sub, transferCurrent_eq_cond_mul_voltage_sub,
    Prod.fst_swap, Prod.snd_swap]
  ring

/-- The transfer current of a pair across itself: `Y(e, e) = c(e) R(e.1 ↔ e.2)`. -/
theorem transferCurrent_self (e : V × V) :
    N.transferCurrent e e = N.cond e.1 e.2 * N.effResistance e.1 e.2 := by
  rw [transferCurrent_apply, voltage_apply_right, sub_zero, effResistance_def]

/-- **The reciprocity law**: `c(e) Y(e, f) = c(f) Y(f, e)`. -/
theorem cond_mul_transferCurrent_comm (e f : V × V) :
    N.cond e.1 e.2 * N.transferCurrent e f = N.cond f.1 f.2 * N.transferCurrent f e := by
  rw [transferCurrent_apply, transferCurrent_eq_cond_mul_voltage_sub N f e]
  ring

/-- The sum of the projection identity as a Laplacian pairing:
`½ ∑_{x, y} Y(e, (x, y)) Y((x, y), f) = c(f) (v_e ⬝ᵥ L v_f)`. No connectivity is assumed. -/
theorem sum_transferCurrent_mul_transferCurrent_eq_dotProduct (e f : V × V) :
    (1 / 2 : ℝ) * ∑ x, ∑ y, N.transferCurrent e (x, y) * N.transferCurrent (x, y) f =
      N.cond f.1 f.2 * (N.voltage e.1 e.2 ⬝ᵥ (N.laplacian *ᵥ N.voltage f.1 f.2)) := by
  have h (x y : V) : N.transferCurrent e (x, y) * N.transferCurrent (x, y) f =
      N.cond f.1 f.2 * (N.cond x y * (N.voltage e.1 e.2 x - N.voltage e.1 e.2 y) *
        (N.voltage f.1 f.2 x - N.voltage f.1 f.2 y)) := by
    simp only [transferCurrent_apply N e (x, y), transferCurrent_eq_cond_mul_voltage_sub N (x, y) f]
    ring
  simp only [h, ← mul_sum, dotProduct_laplacian_mulVec]
  ring

/-- **The projection identity**: on every network, for ordered pairs `e` and `f`,
`½ ∑_{x, y} Y(e, (x, y)) Y((x, y), f) = Y(e, f)`, where the sum runs over all ordered pairs, so
that every edge is counted twice. No connectivity is assumed: on a disconnected network every
transfer current is `0`. -/
theorem sum_transferCurrent_mul_transferCurrent (e f : V × V) :
    (1 / 2 : ℝ) * ∑ x, ∑ y, transferCurrent N e (x, y) * transferCurrent N (x, y) f =
      transferCurrent N e f := by
  by_cases hN : N.graph.Connected
  · rw [sum_transferCurrent_mul_transferCurrent_eq_dotProduct,
      N.laplacian_mulVec_voltage hN.preconnected, transferCurrent_apply]
    simp only [dotProduct_sub, dotProduct_single, mul_one]
  · simp [transferCurrent_eq_zero_of_not_connected N hN]

end TauCeti.ElectricalNetwork
