/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Fence
public import TauCeti.Combinatorics.PosetPolytope.Basic
public import TauCeti.RingTheory.PowerSeries.Trigonometric
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Combinatorics.PosetPolytope.Volume

/-!
# The volumes of the polytopes of a fence: the secant-plus-tangent series

The fence `F_n = TauCeti.Fence n`, ordered by `0 < 1 > 2 < 3 > ⋯`, has `E_n` linear extensions,
the Euler zigzag number (`TauCeti.natCard_linExt_fence`). By Stanley's volume formula its order
and chain polytopes both have volume `vol O(F_n) = vol C(F_n) = E_n / n!`, and the generating
function of these volumes is the secant-plus-tangent series: as formal power series,
`∑ vol C(F_n) Xⁿ = sec X + tan X`.

For `F_3 = a < b > c` this gives `vol C(F_3) = E_3 / 3! = 1 / 3`, in agreement with the direct
computation `∫₀¹ (1 - t)² dt`: for a value `t` at `b`, the values at `a` and `c` range over the
square `[0, 1 - t]²`.

## Main results

* `TauCeti.volume_orderPolytope_fence`, `TauCeti.volume_chainPolytope_fence`:
  `vol O(F_n) = vol C(F_n) = E_n / n!`.
* `TauCeti.volume_chainPolytope_fence_three`: `vol C(F_3) = 1 / 3`.
* `TauCeti.mk_measureReal_chainPolytope_fence`: `∑ vol C(F_n) Xⁿ = sec X + tan X`.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Section 4,
  Example 4.3.
-/

public section

open MeasureTheory PowerSeries
open scoped Nat

namespace TauCeti

/-- **The volume of the order polytope of the fence** `F_n` is `E_n / n!`, with `E_n` the Euler
zigzag number. -/
theorem volume_orderPolytope_fence (n : ℕ) :
    volume (orderPolytope (Fence n)) = ENNReal.ofReal (zigzag n / n !) := by
  rw [orderPolytope_eq_Icc_inter_setOf_monotone, volume_Icc_inter_setOf_monotone,
    ← Nat.card_congr LinExt.equivSubtypeMonotone, card_fence, natCard_linExt_fence]

/-- **The volume of the chain polytope of the fence** `F_n` is `E_n / n!`, with `E_n` the Euler
zigzag number. -/
theorem volume_chainPolytope_fence (n : ℕ) :
    volume (chainPolytope (Fence n)) = ENNReal.ofReal (zigzag n / n !) := by
  rw [volume_chainPolytope, volume_orderPolytope_fence]

/-- The chain polytope of the fence `a < b > c` has volume `E_3 / 3! = 1 / 3`. -/
theorem volume_chainPolytope_fence_three : volume (chainPolytope (Fence 3)) = 3⁻¹ := by
  have h : zigzag 3 = 2 := by
    simp [zigzag_succ, Finset.sum_filter, Finset.sum_range_succ]
  rw [volume_chainPolytope_fence, h, show ((2 : ℕ) : ℝ) / 3! = 3⁻¹ by norm_num [Nat.factorial],
    ENNReal.ofReal_inv_of_pos three_pos, ENNReal.ofReal_ofNat]

/-- **The volumes of the chain polytopes of the fences have generating function `sec X + tan X`**:
as formal power series, `∑ vol C(F_n) Xⁿ = sec X + tan X`, with `sec X = (cos X)⁻¹` and
`tan X = sin X sec X`. -/
theorem mk_measureReal_chainPolytope_fence :
    mk (fun n ↦ volume.real (chainPolytope (Fence n))) = (cos ℝ)⁻¹ + sin ℝ * (cos ℝ)⁻¹ := by
  have h : mk (fun n ↦ volume.real (chainPolytope (Fence n))) = egf fun n ↦ (zigzag n : ℝ) := by
    ext n
    rw [coeff_mk, coeff_egf, measureReal_def, volume_chainPolytope_fence,
      ENNReal.toReal_ofReal (by positivity)]
    simp [div_eq_inv_mul]
  rw [← one_add_mul, eq_mul_inv_iff_mul_eq (by simp), h, egf_zigzag_mul_cos]

end TauCeti
