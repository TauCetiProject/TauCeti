/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.Combinatorics.Enumerative.Zigzag
public import TauCeti.Combinatorics.PosetPolytope.Basic
public import TauCeti.Order.Fence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Combinatorics.Enumerative.LinearExtension.Fence
import TauCeti.Combinatorics.PosetPolytope.Volume
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.RingTheory.PowerSeries.Trigonometric

/-!
# The order and chain polytopes of a fence

The nonempty chains of the fence `x₀ < x₁ > x₂ < ⋯` with `n` elements are the single elements and
the pairs of neighbours, so its chain polytope consists of the functions `g ≥ 0` with
`g x₀ + g x₁ ≤ 1, g x₁ + g x₂ ≤ 1, …` (and `g x₀ ≤ 1`, which matters only for `n = 1`). The linear
extensions of the fence are the reverse alternating permutations, and by André's theorem there are
`E_n` of them, where `E_n` is the Euler zigzag number. Hence the order polytope and the chain
polytope both have volume `E_n / n!`, and

`∑_(n ≥ 0) vol (chainPolytope (Fence n)) zⁿ = sec z + tan z`.

In coordinates, `E_n / n!` is the volume of the set of `x ∈ [0, 1]ⁿ` in which any two consecutive
coordinates have sum at most `1`.

## Main results

* `TauCeti.Fence.mem_chainPolytope_iff`: the inequalities of the chain polytope of a fence.
* `TauCeti.Fence.volume_orderPolytope`, `TauCeti.Fence.volume_chainPolytope`: the two polytopes of
  the fence with `n` elements have volume `E_n / n!`.
* `TauCeti.Fence.volume_chainPolytope_three`: the chain polytope of `a < b > c` has volume `1 / 3`.
* `TauCeti.Fence.volume_setOf_add_le_one`: the volume of the set of points of the cube `[0, 1]ⁿ` in
  which consecutive coordinates have sum at most `1`.
* `TauCeti.Fence.mk_volume_real_chainPolytope`: the generating function of the volumes of the chain
  polytopes of the fences is `sec z + tan z`.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Example 4.3.
-/

public section

open MeasureTheory
open scoped Nat

namespace TauCeti

namespace Fence

variable {n : ℕ}

/-- **The chain polytope of a fence** is cut out of the unit cube by the inequalities
`g xᵢ + g xᵢ₊₁ ≤ 1` for neighbouring elements. -/
theorem mem_chainPolytope_iff {g : Fence n → ℝ} :
    g ∈ chainPolytope (Fence n) ↔ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∀ i (h : i + 1 < n), g ⟨⟨i, by omega⟩⟩ + g ⟨⟨i + 1, h⟩⟩ ≤ 1 := by
  rw [mem_chainPolytope]
  refine ⟨fun ⟨h₀, h₁⟩ ↦ ⟨fun x ↦ ⟨h₀ x, by simpa using h₁ {x} (by simp)⟩, fun i h ↦ ?_⟩,
    fun ⟨h₀, h₁⟩ ↦ ⟨fun x ↦ (h₀ x).1, fun s hs ↦ ?_⟩⟩
  · have hc : IsChain (· ≤ ·)
        (({⟨⟨i, by omega⟩⟩, ⟨⟨i + 1, h⟩⟩} : Finset (Fence n)) : Set (Fence n)) := by
      intro x hx y hy hxy
      refine symmGen_le_iff.2 ?_
      simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      grind
    simpa using h₁ _ hc
  · -- A chain is empty, a single element or a pair of neighbours.
    have h2 := hs.card_le_two_of_fence
    interval_cases hcard : s.card
    · simp [Finset.card_eq_zero.1 hcard]
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard
      simpa using (h₀ x).2
    · obtain ⟨⟨⟨a, ha⟩⟩, ⟨⟨b, hb⟩⟩, hne, rfl⟩ := Finset.card_eq_two.1 hcard
      rw [Finset.sum_pair hne]
      obtain h | rfl | rfl := symmGen_le_iff.1 (hs (by simp) (by simp) hne)
      · exact absurd h hne
      · exact h₁ a hb
      · rw [add_comm]
        exact h₁ b ha

/-- **The volume of the order polytope of a fence**: the order polytope of the fence with `n`
elements has volume `E_n / n!`, where `E_n` is the Euler zigzag number. -/
theorem volume_orderPolytope (n : ℕ) :
    volume (orderPolytope (Fence n)) = ENNReal.ofReal (zigzag n / n !) := by
  rw [orderPolytope_eq_Icc_inter_setOf_monotone, volume_Icc_inter_setOf_monotone, card_eq,
    ← Nat.card_congr (LinExt.equivMonotone (Fence n) n), natCard_linExt]

/-- **The volume of the chain polytope of a fence** (Stanley): the chain polytope of the fence with
`n` elements has volume `E_n / n!`, where `E_n` is the Euler zigzag number. -/
theorem volume_chainPolytope (n : ℕ) :
    volume (chainPolytope (Fence n)) = ENNReal.ofReal (zigzag n / n !) := by
  rw [TauCeti.volume_chainPolytope, volume_orderPolytope]

/-- The chain polytope of the fence `a < b > c` has volume `E₃ / 3! = 1 / 3`. -/
theorem volume_chainPolytope_three : volume (chainPolytope (Fence 3)) = 3⁻¹ := by
  have h : zigzag 3 = 2 := by
    simp [zigzag_succ, Finset.sum_filter, Finset.sum_range_succ]
  rw [volume_chainPolytope, h, show ((2 : ℕ) : ℝ) / 3! = 3⁻¹ by norm_num [Nat.factorial],
    ENNReal.ofReal_inv_of_pos three_pos, ENNReal.ofReal_ofNat]

/-- The set of points of the unit cube `[0, 1]ⁿ` in which any two consecutive coordinates have sum
at most `1` has volume `E_n / n!`, where `E_n` is the Euler zigzag number. -/
theorem volume_setOf_add_le_one (n : ℕ) :
    volume {x : Fin n → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ i (h : i + 1 < n), x ⟨i, by omega⟩ + x ⟨i + 1, h⟩ ≤ 1} =
      ENNReal.ofReal (zigzag n / n !) := by
  -- Relabel the coordinates along the bijection of the fence with `Fin n`.
  have hmp : MeasurePreserving (MeasurableEquiv.arrowCongr' equivFin.symm.symm (.refl ℝ))
      (volume : Measure (Fence n → ℝ)) (volume : Measure (Fin n → ℝ)) :=
    volume_preserving_arrowCongr' _ (.refl ℝ) (.id volume)
  rw [← volume_chainPolytope, ← hmp.measure_preimage_equiv,
    MeasurableEquiv.coe_arrowCongr'_symm_refl]
  congr 1
  ext g
  simp [mem_chainPolytope_iff, equivFin.forall_congr_left]

/-- **The generating function of the volumes of the chain polytopes of the fences** (Stanley) is
`∑_(n ≥ 0) vol (chainPolytope (Fence n)) zⁿ = sec z + tan z`, as a formal power series. -/
theorem mk_volume_real_chainPolytope :
    PowerSeries.mk (fun n ↦ volume.real (chainPolytope (Fence n))) =
      (PowerSeries.cos ℝ)⁻¹ + PowerSeries.sin ℝ * (PowerSeries.cos ℝ)⁻¹ := by
  have hegf : PowerSeries.mk (fun n ↦ volume.real (chainPolytope (Fence n))) =
      egf fun n ↦ (zigzag n : ℝ) := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_egf, Measure.real, volume_chainPolytope,
      ENNReal.toReal_ofReal (by positivity)]
    simp [div_eq_inv_mul]
  rw [hegf, ← one_add_mul, PowerSeries.eq_mul_inv_iff_mul_eq (by simp), egf_zigzag_mul_cos]

/-! ### Example -/

/-- For the fence `a < b > c` the volume of the chain polytope is `E₃ / 3! = 1 / 3`. It is also the
integral over the value `t` at `b` of the area `(1 - t)²` of the square of the possible values at
`a` and `c`. -/
example : volume.real (chainPolytope (Fence 3)) = 1 / 3 ∧
    ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
  constructor
  · simp [Measure.real, volume_chainPolytope_three]
  · rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 2) 1]
    norm_num [integral_pow]

end Fence

end TauCeti
