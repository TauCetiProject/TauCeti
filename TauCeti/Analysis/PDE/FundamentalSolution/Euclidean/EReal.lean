/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The extended-real fundamental solution of `-Δ` on `ℝⁿ`

This file defines the fundamental solution `Φ = TauCeti.fundamentalSolution n` of `-Δ` on
`EuclideanSpace ℝ (Fin n)` as an `EReal`-valued function in every dimension: it is `⊤` at the
origin, the Newtonian kernel `TauCeti.newtonianKernel n` elsewhere for `n ≠ 2`, and
`-(2π)⁻¹ log ‖x‖` elsewhere for `n = 2`. This is the form of `Φ` used in potential theory, for
harmonic minorants, Green functions and Newtonian potentials.

## Main definitions

* `TauCeti.fundamentalSolution n`: the fundamental solution of `-Δ`, valued in `EReal`.
* `TauCeti.fundamentalSolutionKernel n`: the real kernel `Φ` agrees with off the origin.

## Main statements

* `TauCeti.fundamentalSolution_zero`: `Φ(0) = ⊤`.
* `TauCeti.fundamentalSolution_of_ne_zero`, `TauCeti.fundamentalSolution_two_of_ne_zero`: the
  values away from the origin.
* `TauCeti.fundamentalSolution_eq_coe_fundamentalSolutionKernel`: away from the origin `Φ` is
  its real kernel.
* `TauCeti.fundamentalSolution_nonneg`: for `n ≥ 3`, `Φ` is nonnegative.
* `TauCeti.antitoneOn_neg_inv_two_pi_mul_log`: the planar kernel `-(2π)⁻¹ log r` decreases in
  the radius `r > 0`.
* `TauCeti.exists_coe_le_fundamentalSolution_of_isBounded`: in every dimension, `Φ` has a real
  lower bound on each bounded set. This is what makes bounded open sets Greenian, the constant
  being a harmonic minorant.
* `TauCeti.continuous_fundamentalSolution`: for `n ≥ 2`, `Φ` is continuous into `EReal`, since it
  tends to `⊤ = Φ(0)` at the origin. In dimension one the value `⊤` at the origin is not even
  lower semicontinuous, the Newtonian kernel `-|x| / 2` being bounded near `0`.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Section 3.1.
-/

public section

noncomputable section

namespace TauCeti

variable {n : ℕ}

/-- The fundamental solution of `-Δ` on `ℝⁿ`: `⊤` at the origin, `newtonianKernel n` elsewhere
for `n ≠ 2`, and `-(2π)⁻¹ log ‖x‖` elsewhere for `n = 2`. -/
def fundamentalSolution (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  if x = 0 then ⊤
  else if n = 2 then ((-(2 * Real.pi)⁻¹ * Real.log ‖x‖ : ℝ) : EReal)
  else (newtonianKernel n x : EReal)

/-- Unfolding `TauCeti.fundamentalSolution`. -/
theorem fundamentalSolution_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    fundamentalSolution n x =
      if x = 0 then ⊤
      else if n = 2 then ((-(2 * Real.pi)⁻¹ * Real.log ‖x‖ : ℝ) : EReal)
      else (newtonianKernel n x : EReal) :=
  (rfl)

/-- The fundamental solution is `⊤` at the origin. -/
@[simp]
theorem fundamentalSolution_zero (n : ℕ) : fundamentalSolution n 0 = ⊤ := by
  simp [fundamentalSolution_def]

/-- Away from the origin and outside dimension two, the fundamental solution is the Newtonian
kernel. -/
theorem fundamentalSolution_of_ne_zero (hn : n ≠ 2) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    fundamentalSolution n x = newtonianKernel n x := by
  simp [fundamentalSolution_def, hx, hn]

/-- For `n ≥ 3` the fundamental solution is nonnegative: it is `⊤` at the origin and the positive
Newtonian kernel elsewhere. -/
theorem fundamentalSolution_nonneg (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fundamentalSolution n x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [fundamentalSolution_of_ne_zero (by omega) hx, EReal.coe_nonneg]
    exact newtonianKernel_nonneg n hn x

/-- Away from the origin in the plane, the fundamental solution is `-(2π)⁻¹ log ‖x‖`. -/
theorem fundamentalSolution_two_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    fundamentalSolution 2 x = ((-(2 * Real.pi)⁻¹ * Real.log ‖x‖ : ℝ) : EReal) := by
  simp [fundamentalSolution_def, hx]

/-- The real kernel of the fundamental solution: `-(2π)⁻¹ log ‖x‖` for `n = 2` and
`newtonianKernel n x` otherwise. It agrees with `TauCeti.fundamentalSolution n` away from the
origin (`TauCeti.fundamentalSolution_eq_coe_fundamentalSolutionKernel`), where `Φ` takes the value
`⊤` instead. -/
def fundamentalSolutionKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if n = 2 then -(2 * Real.pi)⁻¹ * Real.log ‖x‖ else newtonianKernel n x

/-- Unfolding `TauCeti.fundamentalSolutionKernel`. -/
theorem fundamentalSolutionKernel_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    fundamentalSolutionKernel n x =
      if n = 2 then -(2 * Real.pi)⁻¹ * Real.log ‖x‖ else newtonianKernel n x :=
  (rfl)

/-- Outside the plane, the real kernel of the fundamental solution is the Newtonian kernel. -/
theorem fundamentalSolutionKernel_of_ne_two (hn : n ≠ 2) :
    fundamentalSolutionKernel n = newtonianKernel n := by
  ext x
  simp [fundamentalSolutionKernel_def, hn]

/-- Away from the origin, the fundamental solution is its real kernel. -/
theorem fundamentalSolution_eq_coe_fundamentalSolutionKernel {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : fundamentalSolution n x = fundamentalSolutionKernel n x := by
  rw [fundamentalSolution_def, fundamentalSolutionKernel]
  split_ifs <;> first | rfl | contradiction

/-- The kernel `y ↦ k(x - y)` is symmetric in `x` and `y`. -/
theorem fundamentalSolutionKernel_sub_comm (n : ℕ) (x a : EuclideanSpace ℝ (Fin n)) :
    fundamentalSolutionKernel n (x - a) = fundamentalSolutionKernel n (a - x) := by
  rw [fundamentalSolutionKernel, fundamentalSolutionKernel, norm_sub_rev,
    newtonianKernel_sub_comm n x a]

/-- The planar kernel `r ↦ -(2π)⁻¹ log r` is antitone on `(0, ∞)`. -/
theorem antitoneOn_neg_inv_two_pi_mul_log :
    AntitoneOn (fun r : ℝ ↦ -(2 * Real.pi)⁻¹ * Real.log r) (Set.Ioi 0) :=
  fun _ hr _ _ hrs ↦ mul_le_mul_of_nonpos_left (Real.log_le_log hr hrs)
    (neg_nonpos.2 (by positivity))

/-- **The fundamental solution is bounded below on bounded sets**, in every dimension: on a bounded
set `s` there is a real `c` with `c ≤ Φ(v)` for all `v ∈ s`. -/
theorem exists_coe_le_fundamentalSolution_of_isBounded {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : Bornology.IsBounded s) : ∃ c : ℝ, ∀ v ∈ s, (c : EReal) ≤ fundamentalSolution n v := by
  -- For `n ≥ 3` the kernel is positive, for `n = 2` it decreases in `‖v‖`, and for `n ≤ 1` its
  -- normalizing constant is nonpositive while `‖v‖ ^ (2 - n)` is bounded on `s`.
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  have hvR : ∀ v ∈ s, ‖v‖ ≤ R := fun v hv ↦ mem_closedBall_zero_iff.1 (hR hv)
  rcases eq_or_ne n 2 with rfl | hn
  · -- In the plane, `-(2π)⁻¹ log ‖v‖ ≥ -(2π)⁻¹ log R` once `0 < ‖v‖ ≤ R`.
    refine ⟨-(2 * Real.pi)⁻¹ * Real.log R, fun v hv ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rw [fundamentalSolution_two_of_ne_zero hv0, EReal.coe_le_coe_iff]
    have hv0' : 0 < ‖v‖ := norm_pos_iff.2 hv0
    exact antitoneOn_neg_inv_two_pi_mul_log hv0' (hv0'.trans_le (hvR v hv)) (hvR v hv)
  -- Outside dimension two, `Φ(v) = k ‖v‖ ^ (2 - n)` off the origin.
  set k : ℝ := ((n : ℝ) * ((n : ℝ) - 2) *
    MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  refine ⟨min 0 (k * R ^ (2 - (n : ℝ))), fun v hv ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rw [fundamentalSolution_of_ne_zero hn hv0, EReal.coe_le_coe_iff]
  rcases le_or_gt 3 n with h3 | h3
  · exact (min_le_left _ _).trans (newtonianKernel_pos n h3 hv0).le
  -- For `n ≤ 1` the constant `k` is nonpositive and the exponent `2 - n` is positive.
  have hn_nat : n ≤ 1 := by omega
  have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast hn_nat
  have hk : k ≤ 0 := inv_nonpos.2 (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)) MeasureTheory.measureReal_nonneg)
  rw [newtonianKernel_def]
  exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow (norm_nonneg v) (hvR v hv) (by linarith)) hk)

open Filter Topology in
/-- **The fundamental solution is continuous** as an `EReal`-valued function for `n ≥ 2`: it is a
continuous real function off the origin and tends to `⊤ = Φ(0)` there. -/
theorem continuous_fundamentalSolution (hn : 2 ≤ n) : Continuous (fundamentalSolution n) := by
  -- Off the origin `Φ` is its real kernel, continuous there and tending to `+∞` at the origin.
  have hkc : ∀ v, v ≠ 0 → ContinuousAt (fundamentalSolutionKernel n) v := fun v hv ↦ by
    unfold fundamentalSolutionKernel
    split_ifs
    · exact (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hv)).const_mul _
    · exact (contDiffAt_newtonianKernel n hv).continuousAt
  have hk0 : Tendsto (fundamentalSolutionKernel n) (𝓝[≠] 0) atTop := by
    unfold fundamentalSolutionKernel
    split_ifs
    · exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot_of_neg
        (neg_neg_of_pos (by positivity))
    · exact tendsto_newtonianKernel_nhdsNE_zero_atTop n (by omega)
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, fundamentalSolution_zero, EReal.tendsto_nhds_top_iff_real]
    intro c
    have hev := eventually_nhdsWithin_iff.1 (hk0.eventually (eventually_gt_atTop c))
    filter_upwards [hev] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · rw [fundamentalSolution_eq_coe_fundamentalSolutionKernel hw0, EReal.coe_lt_coe_iff]
      exact hw hw0
  · refine (continuous_coe_real_ereal.continuousAt.comp (hkc v hv)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact (fundamentalSolution_eq_coe_fundamentalSolutionKernel hw).symm

end TauCeti
