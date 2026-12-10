/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.GraphStep.Local
import TauCeti.Analysis.Sobolev.Local.FirstOrder.LogRpow
import TauCeti.Analysis.Sobolev.Local.W1p
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.Wkp.IteratedGraph

/-!
# `H¹` of the plane is not an algebra

For `s > d / 2`, `d` the dimension of `E`, the real functions in the Sobolev space `H^s(E)` are
closed under pointwise multiplication (`TemperedDistribution.mul_mem_realSobolevFunctions`), because
they are bounded. This file shows that the endpoint `s = d / 2` is excluded: in the plane, `d = 2`,
some real function `f ∈ H¹` has `f ^ 2 ∉ H¹`
(`TemperedDistribution.exists_mul_self_notMem_realSobolevFunctions_one`).

The example is `f(x) = χ(x) (log (2 / ‖x‖)) ^ (1/4)` for a bump function `χ` equal to `1` near the
origin. By `TauCeti.memW1pLoc_and_not_memW1pLoc_sq_log_div_norm_rpow`, near the origin the power
`(log (2 / ‖x‖)) ^ (1/4)` lies in the local class `W^{1,2}`, while its square
`(log (2 / ‖x‖)) ^ (1/2)` does not: the radial profile of the squared gradient of the square is
`(4 r log (2 / r))⁻¹`, which is not integrable at `0`. Cut off by `χ`, the first is the value of
an element of `W^{1,2}(E)`, hence of `H¹(E)` by Calderón's identification
(`TauCeti.Wkp.value_mem_realSobolevFunctions`); conversely an `H¹` function is locally in
`W^{1,2}` (`TemperedDistribution.exists_wkp_value_ae_eq_of_mem_realSobolevFunctions`), which
`f ^ 2` is not near the origin.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, second edition, Theorem 4.39 (the algebra
  property for `kp > n`).
* L. C. Evans, *Partial Differential Equations*, second edition, §5.6.3 (unbounded functions in the
  borderline Sobolev class `W^{1,n}`).
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace TauCeti

namespace TemperedDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension two, for `(α - 1) 2 < -1`, the power `(log (2 / ‖x‖)) ^ α` cut off by a bump
function supported in `ball 0 2` is a real `H¹` function: it is the value of an element of
`W^{1,2}(E)`. -/
private theorem mul_log_div_norm_rpow_mem_realSobolevFunctions (hE : finrank ℝ E = 2) {α : ℝ}
    (hα : (α - 1) * finrank ℝ E < -1) (χ : ContDiffBump (0 : E)) (hχ : χ.rOut < 2) :
    (fun x ↦ χ x * Real.log (2 / ‖x‖) ^ α) ∈ realSobolevFunctions E 1 2 := by
  set u : E → ℝ := fun x ↦ Real.log (2 / ‖x‖) ^ α
  set R := (χ.rOut + 2) / 2
  have hR : χ.rOut < R := by simp only [R]; linarith
  have hR2 : R < 2 := by simp only [R]; linarith
  have hcast : ((finrank ℝ E : ℕ) : ENNReal) = 2 := by
    rw [hE]
    rfl
  -- `u ∈ W^{1,2}_loc(ball 0 2)`, so on `ball 0 R` it is the value of an element of `W^{1,2}`.
  have hu : MemW1pLoc 2 ⟨ball (0 : E) 2, isOpen_ball⟩ u volume := by
    simpa only [hcast] using memW1pLoc_log_div_norm_rpow (μ := volume) hE.ge two_pos hα
  obtain ⟨D, hD, -⟩ := hu.exists_hasWeakFDerivOn
  have hcl : closure (ball (0 : E) R) = closedBall 0 R :=
    closure_ball _ (χ.rOut_pos.trans hR).ne'
  obtain ⟨v, hv, -⟩ := hu.exists_w1p hD (W := ⟨ball (0 : E) R, isOpen_ball⟩)
    (by simpa only [Opens.coe_mk, hcl] using isCompact_closedBall (0 : E) R)
    (by simpa only [Opens.coe_mk, hcl] using closedBall_subset_ball hR2)
  -- Cut off by `χ`, it is the value of an element of `W^{1,2}(E)`.
  have hts : tsupport χ ⊆ ball (0 : E) R := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball hR
  obtain ⟨w, hw, -⟩ := W1p.exists_top_value_gradient_ae_eq_mul_sub_const ENNReal.ofNat_ne_top v
    χ.contDiff χ.hasCompactSupport hts 0
  have hwf : (W1p.value w : E → ℝ) =ᵐ[volume] fun x ↦ χ x * u x := by
    filter_upwards [hw, (ae_restrict_iff' measurableSet_ball).1 hv] with x h₁ h₂
    rw [h₁, sub_zero]
    by_cases hx : x ∈ ball (0 : E) R
    · rw [h₂ hx]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h), zero_mul, zero_mul]
  -- By Calderón's identification, `W^{1,2}` values are `H¹` functions.
  have h := Wkp.value_mem_realSobolevFunctions (p := 2) (by norm_num) ENNReal.ofNat_ne_top
    (k := 1) w
  have e : Wkp.value 1 w = W1p.value w := Wkp.value_one w
  rw [Nat.cast_one, e] at h
  exact mem_realSobolevFunctions_of_ae_eq h hwf

/-- **`H¹` of the plane is not an algebra.** In dimension two the real functions in the Sobolev
space `H^s` are closed under multiplication for `s > 1`
(`TemperedDistribution.mul_mem_realSobolevFunctions`), but not for `s = 1`: some real `f ∈ H¹`
has `f ^ 2 ∉ H¹`. One example is `f(x) = χ(x) (log (2 / ‖x‖)) ^ (1/4)` for a bump function `χ`
equal to `1` near the origin. -/
theorem exists_mul_self_notMem_realSobolevFunctions_one (hE : finrank ℝ E = 2) :
    ∃ f ∈ realSobolevFunctions E 1 2, f * f ∉ realSobolevFunctions E 1 2 := by
  have hα : ((1 / 4 : ℝ) - 1) * finrank ℝ E < -1 := by
    rw [hE]
    norm_num
  have hα' : -1 ≤ (2 * (1 / 4 : ℝ) - 1) * finrank ℝ E := by
    rw [hE]
    norm_num
  -- A bump function equal to `1` on `closedBall 0 (1/2)` and supported in `closedBall 0 1`.
  let χ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set f : E → ℝ := fun x ↦ χ x * Real.log (2 / ‖x‖) ^ (1 / 4 : ℝ)
  refine ⟨f, mul_log_div_norm_rpow_mem_realSobolevFunctions hE hα χ (by norm_num [χ]),
    fun hff ↦ ?_⟩
  -- If `f ^ 2` were in `H¹`, it would be in `W^{1,2}_loc`, and so would its restriction to
  -- `ball 0 (1/2)`, the square of `(log (2 / ‖x‖)) ^ (1/4)`.
  obtain ⟨w, hw⟩ := exists_wkp_value_ae_eq_of_mem_realSobolevFunctions (p := 2) (by norm_num)
    ENNReal.ofNat_ne_top (k := 1) (by norm_num) hff
  have hloc : MemW1pLoc 2 ⊤ (f * f) volume :=
    (memWkp_iff_exists_wkp_value_ae_eq.2 ⟨w, by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hw⟩).memW1pLoc le_rfl
  have hcast : ((finrank ℝ E : ℕ) : ENNReal) = 2 := by
    rw [hE]
    rfl
  refine (memW1pLoc_and_not_memW1pLoc_sq_log_div_norm_rpow (μ := volume) hE.ge two_pos hα hα'
    (Ω := ⟨ball (0 : E) (1 / 2), isOpen_ball⟩) (mem_ball_self (by norm_num))
    (ball_subset_ball (by norm_num))).2 ?_
  rw [hcast]
  refine (hloc.mono le_top).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simp only [f, Pi.mul_apply, χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul, sq]

end TemperedDistribution
