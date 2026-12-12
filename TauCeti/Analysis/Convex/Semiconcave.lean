/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Semiconcave functions

For a convex set `s` in a real inner product space and a constant `C ≥ 0`, a function `u` is
*semiconcave on `s` with constant `C`* when `x ↦ u x - C / 2 * ‖x‖ ^ 2` is concave on `s`. By
Mathlib's `strongConcaveOn_iff_convex` this is `StrongConcaveOn s (-C) u`, strong concavity with
the nonpositive modulus `-C`, and this file works with that predicate: the modulus of Mathlib's
`StrongConcaveOn` is an arbitrary real number. Semiconcavity is the one-sided regularity that
Hamilton–Jacobi equations with convex Hamiltonians propagate: the Hopf–Lax value is semiconcave
in space, and semiconcavity singles out the right solution among the Lipschitz functions solving
the equation almost everywhere. Algebraic closure properties (sums, nonnegative multiples, pointwise
infima) and the second-order criterion for twice differentiable functions are in
`TauCeti.Analysis.Convex.Strong`.

The classical definition of semiconcavity is the second-difference inequality
`u (x + z) - 2 * u x + u (x - z) ≤ C * ‖z‖ ^ 2`. It follows from semiconcavity on any convex set,
and conversely implies it for a lower semicontinuous function, by Jensen's theorem on
midpoint-concave functions.

## Main results

* `StrongConcaveOn.map_add_sub_two_mul_add_map_sub_le`: the second-difference inequality of a
  function that is strongly concave with a signed modulus.
* `TauCeti.strongConcaveOn_iff_map_add_sub_two_mul_add_map_sub_le`: for a lower semicontinuous
  function on a convex set, the second-difference inequality characterizes semiconcavity.
* `TauCeti.strongConcaveOn_univ_norm_sub_sq`: `x ↦ ‖x - a‖ ^ 2` is semiconcave with constant `2`.
* `TauCeti.strongConcaveOn_univ_infDist_sq`: the squared distance to a nonempty set is semiconcave
  with constant `2`.
* `TauCeti.not_strongConcaveOn_norm`: the norm is semiconcave on no neighbourhood of the origin.
* `TauCeti.strongConcaveOn_univ_norm_sq_iff`: `‖x‖ ^ 2` is semiconcave with constant `C` exactly
  when `2 ≤ C`.
* `TauCeti.strongConcaveOn_univ_min_neg_add_sq` and `TauCeti.not_differentiableAt_min_neg_add_sq`:
  on `ℝ`, `min x (-x) + x ^ 2` is semiconcave with constant `2` and not differentiable at `0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  §3.3.3, for the second-difference definition.
* P. Cannarsa, C. Sinestrari, *Semiconcave Functions, Hamilton–Jacobi Equations, and Optimal
  Control*, Birkhäuser, 2004, Chapters 1 and 2.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {m : ℝ} {f : E → ℝ}

/-- **The second-difference inequality.** If `f` is strongly concave on `s` with the signed
modulus `m`, then `f (x + z) - 2 * f x + f (x - z) ≤ -m * ‖z‖ ^ 2` whenever `x ± z ∈ s`. For
`m = -C` this is the classical form of semiconcavity with constant `C`. -/
theorem _root_.StrongConcaveOn.map_add_sub_two_mul_add_map_sub_le (hf : StrongConcaveOn s m f)
    {x z : E} (h₁ : x + z ∈ s) (h₂ : x - z ∈ s) :
    f (x + z) - 2 * f x + f (x - z) ≤ -m * ‖z‖ ^ 2 := by
  have h := hf.2 h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hx : (1 / 2 : ℝ) • (x + z) + (1 / 2 : ℝ) • (x - z) = x := by module
  have hz : x + z - (x - z) = (2 : ℝ) • z := by module
  rw [hx, hz, norm_smul, Real.norm_two, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- **The norm is semiconcave on no neighbourhood of the origin**: for every set `s` containing a
neighbourhood of `0` and every modulus `m`, the norm is not strongly concave on `s` with modulus
`m`. Its second difference `2 * ‖z‖` at the origin is not `O(‖z‖ ^ 2)`. -/
theorem not_strongConcaveOn_norm [Nontrivial E] (hs : s ∈ 𝓝 (0 : E)) (m : ℝ) :
    ¬ StrongConcaveOn s m (‖·‖) := by
  intro hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  set r := min (ε / 2) (1 / (|m| + 1))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨z, hz⟩ := exists_norm_eq E hr.le
  have hmem (w : E) (hw : ‖w‖ = r) : w ∈ s :=
    hball (mem_ball_zero_iff.2 (hw.trans_lt ((min_le_left _ _).trans_lt (by linarith))))
  have h := hf.map_add_sub_two_mul_add_map_sub_le (x := 0) (z := z)
    (by simpa using hmem z hz) (by simpa using hmem (-z) (by rw [norm_neg, hz]))
  simp only [zero_add, norm_zero, mul_zero, sub_zero, zero_sub, norm_neg, hz] at h
  -- `2 * r ≤ -m * r ^ 2 ≤ |m| * r ^ 2`, so `2 ≤ |m| * r < 1`.
  have hmr : |m| * r < 1 := by
    have : r ≤ 1 / (|m| + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [abs_nonneg m]
  nlinarith [neg_le_abs m]

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E} {m : ℝ}
  {f : E → ℝ}

/-- **The second-difference characterization of semiconcavity.** A lower semicontinuous function
on a convex set `s` is strongly concave there with the signed modulus `m` exactly when
`f (x + z) - 2 * f x + f (x - z) ≤ -m * ‖z‖ ^ 2` whenever `x ± z ∈ s`. For `m = -C` this says
that `f` is semiconcave with constant `C` exactly when its second differences are at most
`C * ‖z‖ ^ 2`. -/
theorem strongConcaveOn_iff_map_add_sub_two_mul_add_map_sub_le (hs : Convex ℝ s)
    (hf : LowerSemicontinuousOn f s) :
    StrongConcaveOn s m f ↔
      ∀ x z, x + z ∈ s → x - z ∈ s → f (x + z) - 2 * f x + f (x - z) ≤ -m * ‖z‖ ^ 2 := by
  refine ⟨fun h x z h₁ h₂ ↦ h.map_add_sub_two_mul_add_map_sub_le h₁ h₂, fun h ↦ ?_⟩
  -- The function `-(f + m / 2 * ‖·‖ ^ 2)` is upper semicontinuous and midpoint convex, hence
  -- convex by Jensen's theorem.
  rw [strongConcaveOn_iff_convex, ← neg_convexOn_iff]
  refine TauCeti.convexOn_of_midpoint hs ?_ fun x hx y hy ↦ ?_
  · have hq : ContinuousOn (fun x : E ↦ m / 2 * ‖x‖ ^ 2) s := by fun_prop
    exact (hf.add hq.lowerSemicontinuousOn).neg
  · set c := midpoint ℝ x y
    set z := (1 / 2 : ℝ) • (y - x)
    have hcz : c + z = y := by simp only [c, z, midpoint_eq_smul_add, invOf_eq_inv]; module
    have hcz' : c - z = x := by simp only [c, z, midpoint_eq_smul_add, invOf_eq_inv]; module
    have h₂ := h c z (hcz ▸ hy) (hcz' ▸ hx)
    rw [hcz, hcz'] at h₂
    -- The parallelogram law `‖c + z‖ ^ 2 + ‖c - z‖ ^ 2 = 2 * ‖c‖ ^ 2 + 2 * ‖z‖ ^ 2`.
    have hpar : ‖y‖ ^ 2 + ‖x‖ ^ 2 = 2 * ‖c‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
      rw [← hcz, ← hcz', norm_add_sq_real, norm_sub_sq_real]
      ring
    simp only [Pi.neg_apply]
    linear_combination h₂ / 2 + (m / 4) * hpar

/-- The squared distance `x ↦ ‖x - a‖ ^ 2` to a point is semiconcave with constant `2`: subtracting
`‖x‖ ^ 2` leaves the affine function `‖a‖ ^ 2 - 2 * ⟪x, a⟫`. -/
theorem strongConcaveOn_univ_norm_sub_sq (a : E) :
    StrongConcaveOn univ (-2) fun x : E ↦ ‖x - a‖ ^ 2 := by
  rw [strongConcaveOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ b c _ _ hbc ↦ le_of_eq ?_⟩
  simp only [smul_eq_mul, norm_sub_sq_real, inner_add_left, real_inner_smul_left]
  linear_combination ‖a‖ ^ 2 * hbc

/-- **The squared distance to a nonempty set is semiconcave with constant `2`**: it is the
pointwise infimum of the squared distances to the points of the set. -/
theorem strongConcaveOn_univ_infDist_sq {K : Set E} (hK : K.Nonempty) :
    StrongConcaveOn univ (-2) fun x ↦ infDist x K ^ 2 := by
  have : Nonempty K := hK.to_subtype
  have hbdd (x : E) : BddBelow (range fun k : K ↦ ‖x - k‖ ^ 2) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have heq (x : E) : infDist x K ^ 2 = ⨅ k : K, ‖x - k‖ ^ 2 := by
    refine le_antisymm (le_ciInf fun k ↦ ?_) (le_of_forall_gt fun r hr ↦ ?_)
    · rw [← dist_eq_norm]
      exact pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem k.property) 2
    · obtain ⟨k, hk, hlt⟩ := (infDist_lt_iff hK).1 (Real.lt_sqrt_of_sq_lt hr)
      refine (ciInf_le (hbdd x) ⟨k, hk⟩).trans_lt ?_
      rw [← dist_eq_norm]
      exact (Real.lt_sqrt dist_nonneg).1 hlt
  simp only [heq]
  exact UniformConcaveOn.ciInf (fun k : K ↦ strongConcaveOn_univ_norm_sub_sq (k : E))
    fun x _ ↦ hbdd x

/-- `‖x‖ ^ 2` is semiconcave with constant `C` exactly when `2 ≤ C`: the constant `2` is the
smallest one. -/
theorem strongConcaveOn_univ_norm_sq_iff [Nontrivial E] :
    StrongConcaveOn univ m (fun x : E ↦ ‖x‖ ^ 2) ↔ m ≤ -2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨z, hz⟩ := exists_norm_eq E zero_le_one
    have := h.map_add_sub_two_mul_add_map_sub_le (x := 0) (z := z) (mem_univ _) (mem_univ _)
    simp only [zero_add, zero_sub, norm_neg, norm_zero, hz] at this
    linarith
  · simpa using (strongConcaveOn_univ_norm_sub_sq (0 : E)).mono h

end InnerProductSpace

/-- On `ℝ`, `min x (-x) + x ^ 2` is semiconcave with constant `2`: it is the sum of the concave
function `-|x|` and of `x ^ 2`. It is not differentiable at `0`
(`TauCeti.not_differentiableAt_min_neg_add_sq`). -/
theorem strongConcaveOn_univ_min_neg_add_sq :
    StrongConcaveOn univ (-2) fun x : ℝ ↦ min x (-x) + x ^ 2 := by
  have h₁ : StrongConcaveOn univ 0 fun x : ℝ ↦ min x (-x) :=
    strongConcaveOn_zero.2 <| by
      simpa only [Pi.inf_def, id, Pi.neg_apply] using
        (concaveOn_id (convex_univ (𝕜 := ℝ))).inf (convexOn_id convex_univ).neg
  have h₂ : StrongConcaveOn univ (-2) fun x : ℝ ↦ x ^ 2 := by
    simpa using strongConcaveOn_univ_norm_sub_sq (0 : ℝ)
  simpa only [Pi.add_def, zero_add] using h₁.add h₂

/-- On `ℝ`, `min x (-x) + x ^ 2` is not differentiable at `0`: a semiconcave function need not be
differentiable. -/
theorem not_differentiableAt_min_neg_add_sq :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ min x (-x) + x ^ 2) 0 := by
  intro h
  have h' : DifferentiableAt ℝ (fun x : ℝ ↦ -(min x (-x) + x ^ 2 - x ^ 2)) 0 :=
    (h.sub (by fun_prop)).neg
  refine not_differentiableAt_abs_zero (h'.congr_of_eventuallyEq (Eventually.of_forall ?_))
  intro x
  simp only [add_sub_cancel_right, min_def]
  split_ifs <;> simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> linarith

end TauCeti
