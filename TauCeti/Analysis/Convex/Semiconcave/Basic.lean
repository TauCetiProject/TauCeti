/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Semiconcave functions

We use `StrongConcaveOn s (-C) u` for semiconcavity with constant `C` on a real normed space,
and `StrongConvexOn s (-C) u` for semiconvexity. In a real inner product space semiconcavity
is equivalent to concavity of `x ↦ u x - C / 2 * ‖x‖ ^ 2`, by `strongConcaveOn_iff_convex`.

A semiconcave function has second differences bounded by `C ‖z‖ ^ 2`. Conversely, a lower
semicontinuous function on a convex set whose second differences are so bounded is semiconcave
with constant `C`. Both conditions concern one line at a time, and on the real line the bound says
that `-(u - C / 2 ‖·‖ ^ 2)` is midpoint convex, which Jensen's theorem
`TauCeti.convexOn_of_midpoint` upgrades to convexity.

## Main results

* `StrongConcaveOn.sub_two_mul_add_le`: a semiconcave function with constant `C` satisfies
  `u (x + z) - 2 u x + u (x - z) ≤ C ‖z‖ ^ 2` whenever `x ± z ∈ s`.
* `TauCeti.strongConcaveOn_neg_iff_forall_sub_two_mul_add_le`: for lower semicontinuous `u` on a
  convex subset of a real normed space, semiconcavity with constant `C` is equivalent to this
  bound on second differences.
* `TauCeti.not_strongConcaveOn_norm`: the norm is semiconcave on no neighbourhood of the origin.
* `TauCeti.strongConcaveOn_univ_norm_sub_sq`: `x ↦ ‖x - a‖ ^ 2` is semiconcave with constant `2`.
* `TauCeti.strongConcaveOn_univ_infDist_sq`: the squared distance to a nonempty set is semiconcave
  with constant `2`.
* `TauCeti.strongConcaveOn_univ_norm_sq_iff`: `‖x‖ ^ 2` is semiconcave with constant `C` exactly
  when `2 ≤ C`.
* `StrongConcaveOn.locallyLipschitzOn_interior`, `StrongConcaveOn.locallyLipschitzOn`: in finite
  dimension, a semiconcave function is locally Lipschitz on the interior of its domain.
* `TauCeti.strongConcaveOn_univ_min_neg_add_sq` and `TauCeti.not_differentiableAt_min_neg_add_sq`:
  on `ℝ`, `min x (-x) + x ^ 2` is semiconcave with constant `2` and not differentiable at `0`.

Algebraic closure properties (sums, nonnegative multiples, pointwise infima) and the second-order
criterion for twice differentiable functions are in `TauCeti.Analysis.Convex.Strong`.
The Fréchet superdifferential of a semiconcave function, its differentiability and Alexandrov's
theorem for it are in `TauCeti.Analysis.Convex.Semiconcave.Superdifferential`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.3.
* P. Cannarsa, C. Sinestrari, *Semiconcave Functions, Hamilton–Jacobi Equations, and Optimal
  Control*, Birkhäuser, 2004, Chapters 1 and 2.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology
open scoped InnerProductSpace NNReal

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {u : E → ℝ}

/-- A semiconcave function with constant `C` has second differences at most `C ‖z‖ ^ 2`. -/
theorem _root_.StrongConcaveOn.sub_two_mul_add_le {C : ℝ} (hu : StrongConcaveOn s (-C) u)
    {x z : E} (h₁ : x + z ∈ s) (h₂ : x - z ∈ s) :
    u (x + z) - 2 * u x + u (x - z) ≤ C * ‖z‖ ^ 2 := by
  have h := hu.2 h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hx : (1 / 2 : ℝ) • (x + z) + (1 / 2 : ℝ) • (x - z) = x := by module
  have hz : x + z - (x - z) = (2 : ℝ) • z := by module
  simp only [hx, hz, norm_smul, Real.norm_two, smul_eq_mul] at h
  linear_combination 2 * h

/-- The bound on second differences gives semiconcavity on the real line, where `‖·‖ ^ 2` satisfies
the parallelogram law: the bound says that `-(f - C / 2 ‖·‖ ^ 2)` is midpoint convex, and
`TauCeti.convexOn_of_midpoint`, Jensen's theorem, upgrades midpoint convexity. -/
private theorem strongConcaveOn_neg_of_forall_sub_two_mul_add_le {T : Set ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hT : Convex ℝ T) (hf : LowerSemicontinuousOn f T)
    (h : ∀ t r, t + r ∈ T → t - r ∈ T → f (t + r) - 2 * f t + f (t - r) ≤ C * ‖r‖ ^ 2) :
    StrongConcaveOn T (-C) f := by
  rw [strongConcaveOn_iff_convex, ← neg_convexOn_iff]
  refine convexOn_of_midpoint hT ?_ fun x hx y hy ↦ ?_
  · have hq : LowerSemicontinuousOn (fun x : ℝ ↦ -C / 2 * ‖x‖ ^ 2) T :=
      (continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous.lowerSemicontinuousOn T
    exact continuous_neg.comp_lowerSemicontinuousOn_antitone (hf.add hq) fun _ _ h ↦ neg_le_neg h
  · have hmx : midpoint ℝ x y + (2⁻¹ : ℝ) • (x - y) = x := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have hmy : midpoint ℝ x y - (2⁻¹ : ℝ) • (x - y) = y := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have h' := h (midpoint ℝ x y) ((2⁻¹ : ℝ) • (x - y)) (by rwa [hmx]) (by rwa [hmy])
    have hpar := parallelogram_law_with_norm ℝ (midpoint ℝ x y) ((2⁻¹ : ℝ) • (x - y))
    rw [hmx, hmy] at h' hpar
    simp only [Pi.neg_apply]
    linear_combination (1 / 2 : ℝ) * h' - C / 4 * hpar

/-- **Second differences characterize semiconcavity.** On a convex subset of a real normed space,
a lower semicontinuous function is semiconcave with constant `C` if and only if
`u (x + z) - 2 u x + u (x - z) ≤ C ‖z‖ ^ 2` whenever `x ± z` lie in the set. -/
theorem strongConcaveOn_neg_iff_forall_sub_two_mul_add_le {C : ℝ} (hs : Convex ℝ s)
    (hu : LowerSemicontinuousOn u s) :
    StrongConcaveOn s (-C) u ↔
      ∀ x z, x + z ∈ s → x - z ∈ s → u (x + z) - 2 * u x + u (x - z) ≤ C * ‖z‖ ^ 2 := by
  refine ⟨fun h x z h₁ h₂ ↦ h.sub_two_mul_add_le h₁ h₂,
    fun h ↦ ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  -- On the line through the endpoints the second-difference constant is scaled by ‖y - x‖².
  set ℓ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y with hℓ
  have hℓc : Continuous ℓ := by
    rw [hℓ]
    exact AffineMap.lineMap_continuous
  have hℓ' (t r : ℝ) : ℓ (t + r) = ℓ t + r • (y - x) ∧ ℓ (t - r) = ℓ t - r • (y - x) := by
    simp only [hℓ, AffineMap.lineMap_apply_module']
    constructor <;> module
  have hline (t r : ℝ) (h₁ : t + r ∈ ℓ ⁻¹' s) (h₂ : t - r ∈ ℓ ⁻¹' s) :
      (u ∘ ℓ) (t + r) - 2 * (u ∘ ℓ) t + (u ∘ ℓ) (t - r) ≤ C * ‖y - x‖ ^ 2 * ‖r‖ ^ 2 := by
    rw [mem_preimage, (hℓ' t r).1] at h₁
    rw [mem_preimage, (hℓ' t r).2] at h₂
    have h' := h (ℓ t) (r • (y - x)) h₁ h₂
    rw [norm_smul, mul_pow] at h'
    simp only [Function.comp_apply, (hℓ' t r).1, (hℓ' t r).2]
    linear_combination h'
  have e₀ : ℓ 0 = x := by rw [hℓ, AffineMap.lineMap_apply_zero]
  have e₁ : ℓ 1 = y := by rw [hℓ, AffineMap.lineMap_apply_one]
  have e : ℓ b = a • x + b • y := by
    obtain rfl : a = 1 - b := by linarith
    rw [hℓ, AffineMap.lineMap_apply_module]
  have hx₀ : (0 : ℝ) ∈ ℓ ⁻¹' s := by rwa [mem_preimage, e₀]
  have hy₁ : (1 : ℝ) ∈ ℓ ⁻¹' s := by rwa [mem_preimage, e₁]
  have h' : a * u x + b * u y + a * b * (-(C * ‖y - x‖ ^ 2) / 2) ≤ u (a • x + b • y) := by
    simpa only [Function.comp_apply, e₀, e₁, smul_eq_mul, mul_zero, mul_one, zero_add, zero_sub,
      norm_neg, norm_one, one_pow, e] using
      (strongConcaveOn_neg_of_forall_sub_two_mul_add_le (hs.affine_preimage ℓ)
        (hu.comp hℓc.continuousOn (mapsTo_preimage ℓ s)) hline).2 hx₀ hy₁ ha hb hab
  simp only [smul_eq_mul]
  rw [norm_sub_rev x y]
  linear_combination h'

/-- **The norm is semiconcave on no neighbourhood of the origin**: for every set `s` containing a
neighbourhood of `0` and every modulus `m`, the norm is not strongly concave on `s` with modulus
`m`. Its second difference `2 * ‖z‖` at the origin is not `O(‖z‖ ^ 2)`. -/
theorem not_strongConcaveOn_norm [Nontrivial E] (hs : s ∈ 𝓝 (0 : E)) (m : ℝ) :
    ¬ StrongConcaveOn s m (‖·‖) := by
  intro hf
  replace hf : StrongConcaveOn s (-(-m)) (‖·‖) := by rwa [neg_neg]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  set r := min (ε / 2) (1 / (|m| + 1))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨z, hz⟩ := exists_norm_eq E hr.le
  have hmem (w : E) (hw : ‖w‖ = r) : w ∈ s :=
    hball (mem_ball_zero_iff.2 (hw.trans_lt ((min_le_left _ _).trans_lt (by linarith))))
  have h := hf.sub_two_mul_add_le (x := 0) (z := z)
    (by simpa using hmem z hz) (by simpa using hmem (-z) (by rw [norm_neg, hz]))
  simp only [zero_add, norm_zero, mul_zero, sub_zero, zero_sub, norm_neg, hz] at h
  -- `2 * r ≤ -m * r ^ 2 ≤ |m| * r ^ 2`, so `2 ≤ |m| * r < 1`.
  have hmr : |m| * r < 1 := by
    have : r ≤ 1 / (|m| + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [abs_nonneg m]
  nlinarith [neg_le_abs m]

end Normed

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℝ}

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
  exact uniformConcaveOn_ciInf (fun k : K ↦ strongConcaveOn_univ_norm_sub_sq (k : E))
    fun x _ ↦ hbdd x

/-- `‖x‖ ^ 2` is semiconcave with constant `C` exactly when `2 ≤ C`: the constant `2` is the
smallest one. -/
theorem strongConcaveOn_univ_norm_sq_iff [Nontrivial E] :
    StrongConcaveOn univ m (fun x : E ↦ ‖x‖ ^ 2) ↔ m ≤ -2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨z, hz⟩ := exists_norm_eq E zero_le_one
    replace h : StrongConcaveOn univ (-(-m)) (fun x : E ↦ ‖x‖ ^ 2) := by rwa [neg_neg]
    have := h.sub_two_mul_add_le (x := 0) (z := z) (mem_univ _) (mem_univ _)
    simp only [zero_add, zero_sub, norm_neg, norm_zero, hz] at this
    linarith
  · simpa using (strongConcaveOn_univ_norm_sub_sq (0 : E)).mono h

end InnerProductSpace

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set E} {u : E → ℝ} {m : ℝ}

/-- A function with `StrongConcaveOn s m u` on a finite-dimensional real inner product space is
locally Lipschitz on the interior of `s`. -/
theorem _root_.StrongConcaveOn.locallyLipschitzOn_interior (hu : StrongConcaveOn s m u) :
    LocallyLipschitzOn (interior s) u := by
  have hv := (strongConcaveOn_iff_convex.1 hu).locallyLipschitzOn_interior
  have hq : LocallyLipschitzOn (interior s) fun y : E ↦ m / 2 * ‖y‖ ^ 2 :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).locallyLipschitz.locallyLipschitzOn
  simpa using hv.sub hq

/-- A function with `StrongConcaveOn s m u` on an open subset `s` of a finite-dimensional real
inner product space is locally Lipschitz on `s`. -/
theorem _root_.StrongConcaveOn.locallyLipschitzOn (hu : StrongConcaveOn s m u) (hs : IsOpen s) :
    LocallyLipschitzOn s u := by
  simpa [hs.interior_eq] using hu.locallyLipschitzOn_interior

end FiniteDimensional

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
