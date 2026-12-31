/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Newton.Decrement
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Bounds
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.DegenerateDirections
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Order.BoundaryBlowUp

/-!
# Minimizers of a self-concordant function with small Newton decrement

Let `f` be self-concordant on `U`, let `x ∈ U`, and let the Newton decrement `λ` of `f` at `x` be
less than `1`.

If `D²f(x)` is invertible and `z ∈ U` minimizes `f` over the segment from `x` to `z`, in particular
if `z` minimizes `f` over `U`, then the distance from `x` to `z` in the local norm at `x` is at most
`λ / (1 - λ)`.

Suppose moreover that the space is finite-dimensional, that `D²f(x)` is positive definite and that
`f` tends to infinity at the frontier of `U`. Then every sublevel set of `f` in `U` is compact, and
`f` has exactly one minimizer on `U`. The set `U` may be unbounded. The Hessian needs to be positive
definite at the one point `x` only; it is then positive definite on `U`
(`TauCeti.SelfConcordantOn.fderiv_fderiv_self_pos_iff`).

The function `-log` on `(0, ∞)` has `λ = 1` everywhere and no minimizer, so `λ < 1` cannot be
weakened to `λ ≤ 1`.

## Main results

* `TauCeti.SelfConcordantOn.localNorm_sub_le_of_isMinOn_segment`: the bound `λ / (1 - λ)` on the
  distance to a minimizer.
* `TauCeti.SelfConcordantOn.isCompact_inter_preimage_Iic_of_newtonDecrement_lt_one`: compactness of
  the sublevel sets.
* `TauCeti.SelfConcordantOn.existsUnique_isMinOn_of_newtonDecrement_lt_one`: existence and
  uniqueness of the minimizer.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, Theorem 5.1.13, p. 347.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.SelfConcordantOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x : E}

/-- **The distance to a minimizer in terms of the Newton decrement.** Let `f` be self-concordant on
`U`, let `x, z ∈ U`, let the second derivative of `f` at `x` be invertible and let the Newton
decrement `λ` of `f` at `x` be less than `1`. If `z` minimizes `f` over the segment from `x` to `z`,
then `|z - x|ₓ ≤ λ / (1 - λ)`. In finite dimension a positive definite second derivative is
invertible, by `ContinuousLinearMap.isInvertible_of_pos`. -/
theorem localNorm_sub_le_of_isMinOn_segment {z : E} (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hz : z ∈ U) (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hlam : newtonDecrement f x < 1)
    (hmin : IsMinOn f (segment ℝ x z) z) :
    localNorm f x (z - x) ≤ newtonDecrement f x / (1 - newtonDecrement f x) := by
  have hr := localNorm_nonneg f x (z - x)
  -- The derivative at `z` is nonnegative in the direction `x - z`.
  have h0 := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    ((hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hz)).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (segment_symm ℝ z x).subset)
  rw [← neg_sub z x, map_neg] at h0
  have hslope := neg_le_of_abs_le <|
    abs_fderiv_apply_le_newtonDecrement_mul_localNorm hH (hf.fderiv_fderiv_self_nonneg hx) (z - x)
  have hmono := hf.sq_localNorm_div_le_fderiv_add_sub (h := z - x) hx (by simpa using hz)
  rw [add_sub_cancel, div_le_iff₀ (by positivity)] at hmono
  rw [le_div_iff₀ (sub_pos.2 hlam)]
  -- With `r = |z - x|ₓ` this reads `r ^ 2 ≤ λ r (1 + r)`.
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  · nlinarith

variable [FiniteDimensional ℝ E]

/-- In finite dimension, let `f` be self-concordant on `U` and tend to infinity at every frontier
point of `U`. If at some `x ∈ U` the second derivative of `f` is positive definite and the Newton
decrement is less than `1`, then the sublevel set `{y ∈ U | f y ≤ a}` is compact for every
real `a`. -/
theorem isCompact_inter_preimage_Iic_of_newtonDecrement_lt_one (hf : SelfConcordantOn f U)
    (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop) (hx : x ∈ U)
    (hpd : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (hlam : newtonDecrement f x < 1)
    (a : ℝ) : IsCompact (U ∩ f ⁻¹' Iic a) := by
  -- The local norm of `y - x` is bounded on the sublevel set, by the lower bound for `f y`.
  obtain ⟨R, hR⟩ : ∃ R, ∀ y ∈ U, f y ≤ a → localNorm f x (y - x) ≤ R := by
    have hμ : 0 < (1 - newtonDecrement f x) / 2 := by linarith
    refine ⟨((1 - newtonDecrement f x) / 2 - Real.log ((1 - newtonDecrement f x) / 2) - 1 +
      a - f x) / ((1 - newtonDecrement f x) / 2), fun y hy hya ↦ ?_⟩
    have hr := localNorm_nonneg f x (y - x)
    have hlow := (hf.bounds (h := y - x) hx (by simpa using hy)).1
    rw [add_sub_cancel] at hlow
    have hslope := neg_le_of_abs_le <| abs_fderiv_apply_le_newtonDecrement_mul_localNorm
      (ContinuousLinearMap.isInvertible_of_pos hpd) (hf.fderiv_fderiv_self_nonneg hx) (y - x)
    rw [le_div_iff₀ hμ]
    linarith [Real.log_le_mul_sub_log_sub_one (by linarith : 0 < 1 + localNorm f x (y - x)) hμ]
  -- In finite dimension the local norm at `x` dominates a multiple of the norm.
  obtain ⟨c, hc, hle⟩ := isCompact_singleton.exists_pos_forall_mul_norm_sq_le
    (b := fun _ : Unit ↦ fderiv ℝ (fderiv ℝ f) x) (K := {()}) continuousOn_const fun _ _ ↦ hpd
  have hball : ∀ y ∈ U, f y ≤ a → y ∈ Metric.closedBall x √(R ^ 2 / c) := fun y hy hya ↦ by
    rw [mem_closedBall_iff_norm]
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).2 ((hle () rfl _).trans ?_))
    rw [← hf.sq_localNorm hx]
    exact pow_le_pow_left₀ (localNorm_nonneg _ _ _) (hR y hy hya) 2
  have hcont : ContinuousOn f (U ∩ Metric.closedBall x √(R ^ 2 / c)) :=
    hf.contDiffOn.continuousOn.mono inter_subset_left
  have hcpt := hcont.isCompact_inter_preimage_Iic_of_tendsto_atTop
    (Metric.isBounded_closedBall.subset inter_subset_right).isCompact_closure (fun y hy ↦ ?_)
    (not_isMax a)
  · convert hcpt using 1
    ext y
    exact ⟨fun h ↦ ⟨⟨h.1, hball y h.1 h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  · -- A point of the closure outside the set is not in `U`, because closed balls are closed.
    have hyR := closure_minimal inter_subset_right Metric.isClosed_closedBall hy.1
    exact (hbar y ⟨closure_mono inter_subset_left hy.1, fun h ↦
      hy.2 ⟨interior_subset h, hyR⟩⟩).mono_left (nhdsWithin_mono y inter_subset_left)

/-- **Existence of the minimizer** (Nesterov, Theorem 5.1.13). In finite dimension, let `f` be
self-concordant on `U` and tend to infinity at every frontier point of `U`. If at some `x ∈ U` the
second derivative of `f` is positive definite and the Newton decrement is less than `1`, then `f`
has exactly one minimizer on `U`. -/
theorem existsUnique_isMinOn_of_newtonDecrement_lt_one (hf : SelfConcordantOn f U)
    (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop) (hx : x ∈ U)
    (hpd : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (hlam : newtonDecrement f x < 1) :
    ∃! z, z ∈ U ∧ IsMinOn f U z := by
  obtain ⟨z, hz, hmin⟩ := (hf.isCompact_inter_preimage_Iic_of_newtonDecrement_lt_one hbar hx hpd
    hlam (f x)).exists_isMinOn ⟨x, hx, le_rfl⟩
      (hf.contDiffOn.continuousOn.mono inter_subset_left)
  have hminU : IsMinOn f U z := fun y hy ↦
    (le_total (f y) (f x)).elim (fun h ↦ hmin ⟨hy, h⟩) hz.2.trans
  refine ⟨z, ⟨hz.1, hminU⟩, fun w hw ↦ ?_⟩
  -- The derivative vanishes at both minimizers, so `w - z` has local norm `0` at `z`.
  have hd {y : E} (hy : y ∈ U) (h : IsMinOn f U y) : fderiv ℝ f y = 0 :=
    (h.isLocalMin (hf.isOpen.mem_nhds hy)).fderiv_eq_zero
  have hmono := hf.sq_localNorm_div_le_fderiv_add_sub (h := w - z) hz.1 (by simpa using hw.1)
  rw [add_sub_cancel, hd hw.1 hw.2, hd hz.1 hminU, sub_self,
    div_le_iff₀ (by linarith [localNorm_nonneg f z (w - z)]), zero_mul,
    hf.sq_localNorm hz.1] at hmono
  by_contra hne
  exact hmono.not_gt ((hf.fderiv_fderiv_self_pos_iff hx hz.1 _).1 (hpd _ (sub_ne_zero.2 hne)))

end TauCeti.SelfConcordantOn
