/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Laplace
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Integrals of completely monotone functions over a parameter

If `f a` is completely monotone on `(0, ∞)` for almost every `a`, and `a ↦ f a t` is integrable for
every `t > 0`, then `t ↦ ∫ a, f a t ∂μ` is completely monotone on `(0, ∞)`. No bound on the
derivatives of `f a` is assumed: the signs of the mixed finite differences pass to the integral, and
for a continuous function they give smoothness and complete monotonicity.

Mixtures of the exponentials `t ↦ exp (-(t * r))` for a finite measure are the case
`TauCeti.isContinuousCompletelyMonotoneOnIoi_integral_exp_neg_mul`.

## Main results

* `TauCeti.IsDifferenceCompletelyMonotone.integral`: the finite-difference form on `[0, ∞)`.
* `TauCeti.IsCompletelyMonotoneOnIoi.integral`: the form on `(0, ∞)`.
* `TauCeti.isCompletelyMonotoneOnIoi_inv_mul_sq_add_sq`: `s ↦ (s (s² + ρ²))⁻¹` is completely
  monotone on `(0, ∞)`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℝ → ℝ}

/-- A mixed difference in a parameter commutes with an integral. -/
private theorem integral_fwdDiffList {l : List ℝ} (hl : ∀ h ∈ l, 0 ≤ h)
    (hf : ∀ t, 0 ≤ t → Integrable (fun a ↦ f a t) μ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun a ↦ fwdDiffList l (f a) t) μ ∧
      fwdDiffList l (fun t ↦ ∫ a, f a t ∂μ) t = ∫ a, fwdDiffList l (f a) t ∂μ := by
  induction l generalizing t with
  | nil => simpa using hf t ht
  | cons h l ih =>
    have hl' : ∀ k ∈ l, 0 ≤ k := fun k hk ↦ hl k (List.mem_cons_of_mem h hk)
    obtain ⟨hi, he⟩ := ih hl' ht
    obtain ⟨hi', he'⟩ := ih hl' (add_nonneg ht (hl h List.mem_cons_self))
    simp only [fwdDiffList_cons, fwdDiff, he, he']
    exact ⟨hi'.sub hi, (integral_sub hi' hi).symm⟩

/-- Complete monotonicity in the finite-difference sense is closed under integrals over a
parameter `a`, if `a ↦ f a t` is integrable for every `t ≥ 0`. -/
theorem IsDifferenceCompletelyMonotone.integral
    (hf : ∀ᵐ a ∂μ, IsDifferenceCompletelyMonotone (f a))
    (hint : ∀ t, 0 ≤ t → Integrable (fun a ↦ f a t) μ) :
    IsDifferenceCompletelyMonotone fun t ↦ ∫ a, f a t ∂μ := by
  refine isDifferenceCompletelyMonotone_iff.2 fun l hl t ht ↦ ?_
  rw [(integral_fwdDiffList hl hint ht).2, ← integral_const_mul]
  exact integral_nonneg_of_ae (hf.mono fun a ha ↦ isDifferenceCompletelyMonotone_iff.1 ha l hl t ht)

/-- **Mixtures of completely monotone functions**: if `f a` is completely monotone on `(0, ∞)` for
almost every `a` and `a ↦ f a t` is integrable for every `t > 0`, then `t ↦ ∫ a, f a t ∂μ` is
completely monotone on `(0, ∞)`. -/
theorem IsCompletelyMonotoneOnIoi.integral (hf : ∀ᵐ a ∂μ, IsCompletelyMonotoneOnIoi (f a))
    (hint : ∀ t, 0 < t → Integrable (fun a ↦ f a t) μ) :
    IsCompletelyMonotoneOnIoi fun t ↦ ∫ a, f a t ∂μ := by
  refine isCompletelyMonotoneOnIoi_of_forall_comp_add_const fun ε hε ↦ ?_
  have hshift : ∀ᵐ a ∂μ, IsContinuousCompletelyMonotoneOnIoi fun t ↦ f a (t + ε) :=
    hf.mono fun a ha ↦ .of_isCompletelyMonotone (ha.isCompletelyMonotone_comp_add_const hε)
  have hint' (t : ℝ) (ht : 0 ≤ t) : Integrable (fun a ↦ f a (t + ε)) μ :=
    hint _ (add_pos_of_nonneg_of_pos ht hε)
  refine (IsDifferenceCompletelyMonotone.integral
    (hshift.mono fun a ha ↦ ha.isDifferenceCompletelyMonotone) hint'
    |>.isContinuousCompletelyMonotoneOnIoi ?_).isCompletelyMonotoneOnIoi
  refine continuousWithinAt_of_dominated (bound := fun a ↦ f a (0 + ε)) ?_ ?_ (hint' 0 le_rfl)
    (hshift.mono fun a ha ↦ ha.continuousOn 0 self_mem_Ici)
  · filter_upwards [self_mem_nhdsWithin] with t ht using (hint' t ht).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hshift] with a ha
    rw [Real.norm_of_nonneg (ha.nonneg ht)]
    exact ha.le_apply_zero ht

/-- For every real `ρ` the function `s ↦ (s (s² + ρ²))⁻¹` is completely monotone on `(0, ∞)`,
although `s ↦ (s² + ρ²)⁻¹` is not if `ρ ≠ 0`: for `ρ ≠ 0` it is the Laplace transform of the
nonnegative function `u ↦ (1 - cos (ρ u)) / ρ²`. -/
theorem isCompletelyMonotoneOnIoi_inv_mul_sq_add_sq (ρ : ℝ) :
    IsCompletelyMonotoneOnIoi fun s ↦ (s * (s ^ 2 + ρ ^ 2))⁻¹ := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · refine (isCompletelyMonotoneOnIoi_one_div.pow 3).congr fun s _ ↦ ?_
    simp [← pow_succ']
  have h := IsCompletelyMonotoneOnIoi.integral (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun u s ↦ (1 - Real.cos (ρ * u)) / ρ ^ 2 * Real.exp (-u * s)) ?_ fun s hs ↦ ?_
  · refine h.congr fun s (hs : 0 < s) ↦ ?_
    have hI := integral_Ioi_exp_neg_mul_mul_one_sub_cos hs ρ
    have heq (u : ℝ) : (1 - Real.cos (ρ * u)) / ρ ^ 2 * Real.exp (-u * s) =
        Real.exp (-(u * s)) * (1 - Real.cos (ρ * u)) / ρ ^ 2 := by
      rw [neg_mul]; ring
    simp only [heq, integral_div, hI]
    have : s ^ 2 + ρ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (isCompletelyMonotone_exp_neg_mul (le_of_lt hu)).isCompletelyMonotoneOnIoi.smul
      (div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sq_nonneg ρ))
  · have hexp := integrableOn_exp_neg_mul_mul_cos hs 0
    have hcos := integrableOn_exp_neg_mul_mul_cos hs ρ
    refine ((hexp.sub hcos).div_const (ρ ^ 2)).congr (.of_forall fun u ↦ ?_)
    simp only [Pi.sub_apply, zero_mul, Real.cos_zero, neg_mul]
    ring

end TauCeti
