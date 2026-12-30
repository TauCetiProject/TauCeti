/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Probability.Martingale.OnCover.OperatorField
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Predictable transforms as martingales on a cover

A transform started at time `a` repeats its initial value before `a`. Accordingly its
filtration must also start at `a`. Stopping at `b` allows us to assume predictability
and boundedness only for the coefficients used in the window. This puts the transform
and the input on the same filtration for differential subordination.

The difference part uses `TauCeti.MartingaleOnCover.sum_Ioc_clm_apply_sub`. The initial
value can be treated separately even when its coefficient is unbounded.
-/

public section

open MeasureTheory Finset

namespace TauCeti.MartingaleOnCover

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
  [CompleteSpace Y] {ℱ : Filtration ℤ m} {f : ℤ → Ω → E}
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} {a b : ℤ}

/-- The transform started at `a` and stopped at `b` is a martingale on a cover for
the filtration `n ↦ ℱ (max a n)`. The initial field has measurable orbits at `a`.
The difference fields have predictable orbits with a common essential bound on
`(a, b]`, allowing the null set to depend on the vector. -/
theorem martingaleTransform_min [SigmaFinite (μ.trim (ℱ.le a))]
    (hf : MartingaleOnCover f ℱ μ) (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {L : ℝ} (hL : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖) :
    MartingaleOnCover (fun n ↦ martingaleTransform z v a f (min n b))
      (ℱ.comp (τ := fun n ↦ max a n) (monotone_const.max monotone_id)) μ := by
  let τ : ℤ → ℤ := fun n ↦ max a n
  have hτ : Monotone τ := monotone_const.max monotone_id
  have hm (n : ℤ) : StronglyMeasurable[ℱ.comp hτ n] (fun ω ↦ z ω (f a ω)) := by
    rw [Filtration.comp_apply]
    exact ((hf.stronglyAdapted a).clm_apply_of_forall hz).mono (ℱ.mono (le_max_left a n))
  have : SigmaFiniteFiltration μ (ℱ.comp hτ) :=
    Filtration.sigmaFiniteFiltration_comp_of_le hτ (le_max_left a)
  have hinit := martingaleOnCover_const_fun (μ := μ) hm
    (fun n ↦ (hm n).aestronglyMeasurable.sigmaIntegrable ((ℱ.comp hτ).le n))
  -- Continuous additive maps between real normed spaces are real-linear.
  let w (j : ℤ) (ω : Ω) : E →L[ℝ] Y :=
    if j ≤ b then (v j ω : E →+ Y).toRealLinearMap (v j ω).continuous else 0
  have hw := hf.sum_Ioc_clm_apply_sub a (v := w) (L := max L 0) (by
    intro j hj x
    by_cases hjb : j ≤ b
    · simpa only [w, ite_eq_left hjb, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass]
        using hv j (mem_Ioc.mpr ⟨hj, hjb⟩) x
    · simp [w, hjb, stronglyMeasurable_const]) (by
    intro j hj x
    by_cases hjb : j ≤ b
    · filter_upwards [hL j (mem_Ioc.mpr ⟨hj, hjb⟩) x] with ω hω
      simp only [w, ite_eq_left hjb, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass]
      exact hω.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · simp [w, hjb, mul_nonneg (le_max_right L 0) (norm_nonneg x)])
  have heq : (fun n ↦ martingaleTransform z v a f (min n b)) =
      (fun _ : ℤ ↦ fun ω ↦ z ω (f a ω)) +
        (fun n ω ↦ ∑ j ∈ Ioc a (min (τ n) b), w j ω (f j ω - f (j - 1) ω)) := by
    funext n ω
    have hI : Ioc a (min (τ n) b) = Ioc a (min n b) := by
      ext j
      simp only [mem_Ioc, τ, le_min_iff, le_max_iff]
      omega
    simp only [Pi.add_apply, martingaleTransform_apply, hI]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj ↦ ?_)
    have hjb := (mem_Ioc.mp hj).2.trans (min_le_right _ _)
    simp only [w, ite_eq_left hjb, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass]
  rw [heq]
  exact hinit.add ((hw.min_const b).comp hτ)

end TauCeti.MartingaleOnCover
