/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals over complementary half-spaces

The integral of a function over a set is the sum of its integrals over the two parts cut out by
complementary closed half-spaces, provided the common hyperplane is a null set. Since only the
affine function defining the half-spaces matters, this is stated for the sets `{l ≤ m}` and
`{m ≤ l}` of two measurable functions.

For two affine functions `l₁`, `l₂`, rotating the half-space `{cos θ l₁ + sin θ l₂ ≤ 0}` by the
angle `π` exchanges it with the complementary one. By continuity some half-space of this pencil
contains exactly half of the integral of a given function. In contrast to the ham sandwich theorem
`TauCeti.ham_sandwich`, which bisects several measures by a hyperplane in arbitrary position, this
bisects one integral, of a function of arbitrary sign, by a member of a given pencil.

## Main results

* `MeasureTheory.setIntegral_inter_le_add_setIntegral_inter_ge`: the decomposition.
* `MeasureTheory.exists_setIntegral_inter_pencil_eq_half`: the bisection.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : Set α}

/-- The integrals of `f` over the parts of `T` where `l ≤ m` and where `m ≤ l` add up to the
integral over `T`, if `l = m` only on a null subset of `T`. For an affine function `l` and a
constant `m` these are the parts of `T` in two complementary closed half-spaces. -/
theorem setIntegral_inter_le_add_setIntegral_inter_ge {β F : Type*} [LinearOrder β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l m : α → β}
    (hlm : NullMeasurableSet {x | l x ≤ m x} μ)
    (h0 : μ (T ∩ {x | l x = m x}) = 0) {f : α → F} (hf : IntegrableOn f T μ) :
    ∫ x in T ∩ {x | l x ≤ m x}, f x ∂μ + ∫ x in T ∩ {x | m x ≤ l x}, f x ∂μ =
      ∫ x in T, f x ∂μ := by
  rw [← integral_inter_add_sdiff₀ hlm hf]
  congr 1
  refine setIntegral_congr_set (ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ ?_) h0, ?_⟩)
  · have hle : l x ≤ m x := by_contra fun h ↦ hx.2 ⟨hx.1.1, h⟩
    exact ⟨hx.1.1, hle.antisymm hx.1.2⟩
  · have hsub : T \ {x | l x ≤ m x} ⊆ T ∩ {x | m x ≤ l x} := fun x hx ↦
      ⟨hx.1, (not_le.1 hx.2).le⟩
    rw [sdiff_eq_empty.2 hsub, measure_empty]

/-- **Bisection by a half-space of a pencil.** If the zero sets in `T` of the nontrivial linear
combinations of two functions `l₁`, `l₂` are null sets, then the part `{s l₁ + t l₂ ≤ 0}` of `T`
contains, for some `(s, t)` on the unit circle, exactly half of the integral of `f` over `T`. For
affine functions `l₁`, `l₂` these parts are cut out by the half-spaces of a pencil. If `f` is not
integrable on `T`, then this holds with both integrals equal to the default value `0`. -/
theorem exists_setIntegral_inter_pencil_eq_half {l₁ l₂ : α → ℝ} (hl₁ : Measurable l₁)
    (hl₂ : Measurable l₂)
    (h0 : ∀ s t : ℝ, s ^ 2 + t ^ 2 = 1 → μ (T ∩ {x | s * l₁ x + t * l₂ x = 0}) = 0)
    (f : α → ℝ) :
    ∃ s t : ℝ, s ^ 2 + t ^ 2 = 1 ∧
      ∫ x in T ∩ {x | s * l₁ x + t * l₂ x ≤ 0}, f x ∂μ = (∫ x in T, f x ∂μ) / 2 := by
  set l : ℝ → α → ℝ := fun θ x ↦ Real.cos θ * l₁ x + Real.sin θ * l₂ x with hl
  have hlm (θ : ℝ) : Measurable (l θ) := (hl₁.const_mul _).add (hl₂.const_mul _)
  have hm (θ : ℝ) : MeasurableSet {x | l θ x ≤ 0} := measurableSet_le (hlm θ) measurable_const
  have hnull (θ : ℝ) : μ (T ∩ {x | l θ x = 0}) = 0 := h0 _ _ (Real.cos_sq_add_sin_sq θ)
  -- Half a turn exchanges the two complementary parts.
  have hpi (x : α) : l Real.pi x ≤ 0 ↔ 0 ≤ l 0 x := by simp [hl]
  by_cases hf : IntegrableOn f T μ
  swap
  · -- If `f` is not integrable on `T`, then it is not integrable on one of two complementary parts.
    obtain ⟨θ, hθ⟩ : ∃ θ, ¬IntegrableOn f (T ∩ {x | l θ x ≤ 0}) μ := by
      by_contra! h
      refine hf (((h 0).union (h Real.pi)).mono_set fun x hx ↦ ?_)
      exact (le_total (l 0 x) 0).imp (⟨hx, ·⟩) fun h' ↦ ⟨hx, (hpi x).2 h'⟩
    exact ⟨Real.cos θ, Real.sin θ, Real.cos_sq_add_sin_sq θ,
      by rw [integral_undef hf, zero_div]; exact integral_undef hθ⟩
  set I : ℝ → ℝ := fun θ ↦ ∫ x in T ∩ {x | l θ x ≤ 0}, f x ∂μ with hI
  have hIc : Continuous I := by
    refine continuous_iff_continuousAt.2 fun θ ↦ ?_
    simp only [hI, ← setIntegral_indicator (hm _)]
    refine continuousAt_of_dominated (bound := fun x ↦ ‖f x‖)
      (.of_forall fun η ↦ hf.aestronglyMeasurable.indicator (hm η))
      (.of_forall fun η ↦ .of_forall fun x ↦ norm_indicator_le_norm_self _ _) hf.norm ?_
    -- Off the zero set the indicator is locally constant in the angle.
    have hne : ∀ᵐ x ∂μ.restrict T, l θ x ≠ 0 := by
      have hz : MeasurableSet {x | l θ x = 0} := hlm θ (measurableSet_singleton 0)
      simpa [ae_iff, Measure.restrict_apply hz, inter_comm] using hnull θ
    filter_upwards [hne] with x hx
    have hc : Continuous fun η ↦ l η x := by fun_prop
    refine ContinuousAt.congr (f := fun _ ↦ {x | l θ x ≤ 0}.indicator f x) continuousAt_const ?_
    rcases hx.lt_or_gt with h | h
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with η hη
      rw [indicator_of_mem (show x ∈ {x | l θ x ≤ 0} from h.le),
        indicator_of_mem (show x ∈ {x | l η x ≤ 0} from le_of_lt hη)]
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with η hη
      rw [indicator_of_notMem (show x ∉ {x | l θ x ≤ 0} from not_le.2 h),
        indicator_of_notMem (show x ∉ {x | l η x ≤ 0} from not_le.2 hη)]
  have hsum : I 0 + I Real.pi = ∫ x in T, f x ∂μ := by
    rw [← setIntegral_inter_le_add_setIntegral_inter_ge (hm 0).nullMeasurableSet (hnull 0) hf]
    simp only [hI, hpi]
  have hmem : (∫ x in T, f x ∂μ) / 2 ∈ uIcc (I 0) (I Real.pi) := by
    rw [mem_uIcc]
    rcases le_total (I 0) (I Real.pi) with h | h
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hIc.continuousOn hmem
  exact ⟨Real.cos θ, Real.sin θ, Real.cos_sq_add_sin_sq θ, hθ⟩

end MeasureTheory
