/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Topology.Piecewise

/-! # Continuous analytic gluing across a real interval

Proves one-variable Morera analytic gluing across an open real interval for half-plane.

## Implementation Notes

Informal proofs treat the real axis as removable, whereas Lean splits each rectangle at zero via
boundary_split.
-/

@[expose] public section

noncomputable section
open Complex Set MeasureTheory Metric Topology
open scoped Interval

namespace PhysProof.RealAxisGluing

/-- Defines `boundary` (boundary) in Continuous analytic gluing across a real interval. -/
def boundary (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (x + c * I)) - (∫ x in a..b, f (x + d * I)) +
    I * (∫ y in c..d, f (b + y * I)) - I * (∫ y in c..d, f (a + y * I))

/-- Establishes `boundary_swap_height`. -/
theorem boundary_swap_height (f : ℂ → ℂ) (a b c d : ℝ) :
    boundary f a b d c = -boundary f a b c d := by
  simp only [boundary, intervalIntegral.integral_symm d c]
  ring

/-- Establishes `boundary_zero_of_interior_off_axis`. -/
theorem boundary_zero_of_interior_off_axis {f : ℂ → ℂ} {U : Set ℂ}
    (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z)
    (a b c d : ℝ) (hrect : [[a, b]] ×ℂ [[c, d]] ⊆ U)
    (haxis : ∀ y ∈ Ioo (min c d) (max c d), y ≠ 0) :
    boundary f a b c d = 0 := by
  have Hc : ContinuousOn f ([[a, b]] ×ℂ [[c, d]]) := hc.mono hrect
  have Hd : DifferentiableOn ℂ f
      (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) := by
    intro z hz
    exact (hd z (hrect ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩)
      (haxis z.im hz.2)).differentiableWithinAt
  simpa [boundary, smul_eq_mul] using
    integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      f ((a : ℂ) + c * I) ((b : ℂ) + d * I) (by simpa using Hc) (by simpa using Hd)

/-- Establishes `boundary_split`. -/
theorem boundary_split {f : ℂ → ℂ} (a b c d t : ℝ)
    (hc : ContinuousOn f ([[a, b]] ×ℂ [[c, d]])) (ht : t ∈ [[c, d]]) :
    boundary f a b c d = boundary f a b c t + boundary f a b t d := by
  have hv (x : ℝ) (hx : x ∈ [[a, b]]) :
      ContinuousOn (fun y : ℝ => f ((x : ℂ) + y * I)) [[c, d]] := by
    exact hc.comp (by fun_prop) (fun y hy => by simpa [mem_reProdIm] using And.intro hx hy)
  have split (x : ℝ) (hx : x ∈ [[a, b]]) :
      (∫ y in c..t, f ((x : ℂ) + y * I)) +
        (∫ y in t..d, f ((x : ℂ) + y * I)) =
          ∫ y in c..d, f ((x : ℂ) + y * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hv x hx).mono (uIcc_subset_uIcc_left ht)).intervalIntegrable
      ((hv x hx).mono (uIcc_subset_uIcc_right ht)).intervalIntegrable
  unfold boundary
  rw [← split a left_mem_uIcc, ← split b right_mem_uIcc]
  ring

/-- Establishes `boundary_zero`. -/
theorem boundary_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z)
    (a b c d : ℝ) (hrect : [[a, b]] ×ℂ [[c, d]] ⊆ U) :
    boundary f a b c d = 0 := by
  have ordered (c d : ℝ) (hcd : c ≤ d) (hrect : [[a, b]] ×ℂ [[c, d]] ⊆ U) :
      boundary f a b c d = 0 := by
    by_cases hc0 : 0 ≤ c
    · apply boundary_zero_of_interior_off_axis hc hd a b c d hrect
      intro y hy
      rw [min_eq_left hcd,max_eq_right hcd] at hy
      exact ne_of_gt (lt_of_le_of_lt hc0 hy.1)
    by_cases hd0 : d ≤ 0
    · apply boundary_zero_of_interior_off_axis hc hd a b c d hrect
      intro y hy
      rw [min_eq_left hcd,max_eq_right hcd] at hy
      exact ne_of_lt (lt_of_lt_of_le hy.2 hd0)
    have hz : (0 : ℝ) ∈ [[c, d]] := by
      rw [uIcc_of_le hcd]
      exact ⟨(lt_of_not_ge hc0).le,(lt_of_not_ge hd0).le⟩
    have hl : [[a, b]] ×ℂ [[c, 0]] ⊆ U := fun z hz' =>
      hrect ⟨hz'.1,uIcc_subset_uIcc_left hz hz'.2⟩
    have hr : [[a, b]] ×ℂ [[0,d]] ⊆ U := fun z hz' =>
      hrect ⟨hz'.1,uIcc_subset_uIcc_right hz hz'.2⟩
    have hL := boundary_zero_of_interior_off_axis hc hd a b c 0 hl (by
      intro y hy
      rw [min_eq_left (le_of_not_ge hc0),max_eq_right (le_of_not_ge hc0)] at hy
      exact ne_of_lt hy.2)
    have hR := boundary_zero_of_interior_off_axis hc hd a b 0 d hr (by
      intro y hy
      rw [min_eq_left (le_of_not_ge hd0),max_eq_right (le_of_not_ge hd0)] at hy
      exact ne_of_gt hy.1)
    rw [boundary_split a b c d 0 (hc.mono hrect) hz,hL,hR,add_zero]
  rcases le_total c d with hcd | hdc
  · exact ordered c d hcd hrect
  · have h := ordered d c hdc (by simpa only [uIcc_comm d c] using hrect)
    rw [boundary_swap_height] at h
    exact neg_eq_zero.mp h

/-- Establishes `differentiableOn_of_off_axis`. -/
theorem differentiableOn_of_off_axis {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_,hc⟩
  intro z w hrect
  apply eq_neg_iff_add_eq_zero.mpr
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  exact boundary_zero hc hd z.re w.re z.im w.im hrect

/-- Defines `collarDomain` (collar Domain) in Continuous analytic gluing across a real interval. -/
def collarDomain (r : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ |z.re| < r}

/-- Establishes `isOpen_collarDomain`. -/
theorem isOpen_collarDomain (r : ℝ) : IsOpen (collarDomain r) :=
  (isOpen_ne_fun continuous_im continuous_const).union
    (isOpen_lt continuous_re.abs continuous_const)

/-- Defines `glue` (glue) in Continuous analytic gluing across a real interval. -/
def glue (f g : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then f z else g z

/-- Establishes `glue_upper` (glue upper) in Continuous analytic gluing across a real interval. -/
theorem glue_upper (f g : ℂ → ℂ) (z : ℂ) (hz : 0 ≤ z.im) : glue f g z = f z := by
  simp [glue, hz]

/-- Establishes `glue_lower` (glue lower) in Continuous analytic gluing across a real interval. -/
theorem glue_lower (f g : ℂ → ℂ) (z : ℂ) (hz : z.im < 0) : glue f g z = g z := by
  simp [glue, not_le.mpr hz]

/-- Establishes `continuousOn_glue`. -/
theorem continuousOn_glue {f g : ℂ → ℂ} (r : ℝ)
    (hf : ContinuousOn f {z | 0 ≤ z.im}) (hg : ContinuousOn g {z | z.im ≤ 0})
    (hmatch : ∀ t : ℝ, |t| < r → f t = g t) :
    ContinuousOn (glue f g) (collarDomain r) := by
  have hp : closure {z : ℂ | 0 ≤ z.im} ⊆ {z | 0 ≤ z.im} :=
    closure_minimal subset_rfl (isClosed_le continuous_const continuous_im)
  have hm : closure {z : ℂ | ¬0 ≤ z.im} ⊆ {z | z.im ≤ 0} :=
    closure_minimal (fun _ hz => le_of_not_ge hz) (isClosed_le continuous_im continuous_const)
  apply ContinuousOn.if
  · intro z hz
    have hfront := hz.2
    rw [frontier_eq_closure_inter_closure] at hfront
    have him : z.im = 0 := le_antisymm (hm hfront.2) (hp hfront.1)
    have hre : |z.re| < r := hz.1.resolve_left (not_not.mpr him)
    have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using him.symm)
    simpa only [he] using hmatch z.re hre
  · exact hf.mono (fun _ hz => hp hz.2)
  · exact hg.mono (fun _ hz => hm hz.2)

/-- Establishes `analyticOnNhd_glue`. -/
theorem analyticOnNhd_glue {f g : ℂ → ℂ} (r : ℝ)
    (hf : ContinuousOn f {z | 0 ≤ z.im}) (hg : ContinuousOn g {z | z.im ≤ 0})
    (haf : AnalyticOnNhd ℂ f {z | 0 < z.im})
    (hag : AnalyticOnNhd ℂ g {z | z.im < 0})
    (hmatch : ∀ t : ℝ, |t| < r → f t = g t) :
    AnalyticOnNhd ℂ (glue f g) (collarDomain r) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_collarDomain r)
  apply differentiableOn_of_off_axis (isOpen_collarDomain r) (continuousOn_glue r hf hg hmatch)
  intro z _ hz
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · apply (hag z hneg).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hneg] with w hw
    exact glue_lower f g w hw
  · apply (haf z hpos).differentiableAt.congr_of_eventuallyEq
    filter_upwards
      [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im).mem_nhds hpos] with w hw
    exact glue_upper f g w hw.le

/-- Establishes `identity_control`. -/
theorem identity_control :
    AnalyticOnNhd ℂ (glue id id) (collarDomain 1) ∧
      glue id id 0 ≠ glue id id 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖glue id id z‖ ≤ 1 := by
  have he : glue id id = id := by funext z; simp [glue]
  rw [he]
  refine ⟨fun _ _ => analyticAt_id, by simp, ?_⟩
  intro z hz
  simpa using hz

/-- Establishes `mismatched_constants_control`. -/
theorem mismatched_constants_control :
    AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) univ ∧
      AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) univ ∧
      ¬ContinuousAt (glue (fun _ => 1) (fun _ => 0)) 0 := by
  refine ⟨fun _ _ => analyticAt_const, fun _ _ => analyticAt_const, ?_⟩
  intro hc
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  let z : ℂ := ((-(δ/2) : ℝ) : ℂ) * I
  have hz : z.im < 0 := by
    simp [z]
    linarith
  have hd : dist z 0 < δ := by
    simp only [dist_zero_right, z, norm_mul, norm_real, norm_I, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have h := hh hd
  rw [glue_lower _ _ z hz] at h
  norm_num [glue] at h

end PhysProof.RealAxisGluing

end
