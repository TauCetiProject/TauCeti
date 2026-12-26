/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import TauCeti.Analysis.Complex.ForwardTube.RealAxisGluing
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Data.Set.UnionLift

/-! # Real Centered Ball Gluing

Proves multivariable holomorphic overlap uniqueness on real-centered complex coordinate balls
via univariate.

## Implementation Notes

Real agreement only determines holomorphic maps on real-centered balls, as
nonreal_center_control illustrates.
-/

@[expose] public section

noncomputable section
open Set Filter Metric Complex
open scoped Topology

namespace PhysProof.RealCenteredBallGluing

/-- Defines `Space` (Space) in Real Centered Ball Gluing. -/
abbrev Space (n : ℕ) := Fin n → ℂ

/-- Defines `realEmbed` (real Embed) in Real Centered Ball Gluing. -/
def realEmbed {n : ℕ} (x : Fin n → ℝ) : Space n := fun i => (x i : ℂ)
/-- Defines `realPart` (real Part) in Real Centered Ball Gluing. -/
def realPart {n : ℕ} (z : Space n) : Fin n → ℝ := fun i => (z i).re
/-- Defines `imaginaryPart` (imaginary Part) in Real Centered Ball Gluing. -/
def imaginaryPart {n : ℕ} (z : Space n) : Fin n → ℝ := fun i => (z i).im

/-- Establishes `norm_real_projection_sub_le`. -/
theorem norm_real_projection_sub_le {n : ℕ} (z : Space n) (c : Fin n → ℝ) :
    ‖realEmbed (realPart z) - realEmbed c‖ ≤ ‖z - realEmbed c‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := (Complex.abs_re_le_norm (z i - (c i : ℂ))).trans
    (norm_le_pi_norm (z - realEmbed c) i)
  simpa only [realEmbed, realPart, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Complex.sub_re, Complex.ofReal_re] using h

/-- Defines `verticalLine` (vertical Line) in Real Centered Ball Gluing. -/
def verticalLine {n : ℕ} (z : Space n) (w : ℂ) : Space n :=
  realEmbed (realPart z) + w • realEmbed (imaginaryPart z)

/-- Establishes `verticalLine_zero` (vertical Line zero) in Real Centered Ball Gluing. -/
theorem verticalLine_zero {n : ℕ} (z : Space n) :
    verticalLine z 0 = realEmbed (realPart z) := by simp [verticalLine]

/-- Establishes `verticalLine_I` (vertical Line I) in Real Centered Ball Gluing. -/
theorem verticalLine_I {n : ℕ} (z : Space n) : verticalLine z Complex.I = z := by
  ext i
  apply Complex.ext <;> simp [verticalLine, realEmbed, realPart, imaginaryPart, Complex.mul_re,
    Complex.mul_im]

/-- Establishes `verticalLine_real` (vertical Line real) in Real Centered Ball Gluing. -/
theorem verticalLine_real {n : ℕ} (z : Space n) (t : ℝ) :
    verticalLine z (t : ℂ) = realEmbed (realPart z + t • imaginaryPart z) := by
  ext i
  change ((z i).re : ℂ) + (t : ℂ) * ((z i).im : ℂ) =
    (((z i).re + t * (z i).im : ℝ) : ℂ)
  push_cast
  rfl

/-- Establishes `differentiable_verticalLine`. -/
theorem differentiable_verticalLine {n : ℕ} (z : Space n) :
    Differentiable ℂ (verticalLine z) := by
  unfold verticalLine
  fun_prop

/-- Establishes `eqOn_of_real` (eq On of real) in Real Centered Ball Gluing. -/
theorem eqOn_of_real {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (h0 : 0 ∈ U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (he : ∀ t : ℝ, (t : ℂ) ∈ U → f t = g t) : EqOn f g U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  apply hf.eqOn_of_preconnected_of_mem_closure hg hc h0
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht : 0 < min (ε / 2) (r / 2) := lt_min (half_pos hε) (half_pos hr)
  have htr : min (ε / 2) (r / 2) < r :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  refine ⟨((min (ε / 2) (r / 2) : ℝ) : ℂ), ⟨he _ (hball ?_), ?_⟩, ?_⟩
  · simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using htr
  · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
    exact ne_of_gt ht
  · simpa only [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using
      lt_of_le_of_lt (min_le_left (ε / 2) (r / 2)) (half_lt_self hε)

/-- Establishes `upper_boundary_unique` (upper boundary unique) in Real Centered Ball Gluing. -/
theorem upper_boundary_unique {f g : ℂ → ℂ}
    (hf : ContinuousOn f {z | 0 ≤ z.im}) (hg : ContinuousOn g {z | 0 ≤ z.im})
    (haf : AnalyticOnNhd ℂ f {z | 0 < z.im})
    (hag : AnalyticOnNhd ℂ g {z | 0 < z.im})
    (he : ∀ t : ℝ, f t = g t) : EqOn f g {z | 0 ≤ z.im} := by
  let F := RealAxisGluing.glue (fun z => f z - g z) (fun _ => 0)
  have hF : AnalyticOnNhd ℂ F univ := by
    intro z _
    apply RealAxisGluing.analyticOnNhd_glue (|z.re| + 1) (hf.sub hg) continuousOn_const
      (haf.sub hag) (fun _ _ => analyticAt_const) (fun t _ => sub_eq_zero.mpr (he t))
    exact Or.inr (by linarith)
  have hzero : EqOn F (fun _ => 0) univ := by
    apply eqOn_of_real isOpen_univ isPreconnected_univ (mem_univ 0) hF
      (fun _ _ => analyticAt_const)
    intro t _
    simp only [F, RealAxisGluing.glue, Complex.ofReal_im, le_refl, ite_true, he t, sub_self]
  intro z hz
  change 0 ≤ z.im at hz
  have hh := hzero (mem_univ z)
  simpa only [F, RealAxisGluing.glue_upper _ _ _ hz, sub_eq_zero] using hh

/-- Establishes `eqOn_overlap` (eq On overlap) in Real Centered Ball Gluing. -/
theorem eqOn_overlap {n : ℕ} (c d : Fin n → ℝ) (r s : ℝ) {f g : Space n → ℂ}
    (hf : DifferentiableOn ℂ f (ball (realEmbed c) r))
    (hg : DifferentiableOn ℂ g (ball (realEmbed d) s))
    (he : ∀ x : Fin n → ℝ, realEmbed x ∈ ball (realEmbed c) r ∩ ball (realEmbed d) s →
      f (realEmbed x) = g (realEmbed x)) :
    EqOn f g (ball (realEmbed c) r ∩ ball (realEmbed d) s) := by
  let : IsBoundedSMul ℝ ℂ := NormedSpace.toIsBoundedSMul
  let : ContinuousSMul ℝ ℂ := IsBoundedSMul.continuousSMul
  intro z hz
  let S := ball (realEmbed c) r ∩ ball (realEmbed d) s
  let U := verticalLine z ⁻¹' S
  have hS : IsOpen S := isOpen_ball.inter isOpen_ball
  have hU : IsOpen U := hS.preimage (differentiable_verticalLine z).continuous
  have hcS : Convex ℝ S := (convex_ball _ _).inter (convex_ball _ _)
  have hcU : Convex ℝ U := by
    let L : ℂ →L[ℂ] Space n :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (realEmbed (imaginaryPart z))
    exact (hcS.translate_preimage_right (realEmbed (realPart z))).linear_preimage
      (L.restrictScalars ℝ).toLinearMap
  have h0 : (0 : ℂ) ∈ U := by
    change verticalLine z 0 ∈ S
    rw [verticalLine_zero]
    constructor
    · rw [mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_real_projection_sub_le z c) (by simpa [dist_eq_norm] using hz.1)
    · rw [mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_real_projection_sub_le z d) (by simpa [dist_eq_norm] using hz.2)
  have hI : Complex.I ∈ U := by simpa [U, verticalLine_I] using! hz
  have hfa : AnalyticOnNhd ℂ (fun w => f (verticalLine z w)) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    exact ((hf _ hw.1).differentiableAt (isOpen_ball.mem_nhds hw.1)).comp w
      (differentiable_verticalLine z w) |>.differentiableWithinAt
  have hga : AnalyticOnNhd ℂ (fun w => g (verticalLine z w)) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    exact ((hg _ hw.2).differentiableAt (isOpen_ball.mem_nhds hw.2)).comp w
      (differentiable_verticalLine z w) |>.differentiableWithinAt
  have hh := eqOn_of_real hU hcU.isPreconnected h0 hfa hga (fun t ht => by
    rw [verticalLine_real]
    apply he
    change verticalLine z (t : ℂ) ∈ S at ht
    simpa only [verticalLine_real] using ht) hI
  simpa only [verticalLine_I] using hh

section OpenCover
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} (U : ι → Set E) (f : ι → E → ℂ)
variable (hc : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z)

/-- Defines `glued` (glued) in Real Centered Ball Gluing. -/
def glued (z : E) : ℂ := by
  classical
  exact if hz : z ∈ ⋃ i, U i then
    Set.iUnionLift U (fun i x => f i x) hc (⋃ i, U i) subset_rfl ⟨z, hz⟩ else 0

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- Establishes `glued_eq` (glued eq) in Real Centered Ball Gluing. -/
theorem glued_eq {i : ι} {z : E} (hz : z ∈ U i) : glued U f hc z = f i z := by
  classical
  have hu : z ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i, hz⟩
  simp only [glued, hu, ↓reduceDIte]
  exact Set.iUnionLift_of_mem _ hz

/-- Establishes `differentiableOn_glued` (differentiable On glued) in Real Centered Ball Gluing. -/
theorem differentiableOn_glued (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, DifferentiableOn ℂ (f i) (U i)) :
    DifferentiableOn ℂ (glued U f hc) (⋃ i, U i) := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  apply DifferentiableAt.differentiableWithinAt
  apply ((hf i z hi).differentiableAt ((hU i).mem_nhds hi)).congr_of_eventuallyEq
  filter_upwards [(hU i).mem_nhds hi] with w hw
  exact glued_eq U f hc hw

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- Establishes `norm_glued_le` (norm glued le) in Real Centered Ball Gluing. -/
theorem norm_glued_le {C : ℝ} (hb : ∀ i z, z ∈ U i → ‖f i z‖ ≤ C)
    {z : E} (hz : z ∈ ⋃ i, U i) : ‖glued U f hc z‖ ≤ C := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  rw [glued_eq U f hc hi]
  exact hb i z hi

end OpenCover

/-- Establishes `nonconstant_gluing_control`. -/
theorem nonconstant_gluing_control :
    ∃ U : Bool → Set ℂ, ∃ f : Bool → ℂ → ℂ,
      ∃ hc : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z,
      (∀ i, IsOpen (U i)) ∧
      DifferentiableOn ℂ (glued U f hc) (⋃ i, U i) ∧
      (∀ z ∈ ⋃ i, U i, ‖glued U f hc z‖ ≤ 2) ∧
      glued U f hc 0 ≠ glued U f hc 1 := by
  let U : Bool → Set ℂ := fun b => ball (if b then 1 else 0) 1
  let f : Bool → ℂ → ℂ := fun _ z => z
  have hc : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z := by intros; rfl
  refine ⟨U, f, hc, fun _ => isOpen_ball,
    differentiableOn_glued U f hc (fun _ => isOpen_ball)
      (fun _ => differentiable_id.differentiableOn),
    ?_, ?_⟩
  · intro z hz
    apply norm_glued_le U f hc (fun b w hw => ?_) hz
    have hb : ‖w - (if b then (1 : ℂ) else 0)‖ < 1 := by
      simpa only [U, mem_ball, dist_eq_norm] using hw
    have hn : ‖(if b then (1 : ℂ) else 0)‖ ≤ 1 := by cases b <;> simp
    have ht := norm_add_le (w - (if b then (1 : ℂ) else 0))
      (if b then (1 : ℂ) else 0)
    rw [sub_add_cancel] at ht
    change ‖w‖ ≤ 2
    linarith
  · have h0 : (0 : ℂ) ∈ U false := by simp [U]
    have h1 : (1 : ℂ) ∈ U true := by simp [U]
    rw [glued_eq U f hc h0, glued_eq U f hc h1]
    exact zero_ne_one

/-- Establishes `nonreal_center_control` (nonreal center control) in Real Centered Ball Gluing. -/
theorem nonreal_center_control :
    ∃ U : Set (Space 1), IsOpen U ∧ U.Nonempty ∧
      (∀ x : Fin 1 → ℝ, realEmbed x ∉ U) ∧
      DifferentiableOn ℂ (fun _ : Space 1 => (0 : ℂ)) U ∧
      DifferentiableOn ℂ (fun _ : Space 1 => (1 : ℂ)) U ∧
      (∀ x : Fin 1 → ℝ, realEmbed x ∈ U → (0 : ℂ) = 1) ∧ (0 : ℂ) ≠ 1 := by
  let c : Space 1 := fun _ => Complex.I
  let U := ball c (1 / 2)
  have hmiss : ∀ x : Fin 1 → ℝ, realEmbed x ∉ U := by
    intro x hx
    have hn : ‖realEmbed x - c‖ < 1 / 2 := by
      simpa only [U, mem_ball, dist_eq_norm] using hx
    have hi := (Complex.abs_im_le_norm ((realEmbed x - c) 0)).trans
      (norm_le_pi_norm (realEmbed x - c) 0)
    have hlo : (1 : ℝ) ≤ ‖realEmbed x - c‖ := by simpa [realEmbed, c] using hi
    linarith
  refine ⟨U, isOpen_ball, ⟨c, mem_ball_self (by norm_num)⟩, hmiss,
    differentiableOn_const 0, differentiableOn_const 1, ?_, zero_ne_one⟩
  intro x hx
  exact False.elim (hmiss x hx)

end PhysProof.RealCenteredBallGluing

end
