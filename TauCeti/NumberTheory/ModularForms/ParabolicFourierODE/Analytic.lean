/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ParabolicFourierODE.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Matrix
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Analytic control of parabolic Fourier coefficients

This file establishes the joint smoothness, period-boundary cancellation, and integrated
weight-Laplacian identity needed before Fourier recovery.
-/

public section

noncomputable section

open Complex Filter Laplacian MeasureTheory Set
open scoped ContDiff Interval Matrix Matrix.Norms.Elementwise UpperHalfPlane

namespace TauCeti.ParabolicFourierODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem continuous_gaugeVelocity_mulVec {u : ℝ → ι → ℂ}
    (B : Matrix ι ι ℂ) (hg : Continuous (fun x ↦ gaugeKernel B x *ᵥ u x)) :
    Continuous (fun x ↦ gaugeVelocity B x *ᵥ u x) := by
  simp_rw [gaugeVelocity_mulVec]
  exact ((continuous_const : Continuous (fun _ : ℝ ↦ B)).matrix_mulVec hg).const_smul
    (-2 * (Real.pi : ℂ) * I)

private theorem continuous_gaugeAcceleration_mulVec {u : ℝ → ι → ℂ}
    (B : Matrix ι ι ℂ) (hg : Continuous (fun x ↦ gaugeKernel B x *ᵥ u x)) :
    Continuous (fun x ↦ gaugeAcceleration B x *ᵥ u x) := by
  simp_rw [gaugeAcceleration_mulVec]
  exact ((continuous_const : Continuous (fun _ : ℝ ↦ B ^ 2)).matrix_mulVec hg).const_smul
    ((-2 * (Real.pi : ℂ) * I) ^ 2)

/-- At positive height, the first gauged vertical derivative is jointly continuously
differentiable in height and horizontal coordinate. -/
theorem IsRealAnalytic.gaugeVerticalDerivative_contDiffAt {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ gaugeVerticalDerivative B F q.1 q.2) p := by
  let z : ℂ := (p.2 : ℂ) + (p.1 : ℂ) * I
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [z, UpperHalfPlane.upperHalfPlaneSet] using hp
  have hFz : ContDiffAt ℝ ∞ (F ∘ UpperHalfPlane.ofComplex) z :=
    (isRealAnalytic_iff.mp hF).contDiffOn_of_completeSpace.contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hmap : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (q.2 : ℂ) + (q.1 : ℂ) * I) p :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).contDiffAt
  have hv : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ verticalDerivative F q.2 q.1) p := by
    have hD : ContDiffAt ℝ 1
        (fun u : ℂ ↦ fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) u I) z :=
      (hFz.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const : ContDiffAt ℝ 1 (fun _u : ℂ ↦ (I : ℂ)) z)
    rw [show (fun q : ℝ × ℝ ↦ verticalDerivative F q.2 q.1) =
        (fun u : ℂ ↦ fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) u I) ∘
          (fun q : ℝ × ℝ ↦ (q.2 : ℂ) + (q.1 : ℂ) * I) by
      funext q
      rw [verticalDerivative_def]
      rfl]
    exact hD.comp p (hmap.of_le (by norm_num))
  have hk : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ gaugeKernel B q.2) p :=
    ((gaugeKernel_contDiff B).comp contDiff_snd).contDiffAt.of_le (by norm_num)
  simpa only [gaugeVerticalDerivative_def, contDiffWithinAt_univ] using
    (hk.contDiffWithinAt (s := Set.univ)).matrix_mulVec hv.contDiffWithinAt

/-- Real analyticity supplies joint smoothness of the gauged integrand at every horizontal
coordinate and positive height. -/
theorem IsRealAnalytic.gaugeIntegrand_contDiffOn_global {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ gaugeIntegrand B F p.1 p.2)
      (Ioi 0 ×ˢ (Set.univ : Set ℝ)) := by
  have hk : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ gaugeKernel B p.2)
      (Ioi 0 ×ˢ (Set.univ : Set ℝ)) :=
    ((gaugeKernel_contDiff B).comp contDiff_snd).contDiffOn
  have hsample : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ F (UpperHalfPlane.ofComplex ((p.2 : ℂ) + (p.1 : ℂ) * I)))
      (Ioi 0 ×ˢ (Set.univ : Set ℝ)) := hF.contDiffOn_sample
  simpa only [gaugeIntegrand_def] using hk.matrix_mulVec hsample

omit [DecidableEq ι] in
private theorem contDiffOn_horizontalDerivative {g g' : ℝ × ℝ → ι → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ (Set.univ : Set ℝ)))
    (hderiv : ∀ y : ℝ, 0 < y → ∀ x : ℝ,
      HasDerivAt (fun t ↦ g (y, t)) (g' (y, x)) x) :
    ContDiffOn ℝ ∞ g' (Ioi 0 ×ˢ (Set.univ : Set ℝ)) := by
  intro p hp
  have hD := (hg.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).contDiffAt_deriv_snd
    (m := ∞) (by simp)
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun t ↦ g (q.1, t)) q.2) =ᶠ[nhds p] g' := by
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds hp] with q hq
    exact (hderiv q.1 hq.1 q.2).deriv
  exact (hD.congr_of_eventuallyEq heq.symm).contDiffWithinAt

/-- The first horizontal derivative of the gauge is jointly smooth at positive height. -/
theorem IsRealAnalytic.gaugeHorizontalDerivative_contDiffOn_global {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ gaugeHorizontalDerivative B F p.1 p.2)
      (Ioi 0 ×ˢ (Set.univ : Set ℝ)) :=
  contDiffOn_horizontalDerivative (hF.gaugeIntegrand_contDiffOn_global B)
    (fun _ hy x ↦ hF.hasDerivAt_gaugeIntegrand_horizontal B hy x)

/-- The second horizontal derivative of the gauge is jointly smooth at positive height. -/
theorem IsRealAnalytic.gaugeHorizontalSecondDerivative_contDiffOn_global {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ gaugeHorizontalSecondDerivative B F p.1 p.2)
      (Ioi 0 ×ˢ (Set.univ : Set ℝ)) :=
  contDiffOn_horizontalDerivative (hF.gaugeHorizontalDerivative_contDiffOn_global B)
    (fun _ hy x ↦ hF.hasDerivAt_gaugeHorizontalDerivative B hy x)

/-- At a fixed positive height, the gauged integrand is a smooth horizontal path. -/
theorem IsRealAnalytic.gaugeIntegrand_contDiff {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ ∞ (gaugeIntegrand B F y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((hF.gaugeIntegrand_contDiffOn_global B).contDiffAt (x := (y, x))
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hy, Set.mem_univ x⟩)).uncurry_left

/-- At a fixed positive height, the first horizontal derivative of the gauged integrand is a
smooth path. -/
theorem IsRealAnalytic.gaugeHorizontalDerivative_contDiff {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ ∞ (gaugeHorizontalDerivative B F y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((hF.gaugeHorizontalDerivative_contDiffOn_global B).contDiffAt (x := (y, x))
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hy, Set.mem_univ x⟩)).uncurry_left

/-- At a fixed positive height, the second horizontal derivative of the gauged integrand is a
smooth path. -/
theorem IsRealAnalytic.gaugeHorizontalSecondDerivative_contDiff {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ ∞ (gaugeHorizontalSecondDerivative B F y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((hF.gaugeHorizontalSecondDerivative_contDiffOn_global B).contDiffAt (x := (y, x))
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hy, Set.mem_univ x⟩)).uncurry_left

/-- At a fixed positive height, the second horizontal derivative of the gauged integrand is a
continuous path. -/
theorem IsRealAnalytic.gaugeHorizontalSecondDerivative_continuous {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    Continuous (gaugeHorizontalSecondDerivative B F y) :=
  (hF.gaugeHorizontalSecondDerivative_contDiff B hy).continuous

/-- At fixed positive height, the gauge kernel applied to the first native horizontal derivative
is continuous. -/
theorem IsRealAnalytic.continuous_gaugeKernel_mulVec_horizontalDerivative {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x ↦ gaugeKernel B x *ᵥ horizontalDerivative F y x) := by
  have hg := (hF.gaugeIntegrand_contDiff B hy).continuous
  let v : ℝ → ι → ℂ := fun x ↦ gaugeVelocity B x *ᵥ
    F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))
  have hv : Continuous v := continuous_gaugeVelocity_mulVec B
    (hg.congr (gaugeIntegrand_def B F y))
  have heq : (fun x ↦ gaugeKernel B x *ᵥ horizontalDerivative F y x) =
      fun x ↦ gaugeHorizontalDerivative B F y x - v x := by
    funext x
    simp only [v, gaugeHorizontalDerivative_def, add_sub_cancel_left]
  rw [heq]
  exact (hF.gaugeHorizontalDerivative_contDiff B hy).continuous.sub hv

/-- At fixed positive height, the gauge kernel applied to the second native horizontal derivative
is continuous. -/
theorem IsRealAnalytic.continuous_gaugeKernel_mulVec_horizontalSecondDerivative
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x ↦ gaugeKernel B x *ᵥ horizontalSecondDerivative F y x) := by
  have hg := (hF.gaugeIntegrand_contDiff B hy).continuous
  have hH1 := hF.continuous_gaugeKernel_mulVec_horizontalDerivative B hy
  let a : ℝ → ι → ℂ := fun x ↦ gaugeAcceleration B x *ᵥ
    F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))
  have ha : Continuous a := continuous_gaugeAcceleration_mulVec B
    (hg.congr (gaugeIntegrand_def B F y))
  let q : ℝ → ι → ℂ := fun x ↦
    gaugeVelocity B x *ᵥ horizontalDerivative F y x
  have hq : Continuous q := continuous_gaugeVelocity_mulVec B hH1
  have heq : (fun x ↦ gaugeKernel B x *ᵥ horizontalSecondDerivative F y x) =
      fun x ↦ gaugeHorizontalSecondDerivative B F y x - (a x + q x) - q x := by
    funext x
    simp only [a, q, gaugeHorizontalSecondDerivative_def, add_sub_cancel_left]
  rw [heq]
  exact (hF.gaugeHorizontalSecondDerivative_continuous B hy).sub (ha.add hq) |>.sub hq

/-- The first horizontal derivative of a periodic gauged mode has zero period integral. -/
theorem IsRealAnalytic.integral_gaugeHorizontalDerivative_eq_zero {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : w ≠ 0) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..w, gaugeHorizontalDerivative (modeMatrix w A n) F y x = 0 := by
  let B := modeMatrix w A n
  have hc := (hF.gaugeHorizontalDerivative_contDiff B hy).continuous
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := w)
    (f := gaugeIntegrand B F y) (f' := gaugeHorizontalDerivative B F y)
    (fun x _hx ↦ hF.hasDerivAt_gaugeIntegrand_horizontal B hy x)
    (hc.intervalIntegrable 0 w)
  rw [show gaugeIntegrand B F y w = gaugeIntegrand B F y 0 by
    simpa only [zero_add] using hcov.gaugeIntegrand_add_width hw n 0 y hy] at hftc
  simpa using hftc

/-- Integrating a gauge velocity action commutes with its constant matrix action. -/
theorem integral_gaugeVelocity_mulVec (B : Matrix ι ι ℂ) (u : ℝ → ι → ℂ)
    {a b : ℝ} (hu : IntervalIntegrable (fun x ↦ gaugeKernel B x *ᵥ u x)
      MeasureTheory.volume a b) :
    (∫ x in a..b, gaugeVelocity B x *ᵥ u x) =
      (-2 * (Real.pi : ℂ) * I) • (B *ᵥ ∫ x in a..b, gaugeKernel B x *ᵥ u x) := by
  simp_rw [gaugeVelocity_mulVec]
  rw [intervalIntegral.integral_smul, Matrix.intervalIntegral_const_mulVec B hu]

/-- Integrating a gauge acceleration action commutes with its constant square-matrix action. -/
theorem integral_gaugeAcceleration_mulVec (B : Matrix ι ι ℂ) (u : ℝ → ι → ℂ)
    {a b : ℝ} (hu : IntervalIntegrable (fun x ↦ gaugeKernel B x *ᵥ u x)
      MeasureTheory.volume a b) :
    (∫ x in a..b, gaugeAcceleration B x *ᵥ u x) =
      (-2 * (Real.pi : ℂ) * I) ^ 2 •
        (B ^ 2 *ᵥ ∫ x in a..b, gaugeKernel B x *ᵥ u x) := by
  simp_rw [gaugeAcceleration_mulVec]
  rw [intervalIntegral.integral_smul, Matrix.intervalIntegral_const_mulVec (B ^ 2) hu]

/-- Integrating the gauge-weighted horizontal derivative gives `2 π i` times the mode matrix
applied to the integral of the gauged function. -/
theorem IsRealAnalytic.integral_gaugeKernel_mulVec_horizontalDerivative {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : w ≠ 0) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..w,
        gaugeKernel (modeMatrix w A n) x *ᵥ horizontalDerivative F y x) =
      (2 * (Real.pi : ℂ) * I) •
        (modeMatrix w A n *ᵥ
          ∫ x in (0 : ℝ)..w, gaugeIntegrand (modeMatrix w A n) F y x) := by
  let B := modeMatrix w A n
  let c : ℂ := -2 * (Real.pi : ℂ) * I
  let v : ℝ → ι → ℂ := fun x ↦ gaugeVelocity B x *ᵥ
    F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))
  let r : ℝ → ι → ℂ := fun x ↦ gaugeKernel B x *ᵥ horizontalDerivative F y x
  have hg := hF.gaugeIntegrand_contDiff B hy
  have hgI : IntervalIntegrable (gaugeIntegrand B F y) MeasureTheory.volume 0 w :=
    hg.continuous.intervalIntegrable 0 w
  have hv : IntervalIntegrable v MeasureTheory.volume 0 w :=
    (continuous_gaugeVelocity_mulVec B
      (hg.continuous.congr (gaugeIntegrand_def B F y))).intervalIntegrable 0 w
  have hr : IntervalIntegrable r MeasureTheory.volume 0 w :=
    (hF.continuous_gaugeKernel_mulVec_horizontalDerivative B hy).intervalIntegrable 0 w
  have hvIntegral : (∫ x in (0 : ℝ)..w, v x) =
      c • (B *ᵥ ∫ x in (0 : ℝ)..w, gaugeIntegrand B F y x) := by
    simpa only [v, c, gaugeIntegrand_def] using
      integral_gaugeVelocity_mulVec B
        (fun x : ℝ ↦ F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)))
        (by simpa only [funext (gaugeIntegrand_def B F y)] using hgI)
  have hzero : (∫ x in (0 : ℝ)..w, v x + r x) = 0 := by
    -- Split the defining equation into its kernel-velocity and sampled-derivative summands.
    simpa only [gaugeHorizontalDerivative_def, v, r] using
      hF.integral_gaugeHorizontalDerivative_eq_zero hw hcov n hy
  rw [intervalIntegral.integral_add hv hr, hvIntegral] at hzero
  -- The public target is the integral of the locally named remainder `r`.
  change (∫ x in (0 : ℝ)..w, r x) = _
  calc
    _ = -(c • (B *ᵥ ∫ x in (0 : ℝ)..w, gaugeIntegrand B F y x)) :=
      eq_neg_of_add_eq_zero_right hzero
    _ = (2 * (Real.pi : ℂ) * I) •
        (B *ᵥ ∫ x in (0 : ℝ)..w, gaugeIntegrand B F y x) := by
      dsimp [c]
      module

/-- The second horizontal derivative of a periodic gauged mode also has zero period integral. -/
theorem IsRealAnalytic.integral_gaugeHorizontalSecondDerivative_eq_zero {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : w ≠ 0) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..w, gaugeHorizontalSecondDerivative (modeMatrix w A n) F y x = 0 := by
  let B := modeMatrix w A n
  have hc := hF.gaugeHorizontalSecondDerivative_continuous B hy
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := w)
    (f := gaugeHorizontalDerivative B F y)
    (f' := gaugeHorizontalSecondDerivative B F y)
    (fun x _hx ↦ hF.hasDerivAt_gaugeHorizontalDerivative B hy x)
    (hc.intervalIntegrable 0 w)
  rw [show gaugeHorizontalDerivative B F y w = gaugeHorizontalDerivative B F y 0 by
    simpa only [zero_add] using hF.gaugeHorizontalDerivative_add_width hw hcov n 0 y hy] at hftc
  simpa using hftc

/-- Integrating the gauge-weighted second horizontal derivative gives `−4 π²` times the square
of the mode matrix applied to the integral of the gauged function. -/
theorem IsRealAnalytic.integral_gaugeKernel_mulVec_horizontalSecondDerivative
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : w ≠ 0)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..w,
        gaugeKernel (modeMatrix w A n) x *ᵥ horizontalSecondDerivative F y x) =
      (-(4 * (Real.pi : ℂ) ^ 2)) •
        ((modeMatrix w A n) ^ 2 *ᵥ
          ∫ x in (0 : ℝ)..w, gaugeIntegrand (modeMatrix w A n) F y x) := by
  let B := modeMatrix w A n
  let c : ℂ := -2 * (Real.pi : ℂ) * I
  let g : ℝ → ι → ℂ := gaugeIntegrand B F y
  let d : ℝ → ι → ℂ := fun x ↦ gaugeKernel B x *ᵥ horizontalDerivative F y x
  let s : ℝ → ι → ℂ := fun x ↦ gaugeKernel B x *ᵥ horizontalSecondDerivative F y x
  let a : ℝ → ι → ℂ := fun x ↦ gaugeAcceleration B x *ᵥ
    F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))
  let q : ℝ → ι → ℂ := fun x ↦ gaugeVelocity B x *ᵥ horizontalDerivative F y x
  have hg := hF.gaugeIntegrand_contDiff B hy
  have hgI : IntervalIntegrable g MeasureTheory.volume 0 w :=
    hg.continuous.intervalIntegrable 0 w
  have hd : Continuous d := hF.continuous_gaugeKernel_mulVec_horizontalDerivative B hy
  have ha : Continuous a := continuous_gaugeAcceleration_mulVec B
    (hg.continuous.congr (gaugeIntegrand_def B F y))
  have hq : Continuous q := continuous_gaugeVelocity_mulVec B hd
  have hs : Continuous s := by
    simpa only [s] using hF.continuous_gaugeKernel_mulVec_horizontalSecondDerivative B hy
  have hdIntegral : (∫ x in (0 : ℝ)..w, d x) =
      (2 * (Real.pi : ℂ) * I) • (B *ᵥ ∫ x in (0 : ℝ)..w, g x) :=
    hF.integral_gaugeKernel_mulVec_horizontalDerivative hw hcov n hy
  have haIntegral : (∫ x in (0 : ℝ)..w, a x) =
      c ^ 2 • (B ^ 2 *ᵥ ∫ x in (0 : ℝ)..w, g x) := by
    simpa only [a, c, g, gaugeIntegrand_def] using
      integral_gaugeAcceleration_mulVec B
        (fun x : ℝ ↦ F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)))
        (by simpa only [g, funext (gaugeIntegrand_def B F y)] using hgI)
  have hqIntegral : (∫ x in (0 : ℝ)..w, q x) =
      -(c ^ 2 • (B ^ 2 *ᵥ ∫ x in (0 : ℝ)..w, g x)) := by
    rw [integral_gaugeVelocity_mulVec B _ (hd.intervalIntegrable 0 w), hdIntegral]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_two]
    dsimp [c]
    module
  have hzero : (∫ x in (0 : ℝ)..w, (a x + q x) + (q x + s x)) = 0 := by
    simpa only [gaugeHorizontalSecondDerivative_def, a, q, s] using
      hF.integral_gaugeHorizontalSecondDerivative_eq_zero hw hcov n hy
  rw [intervalIntegral.integral_add
      ((ha.intervalIntegrable 0 w).add (hq.intervalIntegrable 0 w))
      ((hq.intervalIntegrable 0 w).add (hs.intervalIntegrable 0 w)),
    intervalIntegral.integral_add (ha.intervalIntegrable 0 w)
      (hq.intervalIntegrable 0 w),
    intervalIntegral.integral_add (hq.intervalIntegrable 0 w)
      (hs.intervalIntegrable 0 w),
    haIntegral, hqIntegral] at hzero
  change (∫ x in (0 : ℝ)..w, s x) = _
  calc
    _ = c ^ 2 • (B ^ 2 *ᵥ ∫ x in (0 : ℝ)..w, g x) := by
      simp only [add_neg_cancel, zero_add] at hzero
      simpa using eq_neg_of_add_eq_zero_right hzero
    _ = (-(4 * (Real.pi : ℂ) ^ 2)) •
        (B ^ 2 *ᵥ ∫ x in (0 : ℝ)..w, g x) := by rw [gaugeScalar_sq]

omit [DecidableEq ι] in
/-- Splitting a continuous four-term vector identity commutes with its period integral. -/
private theorem integral_add_add_smul_sub_smul {H1 H2 V1 V2 : ℝ → ι → ℂ}
    (hH1 : Continuous H1) (hH2 : Continuous H2) (hV1 : Continuous V1)
    (hV2 : Continuous V2) (α β : ℂ) (w : ℝ) :
    ((∫ x in (0 : ℝ)..w, H2 x) + (∫ x in (0 : ℝ)..w, V2 x) +
        α • ∫ x in (0 : ℝ)..w, V1 x) - β • ∫ x in (0 : ℝ)..w, H1 x =
      ∫ x in (0 : ℝ)..w, H2 x + V2 x + α • V1 x - β • H1 x := by
  rw [intervalIntegral.integral_sub
    (f := fun x ↦ H2 x + V2 x + α • V1 x) (g := fun x ↦ β • H1 x)
    (((hH2.add hV2).add (hV1.const_smul α)).intervalIntegrable 0 w)
    ((hH1.const_smul β).intervalIntegrable 0 w),
    intervalIntegral.integral_add
      (f := fun x ↦ H2 x + V2 x) (g := fun x ↦ α • V1 x)
      ((hH2.add hV2).intervalIntegrable 0 w)
      ((hV1.const_smul α).intervalIntegrable 0 w),
    intervalIntegral.integral_add (hH2.intervalIntegrable 0 w) (hV2.intervalIntegrable 0 w),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]

/-- Gauging the coordinate weight equation preserves its zero right-hand side. -/
theorem IsWeightHarmonic.gauge_coordinate_eq {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    {k : ℝ} (hH : IsWeightHarmonic k F) (B : Matrix ι ι ℂ) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    gaugeKernel B x *ᵥ horizontalSecondDerivative F y x +
      gaugeVerticalSecondDerivative B F y x +
      ((k / y : ℝ) : ℂ) • gaugeVerticalDerivative B F y x -
      (I * ((k / y : ℝ) : ℂ)) • (gaugeKernel B x *ᵥ horizontalDerivative F y x) = 0 := by
  have hvect : horizontalSecondDerivative F y x + verticalSecondDerivative F x y +
      ((k / y : ℝ) : ℂ) • verticalDerivative F x y -
      (I * ((k / y : ℝ) : ℂ)) • horizontalDerivative F y x = (0 : ι → ℂ) := by
    ext i
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      mul_assoc] using hH.coordinate_eq hF i x hy
  simpa only [gaugeVerticalDerivative_def, gaugeVerticalSecondDerivative_def,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero] using
    congrArg (fun u : ι → ℂ ↦ gaugeKernel B x *ᵥ u) hvect

/-- Integrating the native coordinate Laplacian equation over a gauged period gives the exact
unnormalized matrix mode equation. -/
theorem IsRealAnalytic.integral_coordinate_eq {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : w ≠ 0) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) {k : ℝ} (hH : IsWeightHarmonic k F)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..w,
        gaugeVerticalSecondDerivative (modeMatrix w A n) F y x) +
      ((k / y : ℝ) : ℂ) •
        (∫ x in (0 : ℝ)..w, gaugeVerticalDerivative (modeMatrix w A n) F y x) +
      (((2 * (Real.pi : ℂ) * k / y) • modeMatrix w A n -
          (4 * (Real.pi : ℂ) ^ 2) • ((modeMatrix w A n) ^ 2)) *ᵥ
        ∫ x in (0 : ℝ)..w, gaugeIntegrand (modeMatrix w A n) F y x) = 0 := by
  let B := modeMatrix w A n
  let α : ℂ := ((k / y : ℝ) : ℂ)
  let β : ℂ := I * α
  let H1 : ℝ → ι → ℂ := fun x ↦ gaugeKernel B x *ᵥ horizontalDerivative F y x
  let H2 : ℝ → ι → ℂ := fun x ↦ gaugeKernel B x *ᵥ horizontalSecondDerivative F y x
  let V1 : ℝ → ι → ℂ := gaugeVerticalDerivative B F y
  let V2 : ℝ → ι → ℂ := gaugeVerticalSecondDerivative B F y
  have hH1 : Continuous H1 := by
    simpa only [H1] using hF.continuous_gaugeKernel_mulVec_horizontalDerivative B hy
  have hH2 : Continuous H2 := by
    simpa only [H2] using hF.continuous_gaugeKernel_mulVec_horizontalSecondDerivative B hy
  have hV1 : Continuous V1 := by
    rw [continuous_iff_continuousAt]
    intro x
    have hjoint := hF.gaugeVerticalDerivative_contDiffAt B (p := (y, x)) hy
    exact hjoint.uncurry_left.continuousAt
  have hcoord (x : ℝ) : H2 x + V2 x + α • V1 x - β • H1 x = 0 :=
    hH.gauge_coordinate_eq hF B x hy
  have hV2Eq : V2 = fun x ↦ -H2 x - α • V1 x + β • H1 x := by
    funext x i
    have hx := congrFun (hcoord x) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at hx ⊢
    linear_combination hx
  have hV2 : Continuous V2 := by
    rw [hV2Eq]
    exact hH2.neg.sub (hV1.const_smul α) |>.add (hH1.const_smul β)
  have hzero : (∫ x in (0 : ℝ)..w, H2 x + V2 x + α • V1 x - β • H1 x) = 0 := by
    rw [intervalIntegral.integral_congr fun x _hx ↦ hcoord x,
      intervalIntegral.integral_zero]
  have hzero' :
      ((∫ x in (0 : ℝ)..w, H2 x) + (∫ x in (0 : ℝ)..w, V2 x) +
          α • ∫ x in (0 : ℝ)..w, V1 x) - β • ∫ x in (0 : ℝ)..w, H1 x = 0 :=
    (integral_add_add_smul_sub_smul hH1 hH2 hV1 hV2 α β w).trans hzero
  rw [hF.integral_gaugeKernel_mulVec_horizontalSecondDerivative hw hcov n hy,
    hF.integral_gaugeKernel_mulVec_horizontalDerivative hw hcov n hy] at hzero'
  -- Unfold the local names in the public target before normalizing its matrix coefficients.
  dsimp [B, α, β] at hzero' ⊢
  push_cast at hzero' ⊢
  ext i
  -- The following simp set reduces the vector identity componentwise and exposes coercions.
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hzero' ⊢
  have hz := congrFun hzero' i
  dsimp [V1, V2, B] at hz
  simp only [Pi.zero_apply, Complex.real_smul] at hz ⊢
  linear_combination hz +
    (2 * (Real.pi : ℂ) * (k : ℂ) / (y : ℂ) *
      (modeMatrix w A n *ᵥ ∫ x in (0 : ℝ)..w,
        gaugeIntegrand (modeMatrix w A n) F y x) i) * Complex.I_sq

end TauCeti.ParabolicFourierODE
