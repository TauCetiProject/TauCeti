/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.ContDiff
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Parabolic gauge kernels and directional derivatives

This file defines the analytic and weight-harmonic predicates used for vector-valued functions on
the upper half-plane.  It then develops the coordinate derivatives, the parabolic monodromy, and
the matrix kernels `exp (∓2 π i B x)`, together with their first and second derivatives and the
periodicity identities needed for mode extraction.
-/

public section

noncomputable section

open Complex Filter Laplacian Set
open scoped ContDiff Interval Matrix Matrix.Norms.Elementwise UpperHalfPlane

namespace TauCeti.ParabolicFourierODE

variable {ι : Type*} [Fintype ι]

/-- Real analyticity of a vector-valued function on the upper half-plane, expressed in the
native ambient-complex coordinates used by the weight Laplacian. -/
public def IsRealAnalytic (F : ℍ → ι → ℂ) : Prop :=
  AnalyticOnNhd ℝ (F ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet

/-- Characterization of real analyticity in the ambient-complex coordinates. -/
theorem isRealAnalytic_iff {F : ℍ → ι → ℂ} :
    IsRealAnalytic F ↔
      AnalyticOnNhd ℝ (F ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet :=
  Iff.rfl

/-- Real analyticity gives smoothness at every ambient point of positive imaginary part. -/
theorem IsRealAnalytic.contDiffAt {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ ∞ (F ∘ UpperHalfPlane.ofComplex) z :=
  hF.contDiffOn_of_completeSpace.contDiffAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

/-- The actual componentwise native weight-Laplacian equation. -/
public def IsWeightHarmonic (k : ℝ) (F : ℍ → ι → ℂ) : Prop :=
  ∀ i z, UpperHalfPlane.weightLaplacian k (fun τ ↦ F τ i) z = 0

omit [Fintype ι] in
/-- Characterization of the componentwise native weight-Laplacian equation. -/
theorem isWeightHarmonic_iff {k : ℝ} {F : ℍ → ι → ℂ} :
    IsWeightHarmonic k F ↔
      ∀ i z, UpperHalfPlane.weightLaplacian k (fun τ ↦ F τ i) z = 0 :=
  Iff.rfl

/-- Sampling a real-analytic upper-half-plane function at `x + i y` is jointly smooth in
`(y, x)` on the positive-height half-plane. -/
theorem IsRealAnalytic.contDiffOn_sample {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ F (UpperHalfPlane.ofComplex ((p.2 : ℂ) + (p.1 : ℂ) * I)))
      (Ioi 0 ×ˢ (Set.univ : Set ℝ)) := by
  have hmap : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (p.1 : ℂ) * I)
      (Ioi 0 ×ˢ (Set.univ : Set ℝ)) := by
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).contDiffOn
  apply (isRealAnalytic_iff.mp hF).contDiffOn_of_completeSpace.comp hmap
  intro p hp
  simpa [UpperHalfPlane.upperHalfPlaneSet] using hp.1

/-- The native horizontal derivative of the sampled actual function. -/
public def horizontalDerivative (F : ℍ → ι → ℂ) (y x : ℝ) : ι → ℂ :=
  fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) 1

omit [Fintype ι] in
/-- Equation for the native horizontal derivative. -/
theorem horizontalDerivative_def (F : ℍ → ι → ℂ) (y x : ℝ) :
    horizontalDerivative F y x =
      fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) 1 :=
  horizontalDerivative.eq_def F y x

/-- The second native horizontal derivative of the sampled actual function. -/
public def horizontalSecondDerivative (F : ℍ → ι → ℂ) (y x : ℝ) : ι → ℂ :=
  fderiv ℝ
    (fun z : ℂ ↦ fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z 1)
    ((x : ℂ) + (y : ℂ) * I) 1

omit [Fintype ι] in
/-- Equation for the second native horizontal derivative. -/
theorem horizontalSecondDerivative_def (F : ℍ → ι → ℂ) (y x : ℝ) :
    horizontalSecondDerivative F y x =
      fderiv ℝ (fun z : ℂ ↦ fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z 1)
        ((x : ℂ) + (y : ℂ) * I) 1 :=
  horizontalSecondDerivative.eq_def F y x

/-- Real analyticity supplies the horizontal derivative of `x ↦ F(x + i y)` at every
positive height. -/
theorem IsRealAnalytic.hasDerivAt_sample_horizontal {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ F (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * I)))
      (horizontalDerivative F y x) x := by
  have hc := hF.contDiffAt (z := (x : ℂ) + (y : ℂ) * I) (by simpa using hy)
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt
  simpa [horizontalDerivative_def, Complex.mk_eq_add_mul_I] using hd.hasDerivAt_re_slice

/-- Real analyticity supplies the second horizontal derivative along every positive-height
horizontal line. -/
theorem IsRealAnalytic.hasDerivAt_horizontalDerivative {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (horizontalDerivative F y) (horizontalSecondDerivative F y x) x := by
  have hc := hF.contDiffAt (z := (x : ℂ) + (y : ℂ) * I) (by simpa using hy)
  have hd := (hc.hasFDerivAt_fderiv_apply (by simp) 1).differentiableAt.hasFDerivAt
  rw [show horizontalDerivative F y =
    (fun t : ℝ ↦ fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) ((t : ℂ) + (y : ℂ) * I) 1) by
      funext t
      exact horizontalDerivative_def F y t]
  simpa [horizontalSecondDerivative_def, Complex.mk_eq_add_mul_I]
    using hd.hasDerivAt_re_slice

/-- The native vertical derivative of the sampled actual function. -/
public def verticalDerivative (F : ℍ → ι → ℂ) (x y : ℝ) : ι → ℂ :=
  fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) I

omit [Fintype ι] in
/-- Equation for the native vertical derivative. -/
theorem verticalDerivative_def (F : ℍ → ι → ℂ) (x y : ℝ) :
    verticalDerivative F x y =
      fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) I :=
  verticalDerivative.eq_def F x y

/-- The second native vertical derivative of the sampled actual function. -/
public def verticalSecondDerivative (F : ℍ → ι → ℂ) (x y : ℝ) : ι → ℂ :=
  fderiv ℝ
    (fun z : ℂ ↦ fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z I)
    ((x : ℂ) + (y : ℂ) * I) I

omit [Fintype ι] in
/-- Equation for the second native vertical derivative. -/
theorem verticalSecondDerivative_def (F : ℍ → ι → ℂ) (x y : ℝ) :
    verticalSecondDerivative F x y =
      fderiv ℝ (fun z : ℂ ↦ fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z I)
        ((x : ℂ) + (y : ℂ) * I) I :=
  verticalSecondDerivative.eq_def F x y

/-- Real analyticity supplies the vertical derivative of `y ↦ F(x + i y)` at positive
height. -/
theorem IsRealAnalytic.hasDerivAt_sample_vertical {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt
      (fun t : ℝ ↦ F (UpperHalfPlane.ofComplex ((x : ℂ) + (t : ℂ) * I)))
      (verticalDerivative F x y) y := by
  have hc := hF.contDiffAt (z := (x : ℂ) + (y : ℂ) * I) (by simpa using hy)
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt
  simpa [verticalDerivative_def, Complex.mk_eq_add_mul_I] using hd.hasDerivAt_im_slice

/-- Real analyticity supplies the second vertical derivative along every positive-height
vertical line. -/
theorem IsRealAnalytic.hasDerivAt_verticalDerivative {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (verticalDerivative F x) (verticalSecondDerivative F x y) y := by
  have hc := hF.contDiffAt (z := (x : ℂ) + (y : ℂ) * I) (by simpa using hy)
  have hd := (hc.hasFDerivAt_fderiv_apply (by simp) I).differentiableAt.hasFDerivAt
  rw [show verticalDerivative F x =
    (fun t : ℝ ↦ fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (t : ℂ) * I) I) by
      funext t
      exact verticalDerivative_def F x t]
  simpa [verticalSecondDerivative_def, Complex.mk_eq_add_mul_I]
    using hd.hasDerivAt_im_slice

/-- The Laplacian of a sampled component is the sum of its horizontal and vertical second
native derivatives. -/
private theorem IsRealAnalytic.laplacian_apply_eq {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (i : ι) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Δ ((fun τ : ℍ ↦ F τ i) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) =
      horizontalSecondDerivative F y x i + verticalSecondDerivative F x y i := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hcont : ContDiffAt ℝ 2 (F ∘ UpperHalfPlane.ofComplex) z :=
    (hF.contDiffAt (by simpa [z] using hy)).of_le (by simp)
  have hΔvec : Δ (F ∘ UpperHalfPlane.ofComplex) z =
      horizontalSecondDerivative F y x + verticalSecondDerivative F x y := by
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      (hcont.fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by norm_num))]
    rw [horizontalSecondDerivative_def, verticalSecondDerivative_def]
  have hcomp := hcont.laplacian_CLM_comp_left
    (l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)
  have hΔ : Δ ((fun τ : ℍ ↦ F τ i) ∘ UpperHalfPlane.ofComplex) z =
      horizontalSecondDerivative F y x i + verticalSecondDerivative F x y i := by
    -- The conversions identify composition with projection and pointwise addition.
    calc
      _ = (Δ (F ∘ UpperHalfPlane.ofComplex) z) i := by
        convert hcomp using 1 <;> rfl
      _ = (horizontalSecondDerivative F y x + verticalSecondDerivative F x y) i :=
        congrArg (fun u : ι → ℂ ↦ u i) hΔvec
      _ = _ := rfl
  exact hΔ

/-- The native coordinate weight equation before division by the positive height squared. -/
private theorem IsWeightHarmonic.coordinate_eq_mul_sq {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {k : ℝ} (hH : IsWeightHarmonic k F)
    (i : ι) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    -((y : ℂ) ^ 2) *
        (horizontalSecondDerivative F y x i + verticalSecondDerivative F x y i) +
      I * (k : ℂ) * (y : ℂ) *
        (horizontalDerivative F y x i + I * verticalDerivative F x y i) = 0 := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have him : 0 < z.im := by simpa [z] using hy
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [UpperHalfPlane.upperHalfPlaneSet] using him
  have hcont : ContDiffAt ℝ 2 (F ∘ UpperHalfPlane.ofComplex) z :=
    ((isRealAnalytic_iff.mp hF).contDiffOn_of_completeSpace.contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).of_le
        (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hΔ := hF.laplacian_apply_eq i x hy
  have hzero := hH i (UpperHalfPlane.ofComplex z)
  rw [UpperHalfPlane.weightLaplacian_eq_fderiv,
    UpperHalfPlane.hyperbolicLaplacian_apply] at hzero
  simp only [UpperHalfPlane.ofComplex_apply_of_im_pos him] at hzero
  have hzim : z.im = y := by simp [z]
  -- Expose the native weight-Laplacian coordinates before substituting `z.im = y`.
  change -((z.im : ℂ) ^ 2) *
      Δ ((fun τ : ℍ ↦ F τ i) ∘ UpperHalfPlane.ofComplex) z +
    I * (k : ℂ) * (z.im : ℂ) *
      (fderiv ℝ ((fun τ : ℍ ↦ F τ i) ∘ UpperHalfPlane.ofComplex) z 1 +
        I * fderiv ℝ ((fun τ : ℍ ↦ F τ i) ∘ UpperHalfPlane.ofComplex) z I) = 0 at hzero
  rw [hzim] at hzero
  rw [hΔ] at hzero
  -- Normalize the coordinate projection of the composed ambient function for `fderiv_apply`.
  change -((y : ℂ) ^ 2) *
      (horizontalSecondDerivative F y x i + verticalSecondDerivative F x y i) +
    I * (k : ℂ) * (y : ℂ) *
      (fderiv ℝ (fun u : ℂ ↦ (F ∘ UpperHalfPlane.ofComplex) u i) z 1 +
        I * fderiv ℝ (fun u : ℂ ↦ (F ∘ UpperHalfPlane.ofComplex) u i) z I) = 0 at hzero
  rw [fderiv_apply (hcont.differentiableAt (by norm_num))] at hzero
  -- Evaluate the projection map and replace the local coordinate abbreviation.
  change -((y : ℂ) ^ 2) *
      (horizontalSecondDerivative F y x i + verticalSecondDerivative F x y i) +
    I * (k : ℂ) * (y : ℂ) *
      ((fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) 1) i +
        I * (fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) I) i) =
      0 at hzero
  rw [← horizontalDerivative_def F y x, ← verticalDerivative_def F x y] at hzero
  exact hzero

/-- The native weight-Laplacian equation in horizontal and vertical directional derivatives.
The signs here are the source of the two matrix terms in the mode equation. -/
theorem IsWeightHarmonic.coordinate_eq {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    {k : ℝ} (hH : IsWeightHarmonic k F) (i : ι) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    horizontalSecondDerivative F y x i + verticalSecondDerivative F x y i +
      ((k / y : ℝ) : ℂ) * verticalDerivative F x y i -
        I * ((k / y : ℝ) : ℂ) * horizontalDerivative F y x i = 0 := by
  have hzero := hH.coordinate_eq_mul_sq hF i x hy
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  calc
    _ = -((y : ℂ) ^ 2)⁻¹ *
        (-((y : ℂ) ^ 2) *
            (horizontalSecondDerivative F y x i + verticalSecondDerivative F x y i) +
          I * (k : ℂ) * (y : ℂ) *
            (horizontalDerivative F y x i + I * verticalDerivative F x y i)) := by
      field_simp [hyc]
      linear_combination
        ((k : ℂ) * verticalDerivative F x y i) * Complex.I_sq
    _ = 0 := by rw [hzero, mul_zero]

variable [DecidableEq ι]

/-- The prescribed parabolic monodromy `exp (2 π i A)`. -/
public def monodromy (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((2 * (Real.pi : ℂ) * I) • A)

/-- Equation for the prescribed parabolic monodromy. -/
theorem monodromy_def (A : Matrix ι ι ℂ) :
    monodromy A = NormedSpace.exp ((2 * (Real.pi : ℂ) * I) • A) :=
  monodromy.eq_def A

/-- Covariance `F(τ + w) = exp(2 π i A) F(τ)` under a real translation. -/
public def IsParabolicCovariant (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) : Prop :=
  ∀ x y : ℝ, 0 < y →
    F (UpperHalfPlane.ofComplex (((x + w : ℝ) : ℂ) + (y : ℂ) * I)) =
      monodromy A *ᵥ F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))

/-- Characterization of covariance under translation by the cusp width. -/
theorem isParabolicCovariant_iff {w : ℝ} {A : Matrix ι ι ℂ} {F : ℍ → ι → ℂ} :
    IsParabolicCovariant w A F ↔
      ∀ x y : ℝ, 0 < y →
        F (UpperHalfPlane.ofComplex (((x + w : ℝ) : ℂ) + (y : ℂ) * I)) =
          monodromy A *ᵥ F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) :=
  Iff.rfl

/-- Covariance is equivalently expressed through the native real translation action on `ℍ`. -/
theorem isParabolicCovariant_iff_vadd {w : ℝ} {A : Matrix ι ι ℂ} {F : ℍ → ι → ℂ} :
    IsParabolicCovariant w A F ↔ ∀ τ : ℍ, F (w +ᵥ τ) = monodromy A *ᵥ F τ := by
  have hsample (x y : ℝ) (hy : 0 < y) :
      w +ᵥ UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I) =
        UpperHalfPlane.ofComplex (((x + w : ℝ) : ℂ) + (y : ℂ) * I) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos
      (by simpa using hy), UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy)]
    push_cast
    ring
  rw [isParabolicCovariant_iff]
  constructor
  · intro h τ
    have hτ : UpperHalfPlane.ofComplex ((τ.re : ℂ) + (τ.im : ℂ) * I) = τ := by
      rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im,
        Complex.re_add_im, UpperHalfPlane.ofComplex_apply]
    simpa only [← hsample τ.re τ.im τ.im_pos, hτ] using h τ.re τ.im τ.im_pos
  · intro h x y hy
    simpa only [hsample x y hy] using h
      (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))

/-- The shifted frequency matrix `Bₙ = (n I + A) / w`. -/
public def modeMatrix (w : ℝ) (A : Matrix ι ι ℂ) (n : ℤ) : Matrix ι ι ℂ :=
  ((w : ℂ)⁻¹) • ((n : ℂ) • 1 + A)

omit [Fintype ι] in
/-- Equation for the shifted frequency matrix. -/
theorem modeMatrix_def (w : ℝ) (A : Matrix ι ι ℂ) (n : ℤ) :
    modeMatrix w A n = ((w : ℂ)⁻¹) • ((n : ℂ) • 1 + A) :=
  modeMatrix.eq_def w A n

omit [Fintype ι] in
/-- Multiplying the shifted frequency by the cusp width recovers `n I + A`. -/
theorem width_smul_modeMatrix {w : ℝ} (hw : w ≠ 0) (A : Matrix ι ι ℂ) (n : ℤ) :
    (w : ℂ) • modeMatrix w A n = (n : ℂ) • 1 + A := by
  rw [modeMatrix_def, smul_smul]
  simp [hw]

/-- The shifted frequency commutes with its logarithm matrix. -/
theorem modeMatrix_commute (w : ℝ) (A : Matrix ι ι ℂ) (n : ℤ) :
    Commute (modeMatrix w A n) A := by
  rw [modeMatrix_def]
  exact (((Commute.one_left A).smul_left (n : ℂ)).add_left (Commute.refl A)).smul_left
    ((w : ℂ)⁻¹)

/-- The gauge kernel `exp (-2 π i B x)` used to extract a parabolic Fourier mode. -/
public def gaugeKernel (B : Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-2 * (Real.pi : ℂ) * I * (x : ℂ)) • B)

/-- Equation for the negative exponential gauge kernel. -/
theorem gaugeKernel_def (B : Matrix ι ι ℂ) (x : ℝ) :
    gaugeKernel B x = NormedSpace.exp ((-2 * (Real.pi : ℂ) * I * (x : ℂ)) • B) :=
  gaugeKernel.eq_def B x

/-- The exponential gauge commutes with its frequency matrix. -/
theorem gaugeKernel_commute (B : Matrix ι ι ℂ) (x : ℝ) :
    Commute (gaugeKernel B x) B :=
  ((Commute.refl B).smul_left (-2 * (Real.pi : ℂ) * I * (x : ℂ))).exp_left

/-- Splitting a shifted frequency into its scalar Fourier turn and its common matrix gauge. -/
theorem gaugeKernel_modeMatrix_eq (w : ℝ) (A : Matrix ι ι ℂ) (n : ℤ) (x : ℝ) :
    gaugeKernel (modeMatrix w A n) x =
      Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (w : ℂ)) •
        gaugeKernel (modeMatrix w A 0) x := by
  let d : ℂ := -2 * (Real.pi : ℂ) * I * (x : ℂ)
  let s : ℂ := d * (w : ℂ)⁻¹ * (n : ℂ)
  have hsplit : d • modeMatrix w A n =
      s • (1 : Matrix ι ι ℂ) + d • modeMatrix w A 0 := by
    simp only [modeMatrix_def, Int.cast_zero, zero_smul, zero_add]
    dsimp only [s]
    module
  have hcomm : Commute (s • (1 : Matrix ι ι ℂ)) (d • modeMatrix w A 0) :=
    ((Commute.one_left (modeMatrix w A 0)).smul_left s).smul_right d
  rw [gaugeKernel_def, show (-2 * (Real.pi : ℂ) * I * (x : ℂ)) • modeMatrix w A n =
      d • modeMatrix w A n by rfl, hsplit, Matrix.exp_add_of_commute _ _ hcomm,
    Matrix.exp_smul_one, Matrix.smul_mul, Matrix.one_mul]
  have hs : s = -2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (w : ℂ) := by
    dsimp [s, d]
    rw [div_eq_mul_inv]
    ring
  rw [hs, gaugeKernel_def]

/-- The positive exponential factor used to reconstruct the original parabolically covariant
function from its gauged Fourier series. -/
public def modeKernel (B : Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((2 * (Real.pi : ℂ) * I * (x : ℂ)) • B)

/-- Equation for the positive reconstruction kernel. -/
theorem modeKernel_def (B : Matrix ι ι ℂ) (x : ℝ) :
    modeKernel B x = NormedSpace.exp ((2 * (Real.pi : ℂ) * I * (x : ℂ)) • B) :=
  modeKernel.eq_def B x

/-- The reconstruction kernel is the gauge kernel with reversed horizontal coordinate. -/
theorem modeKernel_eq_gaugeKernel_neg (B : Matrix ι ι ℂ) (x : ℝ) :
    modeKernel B x = gaugeKernel B (-x) := by
  rw [modeKernel_def, gaugeKernel_def, Complex.ofReal_neg]
  congr 1
  module

/-- The positive shifted-frequency exponential splits into its scalar Fourier turn and common
zero-mode factor. -/
theorem modeKernel_modeMatrix_eq (w : ℝ) (A : Matrix ι ι ℂ) (n : ℤ) (x : ℝ) :
    modeKernel (modeMatrix w A n) x =
      Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (w : ℂ)) •
        modeKernel (modeMatrix w A 0) x := by
  rw [modeKernel_eq_gaugeKernel_neg, gaugeKernel_modeMatrix_eq,
    ← modeKernel_eq_gaugeKernel_neg]
  congr 2
  rw [Complex.ofReal_neg]
  ring

/-- The positive reconstruction kernel is a left inverse of the negative gauge kernel. -/
@[simp]
theorem modeKernel_mul_gaugeKernel (B : Matrix ι ι ℂ) (x : ℝ) :
    modeKernel B x * gaugeKernel B x = 1 := by
  rw [modeKernel_def, gaugeKernel_def, show (-2 * (Real.pi : ℂ) * I * (x : ℂ)) • B =
      -((2 * (Real.pi : ℂ) * I * (x : ℂ)) • B) by module,
    Matrix.exp_mul_exp_neg]

/-- The gauge kernel is also a left inverse of the reconstruction kernel. -/
@[simp]
theorem gaugeKernel_mul_modeKernel (B : Matrix ι ι ℂ) (x : ℝ) :
    gaugeKernel B x * modeKernel B x = 1 := by
  simpa only [modeKernel_eq_gaugeKernel_neg, neg_neg] using
    modeKernel_mul_gaugeKernel B (-x)

/-- The gauge kernel at the origin is the identity matrix. -/
@[simp]
theorem gaugeKernel_zero (B : Matrix ι ι ℂ) : gaugeKernel B 0 = 1 := by
  simp [gaugeKernel_def]

/-- The reconstruction kernel at the origin is the identity matrix. -/
@[simp]
theorem modeKernel_zero (B : Matrix ι ι ℂ) : modeKernel B 0 = 1 := by
  simp [modeKernel_eq_gaugeKernel_neg]

/-- Over one nonzero cusp width, the gauge cancels the prescribed monodromy exactly. -/
theorem gaugeKernel_add_width_mul_monodromy {w : ℝ} (hw : w ≠ 0)
    (A : Matrix ι ι ℂ) (n : ℤ) (x : ℝ) :
    gaugeKernel (modeMatrix w A n) (x + w) * monodromy A =
      gaugeKernel (modeMatrix w A n) x := by
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let B := modeMatrix w A n
  have hBA : Commute B A := modeMatrix_commute w A n
  have hsplit : (-2 * (Real.pi : ℂ) * I * ((x + w : ℝ) : ℂ)) • B =
      (-c * (x : ℂ)) • B + (-c * (w : ℂ)) • B := by
    dsimp [c]
    push_cast
    module
  have hcancel : (-c * (w : ℂ)) • B + c • A =
      (((-n : ℤ) : ℂ) * c) • (1 : Matrix ι ι ℂ) := by
    calc
      _ = -c • ((w : ℂ) • B) + c • A := by module
      _ = -c • ((n : ℂ) • 1 + A) + c • A := by
        rw [width_smul_modeMatrix hw A n]
      _ = (((-n : ℤ) : ℂ) * c) • (1 : Matrix ι ι ℂ) := by
        push_cast
        module
  have hxx : Commute ((-c * (x : ℂ)) • B) ((-c * (w : ℂ)) • B) :=
    ((Commute.refl B).smul_left _).smul_right _
  have hwA : Commute ((-c * (w : ℂ)) • B) (c • A) :=
    (hBA.smul_left _).smul_right _
  rw [gaugeKernel_def, monodromy_def, hsplit, Matrix.exp_add_of_commute _ _ hxx,
    Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ hwA, hcancel]
  dsimp [c]
  rw [Matrix.exp_int_two_pi_I_smul_one (-n), Matrix.mul_one]
  dsimp [B, gaugeKernel_def]
  congr 2
  ring

/-- Translation by a nonzero width multiplies a reconstruction mode by its monodromy. -/
theorem modeKernel_add_width {w : ℝ} (hw : w ≠ 0) (A : Matrix ι ι ℂ)
    (n : ℤ) (x : ℝ) :
    modeKernel (modeMatrix w A n) (x + w) =
      monodromy A * modeKernel (modeMatrix w A n) x := by
  have h := gaugeKernel_add_width_mul_monodromy hw A n x
  have h' := congrArg (fun M : Matrix ι ι ℂ ↦
    modeKernel (modeMatrix w A n) (x + w) * M *
      modeKernel (modeMatrix w A n) x) h
  have hleft : modeKernel (modeMatrix w A n) (x + w) *
      (gaugeKernel (modeMatrix w A n) (x + w) * monodromy A) = monodromy A := by
    rw [← Matrix.mul_assoc, modeKernel_mul_gaugeKernel, Matrix.one_mul]
  rw [hleft, Matrix.mul_assoc, gaugeKernel_mul_modeKernel, Matrix.mul_one] at h'
  exact h'.symm

/-- The matrix-exponential gauge kernel is a smooth real path. -/
theorem gaugeKernel_contDiff (B : Matrix ι ι ℂ) : ContDiff ℝ ∞ (gaugeKernel B) := by
  have hscalar : ContDiff ℝ ∞ (fun x : ℝ ↦ -2 * (Real.pi : ℂ) * I * (x : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact (hscalar.smul contDiff_const).matrix_exp

/-- The positive reconstruction kernel is a smooth real matrix path. -/
theorem modeKernel_contDiff (B : Matrix ι ι ℂ) : ContDiff ℝ ∞ (modeKernel B) := by
  simpa only [Function.comp_def, ← modeKernel_eq_gaugeKernel_neg] using
    (gaugeKernel_contDiff B).comp contDiff_neg

/-- The matrix velocity of the positive reconstruction path. -/
public def modeVelocity (B : Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  (2 * (Real.pi : ℂ) * I) • (modeKernel B x * B)

/-- Equation for the velocity of the positive reconstruction path. -/
theorem modeVelocity_def (B : Matrix ι ι ℂ) (x : ℝ) :
    modeVelocity B x = (2 * (Real.pi : ℂ) * I) • (modeKernel B x * B) :=
  modeVelocity.eq_def B x

/-- The matrix acceleration of the positive reconstruction path. -/
public def modeAcceleration (B : Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  (2 * (Real.pi : ℂ) * I) ^ 2 • (modeKernel B x * B ^ 2)

/-- Equation for the acceleration of the positive reconstruction path. -/
theorem modeAcceleration_def (B : Matrix ι ι ℂ) (x : ℝ) :
    modeAcceleration B x =
      (2 * (Real.pi : ℂ) * I) ^ 2 • (modeKernel B x * B ^ 2) :=
  modeAcceleration.eq_def B x

/-- The first derivative of every gauge-kernel entry, with the full `-2 π i` factor visible. -/
theorem hasDerivAt_gaugeKernel_apply (B : Matrix ι ι ℂ) (i j : ι) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaugeKernel B t i j)
      ((-2 * (Real.pi : ℂ) * I) * (gaugeKernel B x * B) i j) x := by
  have hinner : HasDerivAt
      (fun t : ℝ ↦ (-2 * (Real.pi : ℂ) * I) * (t : ℂ))
      (-2 * (Real.pi : ℂ) * I) x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-2 * (Real.pi : ℂ) * I)
  have houter := Matrix.hasDerivAt_exp_smul_apply B i j
    ((-2 * (Real.pi : ℂ) * I) * (x : ℂ))
  -- `scomp` inserts scalar multiplication and composition; these normalize definitionally.
  convert houter.scomp x hinner using 4 <;> rfl

/-- Differentiating the gauge velocity exposes the square `B²`; in particular its scalar
factor is `(-2 π i)² = -4 π²`. -/
theorem hasDerivAt_gaugeKernel_velocity_apply (B : Matrix ι ι ℂ) (i j : ι) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (-2 * (Real.pi : ℂ) * I) * (gaugeKernel B t * B) i j)
      ((-2 * (Real.pi : ℂ) * I) ^ 2 * (gaugeKernel B x * B ^ 2) i j) x := by
  let c : ℂ := -2 * (Real.pi : ℂ) * I
  have h := (HasDerivAt.fun_sum fun k (_hk : k ∈ Finset.univ) ↦
    (hasDerivAt_gaugeKernel_apply B i k x).mul_const (B k j)).const_mul c
  convert h using 1
  · funext t
    dsimp [c]
    simp only [Matrix.mul_apply]
  · dsimp [c]
    rw [show B ^ 2 = B * B by simp [pow_two], ← Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    ring

/-- The positive kernel differentiates to its velocity, by reversing the gauge path. -/
theorem hasDerivAt_modeKernel_apply (B : Matrix ι ι ℂ) (i j : ι) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ modeKernel B t i j) (modeVelocity B x i j) x := by
  have h := (hasDerivAt_gaugeKernel_apply B i j (-x)).scomp x ((hasDerivAt_id x).neg)
  have hvalue : (-1 : ℝ) •
      ((-2 * (Real.pi : ℂ) * I) * (gaugeKernel B (-x) * B) i j) =
      modeVelocity B x i j := by
    rw [modeVelocity_def, modeKernel_eq_gaugeKernel_neg]
    simp only [neg_smul, one_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  simpa only [Function.comp_def, id_eq, ← modeKernel_eq_gaugeKernel_neg] using
    h.congr_deriv hvalue

/-- The positive velocity differentiates to its acceleration, by reversing gauge velocity. -/
theorem hasDerivAt_modeVelocity_apply (B : Matrix ι ι ℂ) (i j : ι) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ modeVelocity B t i j) (modeAcceleration B x i j) x := by
  have h := ((hasDerivAt_gaugeKernel_velocity_apply B i j (-x)).scomp x
    ((hasDerivAt_id x).neg)).neg
  have hfun : -(fun t : ℝ ↦
      (-2 * (Real.pi : ℂ) * I) * (gaugeKernel B (-t) * B) i j) =
      (fun t ↦ modeVelocity B t i j) := by
    funext t
    simp only [Pi.neg_apply]
    rw [modeVelocity_def, modeKernel_eq_gaugeKernel_neg]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hvalue : -((-1 : ℝ) •
      ((-2 * (Real.pi : ℂ) * I) ^ 2 * (gaugeKernel B (-x) * B ^ 2) i j)) =
      modeAcceleration B x i j := by
    rw [modeAcceleration_def, modeKernel_eq_gaugeKernel_neg]
    simp only [neg_smul, one_smul, neg_neg, Matrix.smul_apply, smul_eq_mul]
    ring
  simpa only [Function.comp_def, id_eq, hfun] using h.congr_deriv hvalue

/-- The ordinary derivative of a gauge-kernel entry. -/
theorem deriv_gaugeKernel_apply (B : Matrix ι ι ℂ) (i j : ι) (x : ℝ) :
    deriv (fun t : ℝ ↦ gaugeKernel B t i j) x =
      (-2 * (Real.pi : ℂ) * I) * (gaugeKernel B x * B) i j :=
  (hasDerivAt_gaugeKernel_apply B i j x).deriv

/-- The second ordinary derivative of a gauge-kernel entry. -/
theorem second_deriv_gaugeKernel_apply (B : Matrix ι ι ℂ) (i j : ι) (x : ℝ) :
    deriv (deriv fun t : ℝ ↦ gaugeKernel B t i j) x =
      (-2 * (Real.pi : ℂ) * I) ^ 2 * (gaugeKernel B x * B ^ 2) i j := by
  have hderiv : deriv (fun t : ℝ ↦ gaugeKernel B t i j) =
      fun t ↦ (-2 * (Real.pi : ℂ) * I) * (gaugeKernel B t * B) i j := by
    funext t
    exact deriv_gaugeKernel_apply B i j t
  rw [hderiv]
  exact (hasDerivAt_gaugeKernel_velocity_apply B i j x).deriv

/-- The square of the gauge scalar is the negative Laplacian factor. -/
theorem gaugeScalar_sq :
    (-2 * (Real.pi : ℂ) * I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
  rw [pow_two]
  calc
    (-2 * (Real.pi : ℂ) * I) * (-2 * (Real.pi : ℂ) * I) =
        4 * (Real.pi : ℂ) ^ 2 * (I * I) := by ring
    _ = -(4 * (Real.pi : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring

/-- The matrix velocity of the gauge path. -/
public def gaugeVelocity (B : Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  (-2 * (Real.pi : ℂ) * I) • (gaugeKernel B x * B)

/-- Equation for the velocity of the negative gauge path. -/
theorem gaugeVelocity_def (B : Matrix ι ι ℂ) (x : ℝ) :
    gaugeVelocity B x = (-2 * (Real.pi : ℂ) * I) • (gaugeKernel B x * B) :=
  gaugeVelocity.eq_def B x

/-- The matrix acceleration of the gauge path. -/
public def gaugeAcceleration (B : Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  (-2 * (Real.pi : ℂ) * I) ^ 2 • (gaugeKernel B x * B ^ 2)

/-- Equation for the acceleration of the negative gauge path. -/
theorem gaugeAcceleration_def (B : Matrix ι ι ℂ) (x : ℝ) :
    gaugeAcceleration B x =
      (-2 * (Real.pi : ℂ) * I) ^ 2 • (gaugeKernel B x * B ^ 2) :=
  gaugeAcceleration.eq_def B x

/-- Gauge velocity acting on a vector is left multiplication by the frequency matrix after
gauging. -/
theorem gaugeVelocity_mulVec (B : Matrix ι ι ℂ) (x : ℝ) (u : ι → ℂ) :
    gaugeVelocity B x *ᵥ u =
      (-2 * (Real.pi : ℂ) * I) • (B *ᵥ (gaugeKernel B x *ᵥ u)) := by
  simp only [gaugeVelocity_def, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    (gaugeKernel_commute B x).eq]

/-- Gauge acceleration acting on a vector is the square of the same left frequency action. -/
theorem gaugeAcceleration_mulVec (B : Matrix ι ι ℂ) (x : ℝ) (u : ι → ℂ) :
    gaugeAcceleration B x *ᵥ u =
      (-2 * (Real.pi : ℂ) * I) ^ 2 • ((B ^ 2) *ᵥ (gaugeKernel B x *ᵥ u)) := by
  have hcomm : gaugeKernel B x * B ^ 2 = B ^ 2 * gaugeKernel B x :=
    ((gaugeKernel_commute B x).pow_right 2).eq
  simp only [gaugeAcceleration_def, Matrix.smul_mulVec, Matrix.mulVec_mulVec, hcomm]

/-- Product rule for gauging a differentiable vector path. -/
theorem hasDerivAt_gaugeKernel_mulVec {u : ℝ → ι → ℂ} {u' : ι → ℂ}
    (B : Matrix ι ι ℂ) (x : ℝ) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun t ↦ gaugeKernel B t *ᵥ u t)
      (gaugeVelocity B x *ᵥ u x + gaugeKernel B x *ᵥ u') x := by
  apply Matrix.hasDerivAt_mulVec_of_entries (hy := hu)
  intro i j
  simpa only [gaugeVelocity_def, Matrix.smul_apply, smul_eq_mul] using
    hasDerivAt_gaugeKernel_apply B i j x

/-- Product rule for the gauge velocity acting on a differentiable vector path. -/
theorem hasDerivAt_gaugeVelocity_mulVec {u : ℝ → ι → ℂ} {u' : ι → ℂ}
    (B : Matrix ι ι ℂ) (x : ℝ) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun t ↦ gaugeVelocity B t *ᵥ u t)
      (gaugeAcceleration B x *ᵥ u x + gaugeVelocity B x *ᵥ u') x := by
  apply Matrix.hasDerivAt_mulVec_of_entries (hy := hu)
  intro i j
  simpa only [gaugeVelocity_def, gaugeAcceleration_def, Matrix.smul_apply, smul_eq_mul] using
    hasDerivAt_gaugeKernel_velocity_apply B i j x

/-- The gauged value of `F` at `x + i y`; `ofComplex` supplies an irrelevant junk value when
`y ≤ 0`, while all analytic statements below are restricted to `y > 0`. -/
public def gaugeIntegrand (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) : ι → ℂ :=
  gaugeKernel B x *ᵥ F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))

/-- Equation for the gauged integrand. -/
theorem gaugeIntegrand_def (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) :
    gaugeIntegrand B F y x =
      gaugeKernel B x *ᵥ F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) :=
  gaugeIntegrand.eq_def B F y x

/-- The horizontal derivative of the gauged integrand. -/
public def gaugeHorizontalDerivative
    (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) : ι → ℂ :=
  gaugeVelocity B x *ᵥ F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) +
    gaugeKernel B x *ᵥ horizontalDerivative F y x

/-- Equation for the horizontal derivative of the gauged integrand. -/
theorem gaugeHorizontalDerivative_def
    (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) :
    gaugeHorizontalDerivative B F y x =
      gaugeVelocity B x *ᵥ F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) +
        gaugeKernel B x *ᵥ horizontalDerivative F y x :=
  gaugeHorizontalDerivative.eq_def B F y x

/-- The second horizontal derivative of the gauged integrand, with both product-rule cross
terms retained. -/
public def gaugeHorizontalSecondDerivative
    (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) : ι → ℂ :=
  (gaugeAcceleration B x *ᵥ
      F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) +
    gaugeVelocity B x *ᵥ horizontalDerivative F y x) +
  (gaugeVelocity B x *ᵥ horizontalDerivative F y x +
    gaugeKernel B x *ᵥ horizontalSecondDerivative F y x)

/-- Equation for the second horizontal derivative of the gauged integrand. -/
theorem gaugeHorizontalSecondDerivative_def
    (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) :
    gaugeHorizontalSecondDerivative B F y x =
      (gaugeAcceleration B x *ᵥ
          F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) +
        gaugeVelocity B x *ᵥ horizontalDerivative F y x) +
      (gaugeVelocity B x *ᵥ horizontalDerivative F y x +
        gaugeKernel B x *ᵥ horizontalSecondDerivative F y x) :=
  gaugeHorizontalSecondDerivative.eq_def B F y x

/-- Parabolic covariance makes the correctly shifted gauged integrand periodic. -/
theorem IsParabolicCovariant.gaugeIntegrand_add_width {F : ℍ → ι → ℂ}
    {w : ℝ} (hw : w ≠ 0) {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F)
    (n : ℤ) (x y : ℝ) (hy : 0 < y) :
    gaugeIntegrand (modeMatrix w A n) F y (x + w) =
      gaugeIntegrand (modeMatrix w A n) F y x := by
  rw [gaugeIntegrand_def, hcov x y hy, Matrix.mulVec_mulVec,
    gaugeKernel_add_width_mul_monodromy hw A n x, ← gaugeIntegrand_def]

/-- The first vertical derivative of the gauged integrand. -/
public def gaugeVerticalDerivative (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) : ι → ℂ :=
  gaugeKernel B x *ᵥ verticalDerivative F x y

/-- Equation for the first vertical derivative of the gauged integrand. -/
theorem gaugeVerticalDerivative_def
    (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) :
    gaugeVerticalDerivative B F y x = gaugeKernel B x *ᵥ verticalDerivative F x y :=
  gaugeVerticalDerivative.eq_def B F y x

/-- The second vertical derivative of the gauged integrand. -/
public def gaugeVerticalSecondDerivative
    (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) : ι → ℂ :=
  gaugeKernel B x *ᵥ verticalSecondDerivative F x y

/-- Equation for the second vertical derivative of the gauged integrand. -/
theorem gaugeVerticalSecondDerivative_def
    (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y x : ℝ) :
    gaugeVerticalSecondDerivative B F y x =
      gaugeKernel B x *ᵥ verticalSecondDerivative F x y :=
  gaugeVerticalSecondDerivative.eq_def B F y x

/-- The horizontal product rule for the actual gauged integrand. -/
theorem IsRealAnalytic.hasDerivAt_gaugeIntegrand_horizontal {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (gaugeIntegrand B F y)
      (gaugeHorizontalDerivative B F y x) x := by
  rw [show gaugeIntegrand B F y = fun t : ℝ ↦ gaugeKernel B t *ᵥ
      F (UpperHalfPlane.ofComplex ((t : ℂ) + (y : ℂ) * I)) by
        funext t; rw [gaugeIntegrand_def],
    gaugeHorizontalDerivative_def]
  exact hasDerivAt_gaugeKernel_mulVec B x (hF.hasDerivAt_sample_horizontal hy x)

/-- The horizontal derivative of the gauged integrand differentiates once more to the exact
second product-rule expression. -/
theorem IsRealAnalytic.hasDerivAt_gaugeHorizontalDerivative {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (gaugeHorizontalDerivative B F y)
      (gaugeHorizontalSecondDerivative B F y x) x := by
  rw [gaugeHorizontalSecondDerivative_def]
  exact
    (hasDerivAt_gaugeVelocity_mulVec B x (hF.hasDerivAt_sample_horizontal hy x)).add
      (hasDerivAt_gaugeKernel_mulVec B x (hF.hasDerivAt_horizontalDerivative hy x))

/-- The first horizontal derivative of the gauged integrand is periodic as well. -/
theorem IsRealAnalytic.gaugeHorizontalDerivative_add_width {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : w ≠ 0) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) (n : ℤ) (x y : ℝ) (hy : 0 < y) :
    gaugeHorizontalDerivative (modeMatrix w A n) F y (x + w) =
      gaugeHorizontalDerivative (modeMatrix w A n) F y x := by
  have hp : Function.Periodic (gaugeIntegrand (modeMatrix w A n) F y) w :=
    fun t ↦ hcov.gaugeIntegrand_add_width hw n t y hy
  simpa only [(hF.hasDerivAt_gaugeIntegrand_horizontal (modeMatrix w A n) hy
    (x + w)).deriv, (hF.hasDerivAt_gaugeIntegrand_horizontal (modeMatrix w A n) hy x).deriv]
    using hp.deriv x

/-- The second horizontal derivative of a periodic gauged mode is periodic. -/
theorem IsRealAnalytic.gaugeHorizontalSecondDerivative_add_width {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : w ≠ 0) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) (n : ℤ) (x y : ℝ) (hy : 0 < y) :
    gaugeHorizontalSecondDerivative (modeMatrix w A n) F y (x + w) =
      gaugeHorizontalSecondDerivative (modeMatrix w A n) F y x := by
  have hp : Function.Periodic (gaugeHorizontalDerivative (modeMatrix w A n) F y) w :=
    fun t ↦ hF.gaugeHorizontalDerivative_add_width hw hcov n t y hy
  simpa only [(hF.hasDerivAt_gaugeHorizontalDerivative (modeMatrix w A n) hy
    (x + w)).deriv, (hF.hasDerivAt_gaugeHorizontalDerivative (modeMatrix w A n) hy x).deriv]
    using hp.deriv x

/-- The vertical derivative of the actual gauged integrand; the gauge is independent of height. -/
theorem IsRealAnalytic.hasDerivAt_gaugeIntegrand_vertical {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ gaugeIntegrand B F t x)
      (gaugeKernel B x *ᵥ verticalDerivative F x y) y := by
  simpa only [gaugeIntegrand_def] using
    Matrix.hasDerivAt_const_mulVec (gaugeKernel B x) (hF.hasDerivAt_sample_vertical x hy)

/-- The first gauged vertical derivative differentiates to the gauged second vertical
derivative. -/
theorem IsRealAnalytic.hasDerivAt_gaugeVerticalDerivative {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (B : Matrix ι ι ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ gaugeVerticalDerivative B F t x)
      (gaugeVerticalSecondDerivative B F y x) y := by
  simpa only [gaugeVerticalDerivative_def, gaugeVerticalSecondDerivative_def] using
    Matrix.hasDerivAt_const_mulVec (gaugeKernel B x) (hF.hasDerivAt_verticalDerivative x hy)

end TauCeti.ParabolicFourierODE
