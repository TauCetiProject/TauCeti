/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.Trace.Normalized
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Resolvent.DilationTrace
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Integrability and signs of Hermitian resolvent traces

At a fixed nonreal spectral parameter, the resolvent norm bound gives integrability of the
resolvent, its entries and their pairwise products, its trace and normalized trace, and the
resolvent weighted by either trace for continuous Hermitian families under finite measures.

In positive dimension, the normalized Hermitian resolvent trace has positive imaginary part
in the upper half-plane, as does its integral under a nonzero finite measure. At an imaginary
shift the mean normalized dilation resolvent trace has zero real part.
-/

public section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- At a fixed nonreal spectral parameter, the resolvent of a continuous Hermitian
family is integrable with respect to any finite measure. -/
theorem Continuous.integrable_inv_sub_smul_one {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) : Integrable (fun x ↦ (H x - z • 1)⁻¹) ρ :=
  Integrable.of_bound (hc.matrix_inv_sub_smul_one hH hz).aestronglyMeasurable _
    (.of_forall fun x ↦ (hH x).l2_opNorm_inv_sub_smul_one_le hz)

/-- At a nonreal spectral parameter, each resolvent entry of a continuous Hermitian family
is integrable with respect to a finite measure. -/
theorem Continuous.integrable_inv_sub_smul_one_apply {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) (i j : n) :
    Integrable (fun x ↦ (H x - z • 1)⁻¹ i j) ρ := by
  simpa only [LinearMap.coe_toContinuousLinearMap', entryLinearMap_apply] using
    (entryLinearMap 𝕜 𝕜 i j).toContinuousLinearMap.integrable_comp
      (hc.integrable_inv_sub_smul_one hH hz)

/-- The product of any two entries of the resolvent of a continuous Hermitian family at a
nonreal spectral parameter is integrable with respect to a finite measure. -/
theorem Continuous.integrable_inv_sub_smul_one_apply_mul_apply {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) (i j k l : n) :
    Integrable (fun x ↦ (H x - z • 1)⁻¹ i j * (H x - z • 1)⁻¹ k l) ρ := by
  have hR := hc.matrix_inv_sub_smul_one hH hz
  refine (hc.integrable_inv_sub_smul_one_apply hH hz i j).mul_bdd (c := |RCLike.im z|⁻¹)
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ ?_)
  exact (((H x - z • 1)⁻¹).norm_apply_le_l2_opNorm k l).trans
    ((hH x).l2_opNorm_inv_sub_smul_one_le hz)

/-- At a fixed nonreal spectral parameter, the resolvent trace of a continuous Hermitian
family is integrable with respect to any finite measure. -/
theorem Continuous.integrable_trace_inv_sub_smul_one {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) : Integrable (fun x ↦ (H x - z • 1)⁻¹.trace) ρ := by
  simpa only [LinearMap.coe_toContinuousLinearMap', traceLinearMap_apply] using
    (traceLinearMap n 𝕜 𝕜).toContinuousLinearMap.integrable_comp
      (hc.integrable_inv_sub_smul_one hH hz)

/-- The trace times the resolvent of a continuous Hermitian family is integrable at any
nonreal spectral parameter under a finite measure. -/
theorem Continuous.integrable_trace_smul_inv_sub_smul_one {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    Integrable (fun x ↦ (H x - z • 1)⁻¹.trace • (H x - z • 1)⁻¹) ρ :=
  (hc.integrable_trace_inv_sub_smul_one hH hz).smul_bdd |RCLike.im z|⁻¹
    (hc.matrix_inv_sub_smul_one hH hz).aestronglyMeasurable
    (.of_forall fun x ↦ (hH x).l2_opNorm_inv_sub_smul_one_le hz)

/-- The normalized resolvent trace of a continuous Hermitian family is integrable at any
nonreal spectral parameter under a finite measure. -/
theorem Continuous.integrable_normalizedTraceCLM_inv_sub_smul_one {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    Integrable (fun x ↦ normalizedTraceCLM (H x - z • 1)⁻¹) ρ :=
  (@normalizedTraceCLM n 𝕜 _ _).integrable_comp (hc.integrable_inv_sub_smul_one hH hz)

/-- The resolvent of a continuous Hermitian family weighted by its normalized trace is
integrable at any nonreal spectral parameter under a finite measure. -/
theorem Continuous.integrable_normalizedTraceCLM_smul_inv_sub_smul_one {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    Integrable (fun x ↦ normalizedTraceCLM (H x - z • 1)⁻¹ • (H x - z • 1)⁻¹) ρ := by
  simpa only [normalizedTraceCLM_apply, smul_smul] using
    (hc.integrable_trace_smul_inv_sub_smul_one hH hz).fun_smul (Fintype.card n : 𝕜)⁻¹

/-- The normalized trace of a Hermitian resolvent in positive dimension has positive imaginary
part at every spectral parameter in the upper half-plane. -/
theorem Matrix.IsHermitian.im_normalizedTraceCLM_inv_sub_smul_one_pos {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    0 < (normalizedTraceCLM (H - z • 1)⁻¹).im := by
  have hcard : (Fintype.card n : ℂ)⁻¹ = Complex.ofReal (Fintype.card n : ℝ)⁻¹ := by simp
  rw [normalizedTraceCLM_apply, hcard, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  refine mul_pos (by positivity) ?_
  simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  exact Finset.sum_pos (fun i _ ↦ hH.im_inv_sub_smul_one_apply_self_pos hz i) Finset.univ_nonempty

/-- The integral of the normalized resolvent trace of a continuous Hermitian family in positive
dimension has positive imaginary part in the upper half-plane under a nonzero finite measure. -/
theorem Continuous.im_integral_normalizedTraceCLM_inv_sub_smul_one_pos {X n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] [NeZero ρ]
    {H : X → Matrix n n ℂ} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    0 < (∫ x, normalizedTraceCLM (H x - z • 1)⁻¹ ∂ρ).im := by
  let t x := normalizedTraceCLM (H x - z • 1)⁻¹
  have ht : Integrable t ρ := hc.integrable_normalizedTraceCLM_inv_sub_smul_one hH hz.ne'
  have hp (x) : 0 < (t x).im := (hH x).im_normalizedTraceCLM_inv_sub_smul_one_pos hz
  have hi : Integrable (fun x ↦ (t x).im) ρ := by
    simpa only [Complex.imCLM_apply] using Complex.imCLM.integrable_comp ht
  have hs : Function.support (fun x ↦ (t x).im) = Set.univ := by
    ext x
    simp [Function.mem_support, (hp x).ne']
  rw [← RCLike.im_eq_complex_im, ← integral_im ht, RCLike.im_eq_complex_im]
  exact (integral_pos_iff_support_of_nonneg (fun x ↦ (hp x).le) hi).2
    (hs ▸ Measure.measure_univ_pos.mpr (NeZero.ne ρ))

/-- The mean normalized trace of Hermitian dilation resolvents is purely imaginary at an
imaginary shift. -/
theorem Matrix.re_integral_normalizedTraceCLM_inv_fromBlocks_zero_conjTranspose_sub_smul_one
    {X m n : Type*} [MeasurableSpace X] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : X → Matrix m n ℂ) (η : ℝ) (ρ : Measure X) :
    (∫ x, normalizedTraceCLM (fromBlocks 0 (A x)ᴴ (A x) 0 - ((η : ℂ) * Complex.I) • 1)⁻¹ ∂ρ).re =
      0 := by
  let t x := normalizedTraceCLM (fromBlocks 0 (A x)ᴴ (A x) 0 - ((η : ℂ) * Complex.I) • 1)⁻¹
  by_cases ht : Integrable t ρ
  · rw [← RCLike.re_eq_complex_re, ← integral_re ht, RCLike.re_eq_complex_re]
    simp only [t, re_normalizedTraceCLM_inv_fromBlocks_zero_conjTranspose_sub_smul_one,
      integral_zero]
  · rw [integral_undef ht, Complex.zero_re]
