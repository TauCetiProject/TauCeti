/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Forward Cone Laplace (Part 1/2)

Pure harmonic-analysis module proving that finite 4D forward-cone Borel measures have
Fourier-Laplace transforms analytic.

## Implementation Notes

Differentiating under the Laplace integral fails on the zero-margin boundary, where the finite
heavyTail cone.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace PhysProof.ForwardConeLaplace

/-- Defines `minkowskiSq` (minkowski Sq) in Forward Cone Laplace. -/
def minkowskiSq (y : Fin 4 → ℝ) : ℝ := -(y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2

/-- Defines `minkowskiPair` (minkowski Pair) in Forward Cone Laplace. -/
def minkowskiPair (q x : Fin 4 → ℝ) : ℝ := -(q 0 * x 0) + q 1 * x 1 + q 2 * x 2 + q 3 * x 3

/-- Establishes `minkowskiPair_self` (minkowski Pair self) in Forward Cone Laplace. -/
theorem minkowskiPair_self (y : Fin 4 → ℝ) : minkowskiPair y y = minkowskiSq y := by
  rw [minkowskiPair, minkowskiSq]
  ring

/-- Defines `closedForwardCone` (closed Forward Cone) in Forward Cone Laplace. -/
def closedForwardCone : Set (Fin 4 → ℝ) := {q | 0 ≤ q 0 ∧ minkowskiSq q ≤ 0}

/-- Defines `spatialNorm` (spatial Norm) in Forward Cone Laplace. -/
def spatialNorm (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2)

/-- Defines `margin` (margin) in Forward Cone Laplace. -/
def margin (y : Fin 4 → ℝ) : ℝ := y 0 - spatialNorm y

/-- Establishes `spatialNorm_nonneg` (spatial Norm nonneg) in Forward Cone Laplace. -/
theorem spatialNorm_nonneg (y : Fin 4 → ℝ) : 0 ≤ spatialNorm y := Real.sqrt_nonneg _

/-- Establishes `spatialNorm_sq` (spatial Norm sq) in Forward Cone Laplace. -/
theorem spatialNorm_sq (y : Fin 4 → ℝ) :
    spatialNorm y ^ 2 = (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Establishes `continuous_margin` (continuous margin) in Forward Cone Laplace. -/
theorem continuous_margin : Continuous margin := by
  unfold margin spatialNorm
  fun_prop

/-- Establishes `mem_closedForwardCone_iff`. -/
theorem mem_closedForwardCone_iff (q : Fin 4 → ℝ) :
    q ∈ closedForwardCone ↔ 0 ≤ margin q := by
  rw [closedForwardCone, mem_ofPred_eq, minkowskiSq, margin, sub_nonneg, spatialNorm,
    Real.sqrt_le_iff]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, by linarith⟩

/-- Establishes `open_cone_iff` (open cone iff) in Forward Cone Laplace. -/
theorem open_cone_iff (y : Fin 4 → ℝ) :
    (0 < y 0 ∧ minkowskiSq y < 0) ↔ 0 < margin y := by
  rw [minkowskiSq, margin, sub_pos]
  constructor
  · rintro ⟨h0, h⟩
    rw [spatialNorm, Real.sqrt_lt' h0]
    linarith
  · intro h
    have hn := spatialNorm_nonneg y
    have hs := spatialNorm_sq y
    refine ⟨hn.trans_lt h, ?_⟩
    nlinarith

/-- Establishes `isClosed_closedForwardCone`. -/
theorem isClosed_closedForwardCone : IsClosed closedForwardCone := by
  have h : closedForwardCone = {q | 0 ≤ margin q} := by
    ext q
    exact mem_closedForwardCone_iff q
  rw [h]
  exact isClosed_le continuous_const continuous_margin

/-- Establishes `pairing_lower` (pairing lower) in Forward Cone Laplace. -/
theorem pairing_lower {q : Fin 4 → ℝ} (hq : q ∈ closedForwardCone) (y : Fin 4 → ℝ) :
    q 0 * margin y ≤ ∑ i, q i * y i := by
  rw [Fin.sum_univ_four, margin]
  have hq' := (mem_closedForwardCone_iff q).1 hq
  have hsq := spatialNorm_sq q
  have hsy := spatialNorm_sq y
  have hnq := spatialNorm_nonneg q
  have hq0 : 0 ≤ q 0 := hq.1
  have hS : (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 ≤ (q 0) ^ 2 := by
    rw [margin] at hq'
    nlinarith
  have hL : (q 1 * y 1 + q 2 * y 2 + q 3 * y 3) ^ 2 ≤
      ((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by
    nlinarith [sq_nonneg (q 1 * y 2 - q 2 * y 1), sq_nonneg (q 1 * y 3 - q 3 * y 1),
      sq_nonneg (q 2 * y 3 - q 3 * y 2)]
  have hcs : (q 1 * y 1 + q 2 * y 2 + q 3 * y 3) ^ 2 ≤ (q 0 * spatialNorm y) ^ 2 := by
    rw [mul_pow, hsy]
    exact hL.trans (mul_le_mul_of_nonneg_right hS (by positivity))
  have h := (abs_le_of_sq_le_sq' hcs (mul_nonneg hq0 (spatialNorm_nonneg y))).1
  have he : q 0 * (y 0 - spatialNorm y) = q 0 * y 0 - q 0 * spatialNorm y := by ring
  rw [he]
  linarith

/-- Establishes `abs_coord_le` (abs coord le) in Forward Cone Laplace. -/
theorem abs_coord_le {q : Fin 4 → ℝ} (hq : q ∈ closedForwardCone) (i : Fin 4) :
    |q i| ≤ q 0 := by
  have hq' := (mem_closedForwardCone_iff q).1 hq
  have hsq := spatialNorm_sq q
  have hnq := spatialNorm_nonneg q
  have hq0 : 0 ≤ q 0 := hq.1
  have hS : (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 ≤ (q 0) ^ 2 := by
    rw [margin] at hq'
    nlinarith
  apply abs_le_of_sq_le_sq _ hq0
  fin_cases i
  · exact le_rfl
  · change (q 1) ^ 2 ≤ (q 0) ^ 2
    nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
  · change (q 2) ^ 2 ≤ (q 0) ^ 2
    nlinarith [sq_nonneg (q 1), sq_nonneg (q 3)]
  · change (q 3) ^ 2 ≤ (q 0) ^ 2
    nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]

/-- Defines `spatialReflect` (spatial Reflect) in Forward Cone Laplace. -/
def spatialReflect (q : Fin 4 → ℝ) : Fin 4 → ℝ := ![q 0, -q 1, -q 2, -q 3]

/-- Establishes `spatialReflect_mem` (spatial Reflect mem) in Forward Cone Laplace. -/
theorem spatialReflect_mem {q : Fin 4 → ℝ} (hq : q ∈ closedForwardCone) :
    spatialReflect q ∈ closedForwardCone := by
  have h := hq.2
  rw [minkowskiSq] at h
  rw [closedForwardCone, mem_ofPred_eq, minkowskiSq]
  refine ⟨by simpa [spatialReflect] using hq.1, ?_⟩
  simp only [spatialReflect, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq]
  linarith

/-- Establishes `continuous_spatialReflect` (continuous spatial Reflect) in Forward Cone Laplace. -/
theorem continuous_spatialReflect : Continuous spatialReflect := by
  unfold spatialReflect
  fun_prop

/-- Defines `imPart` (im Part) in Forward Cone Laplace. -/
def imPart (z : Fin 4 → ℂ) : Fin 4 → ℝ := fun i => (z i).im

/-- Establishes `continuous_imPart` (continuous im Part) in Forward Cone Laplace. -/
theorem continuous_imPart : Continuous imPart := by
  unfold imPart
  fun_prop

/-- Defines `forwardTube` (forward Tube) in Forward Cone Laplace. -/
def forwardTube : Set (Fin 4 → ℂ) :=
  {z | 0 < (z 0).im ∧ minkowskiSq (imPart z) < 0}

/-- Defines `closedForwardTube` (closed Forward Tube) in Forward Cone Laplace. -/
def closedForwardTube : Set (Fin 4 → ℂ) := {z | imPart z ∈ closedForwardCone}

/-- Establishes `mem_forwardTube_iff` (mem forward Tube iff) in Forward Cone Laplace. -/
theorem mem_forwardTube_iff (z : Fin 4 → ℂ) : z ∈ forwardTube ↔ 0 < margin (imPart z) :=
  open_cone_iff (imPart z)

/-- Establishes `mem_closedForwardTube_iff`. -/
theorem mem_closedForwardTube_iff (z : Fin 4 → ℂ) :
    z ∈ closedForwardTube ↔ 0 ≤ margin (imPart z) :=
  mem_closedForwardCone_iff (imPart z)

/-- Establishes `isOpen_forwardTube` (is Open forward Tube) in Forward Cone Laplace. -/
theorem isOpen_forwardTube : IsOpen forwardTube := by
  have h : forwardTube = {z | 0 < margin (imPart z)} := by
    ext z
    exact mem_forwardTube_iff z
  rw [h]
  exact isOpen_lt continuous_const (continuous_margin.comp continuous_imPart)

/-- Establishes `isClosed_closedForwardTube`. -/
theorem isClosed_closedForwardTube : IsClosed closedForwardTube :=
  isClosed_closedForwardCone.preimage continuous_imPart

/-- Establishes `forwardTube_subset_closed` (forward Tube subset closed) in Forward Cone Laplace. -/
theorem forwardTube_subset_closed : forwardTube ⊆ closedForwardTube := fun z hz =>
  (mem_closedForwardTube_iff z).2 ((mem_forwardTube_iff z).1 hz).le

/-- Defines `phase` (phase) in Forward Cone Laplace. -/
def phase (q : Fin 4 → ℝ) (z : Fin 4 → ℂ) : ℂ :=
  Complex.exp (Complex.I * ∑ i, (q i : ℂ) * z i)

/-- Establishes `norm_phase` (norm phase) in Forward Cone Laplace. -/
theorem norm_phase (q : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    ‖phase q z‖ = Real.exp (-∑ i, q i * imPart z i) := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im, imPart]

/-- Establishes `continuous_phase_left` (continuous phase left) in Forward Cone Laplace. -/
theorem continuous_phase_left (z : Fin 4 → ℂ) : Continuous (fun q => phase q z) := by
  unfold phase
  fun_prop

/-- Establishes `continuous_phase_right` (continuous phase right) in Forward Cone Laplace. -/
theorem continuous_phase_right (q : Fin 4 → ℝ) : Continuous (phase q) := by
  unfold phase
  fun_prop

/-- Establishes `norm_phase_le_exp_margin` (norm phase le exp margin) in Forward Cone Laplace. -/
theorem norm_phase_le_exp_margin {q : Fin 4 → ℝ} (hq : q ∈ closedForwardCone)
    (z : Fin 4 → ℂ) : ‖phase q z‖ ≤ Real.exp (-(q 0 * margin (imPart z))) := by
  rw [norm_phase]
  exact Real.exp_le_exp.mpr (neg_le_neg (pairing_lower hq _))

/-- Establishes `norm_phase_le_one` (norm phase le one) in Forward Cone Laplace. -/
theorem norm_phase_le_one {q : Fin 4 → ℝ} (hq : q ∈ closedForwardCone) {z : Fin 4 → ℂ}
    (hz : z ∈ closedForwardTube) : ‖phase q z‖ ≤ 1 := by
  refine (norm_phase_le_exp_margin hq z).trans (Real.exp_le_one_iff.mpr ?_)
  exact neg_nonpos.mpr (mul_nonneg hq.1 ((mem_closedForwardTube_iff z).1 hz))

/-- Defines `phaseForm` (phase Form) in Forward Cone Laplace. -/
def phaseForm (q : Fin 4 → ℝ) : (Fin 4 → ℂ) →L[ℂ] ℂ :=
  Complex.I • ∑ i : Fin 4, (q i : ℂ) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i

/-- Establishes `phaseForm_apply` (phase Form apply) in Forward Cone Laplace. -/
theorem phaseForm_apply (q : Fin 4 → ℝ) (h : Fin 4 → ℂ) :
    phaseForm q h = Complex.I * ∑ i, (q i : ℂ) * h i := by
  simp only [phaseForm, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Establishes `continuous_phaseForm` (continuous phase Form) in Forward Cone Laplace. -/
theorem continuous_phaseForm : Continuous phaseForm := by
  unfold phaseForm
  fun_prop

/-- Establishes `norm_phaseForm_le` (norm phase Form le) in Forward Cone Laplace. -/
theorem norm_phaseForm_le {q : Fin 4 → ℝ} (hq : q ∈ closedForwardCone) :
    ‖phaseForm q‖ ≤ 4 * q 0 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [hq.1])
  intro h
  rw [phaseForm_apply, norm_mul, Complex.norm_I, one_mul]
  calc
    ‖∑ i, (q i : ℂ) * h i‖ ≤ ∑ i, ‖(q i : ℂ) * h i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, q 0 * ‖h‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_coord_le hq i) (norm_le_pi_norm h i) (norm_nonneg _) hq.1
    _ = (4 * q 0) * ‖h‖ := by simp; ring

/-- Establishes `hasFDerivAt_phase` (has FDeriv At phase) in Forward Cone Laplace. -/
theorem hasFDerivAt_phase (q : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    HasFDerivAt (phase q) (phase q z • phaseForm q) z := by
  have h := ((phaseForm q).hasFDerivAt (x := z)).cexp
  simp only [phaseForm_apply] at h
  exact h

/-- Establishes `norm_derivative_le` (norm derivative le) in Forward Cone Laplace. -/
theorem norm_derivative_le {a : ℝ} (ha : 0 < a) {q : Fin 4 → ℝ}
    (hq : q ∈ closedForwardCone) {w : Fin 4 → ℂ} (hw : a ≤ margin (imPart w)) :
    ‖phase q w • phaseForm q‖ ≤ 4 / a := by
  have hq0 : 0 ≤ q 0 := hq.1
  rw [norm_smul]
  have he : ‖phase q w‖ ≤ Real.exp (-(a * q 0)) := by
    refine (norm_phase_le_exp_margin hq w).trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  have hx : (a * q 0) * Real.exp (-(a * q 0)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  apply (mul_le_mul he (norm_phaseForm_le hq) (norm_nonneg _) (Real.exp_pos _).le).trans
  apply (le_div_iff₀ ha).mpr
  nlinarith [Real.exp_pos (-(a * q 0))]

/-- Defines `coneLaplace` (cone Laplace) in Forward Cone Laplace. -/
def coneLaplace (μ : Measure (Fin 4 → ℝ)) (z : Fin 4 → ℂ) : ℂ := ∫ q, phase q z ∂μ

/-- Defines `coneLaplaceDeriv` (cone Laplace Deriv) in Forward Cone Laplace. -/
def coneLaplaceDeriv (μ : Measure (Fin 4 → ℝ)) (z : Fin 4 → ℂ) : (Fin 4 → ℂ) →L[ℂ] ℂ :=
  ∫ q, phase q z • phaseForm q ∂μ

section Finite

variable (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ]

/-- Establishes `integrable_phase` (integrable phase) in Forward Cone Laplace. -/
theorem integrable_phase (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) {z : Fin 4 → ℂ}
    (hz : z ∈ closedForwardTube) : Integrable (fun q => phase q z) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_phase_left z).aestronglyMeasurable
    (hμ.mono fun _ hq => norm_phase_le_one hq hz)

/-- Establishes `coneLaplace_hasFDerivAt` (cone Laplace has FDeriv At) in Forward Cone Laplace. -/
theorem coneLaplace_hasFDerivAt (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) {z : Fin 4 → ℂ}
    (hz : z ∈ forwardTube) : HasFDerivAt (coneLaplace μ) (coneLaplaceDeriv μ z) z := by
  have hz0 : 0 < margin (imPart z) := (mem_forwardTube_iff z).1 hz
  set a := margin (imPart z) / 2 with ha_def
  have ha : 0 < a := half_pos hz0
  have hs : {w : Fin 4 → ℂ | a < margin (imPart w)} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_margin.comp continuous_imPart)).mem_nhds
      (show a < margin (imPart z) by linarith)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w q => phase q w) (F' := fun w q => phase q w • phaseForm q)
    (bound := fun _ => 4 / a) hs
    (Eventually.of_forall fun w => (continuous_phase_left w).aestronglyMeasurable)
    (integrable_phase μ hμ (forwardTube_subset_closed hz))
    ((continuous_phase_left z).smul continuous_phaseForm).aestronglyMeasurable
    (hμ.mono fun q hq w hw => norm_derivative_le ha hq (le_of_lt hw))
    (integrable_const (4 / a))
    (ae_of_all _ fun q w _ => hasFDerivAt_phase q w)

/-- Establishes `differentiableOn_coneLaplace`. -/
theorem differentiableOn_coneLaplace (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) :
    DifferentiableOn ℂ (coneLaplace μ) forwardTube := fun _ hz =>
  (coneLaplace_hasFDerivAt μ hμ hz).differentiableAt.differentiableWithinAt

/-- Establishes `analyticOnNhd_coneLaplace_line`. -/
theorem analyticOnNhd_coneLaplace_line (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone)
    (z h : Fin 4 → ℂ) :
    AnalyticOnNhd ℂ (fun w : ℂ => coneLaplace μ (z + w • h))
      {w | z + w • h ∈ forwardTube} := by
  apply DifferentiableOn.analyticOnNhd
  · intro w hw
    exact ((coneLaplace_hasFDerivAt μ hμ hw).differentiableAt.comp w
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => z + w • h) w)).differentiableWithinAt
  · exact isOpen_forwardTube.preimage (by fun_prop)

/-- Establishes `continuousOn_coneLaplace_closedTube`. -/
theorem continuousOn_coneLaplace_closedTube (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) :
    ContinuousOn (coneLaplace μ) closedForwardTube :=
  continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    (fun z _ => (continuous_phase_left z).aestronglyMeasurable)
    (fun _ hz => hμ.mono fun _ hq => norm_phase_le_one hq hz) (integrable_const 1)
    (ae_of_all _ fun q => (continuous_phase_right q).continuousOn)

/-- Establishes `norm_coneLaplace_le` (norm cone Laplace le) in Forward Cone Laplace. -/
theorem norm_coneLaplace_le (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) {z : Fin 4 → ℂ}
    (hz : z ∈ closedForwardTube) : ‖coneLaplace μ z‖ ≤ μ.real univ := by
  rw [coneLaplace]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun q => phase q z)
    (hμ.mono fun _ hq => norm_phase_le_one hq hz)

/-- Establishes `norm_coneLaplace_le_margin`. -/
theorem norm_coneLaplace_le_margin (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) {z : Fin 4 → ℂ}
    (hz : z ∈ closedForwardTube) :
    ‖coneLaplace μ z‖ ≤ ∫ q, Real.exp (-(q 0 * margin (imPart z))) ∂μ := by
  have hm := (mem_closedForwardTube_iff z).1 hz
  have hint : Integrable (fun q : Fin 4 → ℝ => Real.exp (-(q 0 * margin (imPart z)))) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (hμ.mono fun q hq => ?_)
    · exact (by fun_prop : Continuous fun q : Fin 4 → ℝ =>
        Real.exp (-(q 0 * margin (imPart z)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.1 hm))
  exact norm_integral_le_of_norm_le hint (hμ.mono fun q hq => norm_phase_le_exp_margin hq z)

end Finite

/-- Establishes `coneLaplace_map_spatialReflect`. -/
theorem coneLaplace_map_spatialReflect (μ : Measure (Fin 4 → ℝ)) (z : Fin 4 → ℂ) :
    coneLaplace (μ.map spatialReflect) z = ∫ q, phase (spatialReflect q) z ∂μ :=
  integral_map continuous_spatialReflect.aemeasurable
    (continuous_phase_left z).aestronglyMeasurable

/-- Establishes `ae_map_spatialReflect` (ae map spatial Reflect) in Forward Cone Laplace. -/
theorem ae_map_spatialReflect (μ : Measure (Fin 4 → ℝ)) (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) :
    ∀ᵐ q ∂(μ.map spatialReflect), q ∈ closedForwardCone :=
  (ae_map_iff continuous_spatialReflect.aemeasurable
    isClosed_closedForwardCone.measurableSet).2 (hμ.mono fun _ hq => spatialReflect_mem hq)

/-- Defines `realPoint` (real Point) in Forward Cone Laplace. -/
def realPoint (x : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => (x i : ℂ)

/-- Defines `approach` (approach) in Forward Cone Laplace. -/
def approach (η : Fin 4 → ℝ) (ε : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  fun i => (x i : ℂ) + ((ε * η i : ℝ) : ℂ) * Complex.I

/-- Establishes `phase_spatialReflect_realPoint`. -/
theorem phase_spatialReflect_realPoint (q x : Fin 4 → ℝ) :
    phase (spatialReflect q) (realPoint x) =
      Complex.exp (-(Complex.I * (minkowskiPair q x : ℂ))) := by
  rw [phase, minkowskiPair]
  congr 1
  simp only [spatialReflect, realPoint, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- Establishes `imPart_approach` (im Part approach) in Forward Cone Laplace. -/
theorem imPart_approach (η : Fin 4 → ℝ) (ε : ℝ) (x : Fin 4 → ℝ) :
    imPart (approach η ε x) = fun i => ε * η i := by
  ext i
  simp [imPart, approach]

/-- Establishes `approach_zero` (approach zero) in Forward Cone Laplace. -/
theorem approach_zero (η x : Fin 4 → ℝ) : approach η 0 x = realPoint x := by
  ext i
  simp [approach, realPoint]

/-- Establishes `smul_mem_closedForwardCone`. -/
theorem smul_mem_closedForwardCone {η : Fin 4 → ℝ} (hη : η ∈ closedForwardCone) {ε : ℝ}
    (hε : 0 ≤ ε) : (fun i => ε * η i) ∈ closedForwardCone := by
  have h := hη.2
  rw [minkowskiSq] at h
  rw [closedForwardCone, mem_ofPred_eq, minkowskiSq]
  refine ⟨mul_nonneg hε hη.1, ?_⟩
  change -(ε * η 0) ^ 2 + (ε * η 1) ^ 2 + (ε * η 2) ^ 2 + (ε * η 3) ^ 2 ≤ 0
  have he : -(ε * η 0) ^ 2 + (ε * η 1) ^ 2 + (ε * η 2) ^ 2 + (ε * η 3) ^ 2 =
      ε ^ 2 * (-(η 0) ^ 2 + (η 1) ^ 2 + (η 2) ^ 2 + (η 3) ^ 2) := by ring
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) h

/-- Establishes `approach_mem` (approach mem) in Forward Cone Laplace. -/
theorem approach_mem {η : Fin 4 → ℝ} (hη : η ∈ closedForwardCone) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin 4 → ℝ) : approach η ε x ∈ closedForwardTube := by
  change imPart (approach η ε x) ∈ closedForwardCone
  rw [imPart_approach]
  exact smul_mem_closedForwardCone hη hε

/-- Establishes `realPoint_mem` (real Point mem) in Forward Cone Laplace. -/
theorem realPoint_mem (x : Fin 4 → ℝ) : realPoint x ∈ closedForwardTube := by
  rw [← approach_zero 0 x]
  exact approach_mem ⟨le_rfl, by simp [minkowskiSq]⟩ le_rfl x

/-- Establishes `continuous_approach_eps` (continuous approach eps) in Forward Cone Laplace. -/
theorem continuous_approach_eps (η x : Fin 4 → ℝ) : Continuous (fun ε => approach η ε x) := by
  unfold approach
  fun_prop

/-- Establishes `continuous_approach` (continuous approach) in Forward Cone Laplace. -/
theorem continuous_approach (η : Fin 4 → ℝ) (ε : ℝ) : Continuous (approach η ε) := by
  unfold approach
  fun_prop

/-- Establishes `continuous_realPoint` (continuous real Point) in Forward Cone Laplace. -/
theorem continuous_realPoint : Continuous realPoint := by
  unfold realPoint
  fun_prop

/-- Establishes `norm_phase_realPoint` (norm phase real Point) in Forward Cone Laplace. -/
theorem norm_phase_realPoint (q x : Fin 4 → ℝ) : ‖phase q (realPoint x)‖ = 1 := by
  rw [norm_phase]
  simp [imPart, realPoint]

/-- Establishes `phase_approach` (phase approach) in Forward Cone Laplace. -/
theorem phase_approach (q η : Fin 4 → ℝ) (ε : ℝ) (x : Fin 4 → ℝ) :
    phase q (approach η ε x) =
      phase q (realPoint x) * (Real.exp (-(ε * ∑ i, q i * η i)) : ℂ) := by
  rw [phase, phase, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [approach, realPoint, Fin.sum_univ_four]
  push_cast
  linear_combination (ε * ((q 0 : ℂ) * η 0 + q 1 * η 1 + q 2 * η 2 + q 3 * η 3)) * Complex.I_sq

section Boundary

variable (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ]

/-- Establishes `continuous_coneLaplace_realPoint`. -/
theorem continuous_coneLaplace_realPoint (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) :
    Continuous (fun x => coneLaplace μ (realPoint x)) :=
  (continuousOn_coneLaplace_closedTube μ hμ).comp_continuous continuous_realPoint realPoint_mem

/-- Establishes `tendsto_coneLaplace_approach`. -/
theorem tendsto_coneLaplace_approach (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone)
    {η : Fin 4 → ℝ} (hη : η ∈ closedForwardCone) (x : Fin 4 → ℝ) :
    Tendsto (fun ε => coneLaplace μ (approach η ε x)) (𝓝[≥] 0)
      (𝓝 (coneLaplace μ (realPoint x))) := by
  have hc := continuousOn_coneLaplace_closedTube μ hμ (realPoint x) (realPoint_mem x)
  have hp : Tendsto (fun ε => approach η ε x) (𝓝[≥] 0)
      (𝓝[closedForwardTube] (realPoint x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_approach_eps η x).tendsto 0
      rw [approach_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun ε hε => approach_mem hη hε x
  exact hc.tendsto.comp hp

/-- Establishes `tendsto_coneLaplace_smeared_Ici`. -/
theorem tendsto_coneLaplace_smeared_Ici (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone)
    {η : Fin 4 → ℝ} (hη : η ∈ closedForwardCone) {ν : Measure (Fin 4 → ℝ)}
    {g : (Fin 4 → ℝ) → ℂ} (hg : Integrable g ν) :
    Tendsto (fun ε => ∫ x, coneLaplace μ (approach η ε x) * g x ∂ν) (𝓝[≥] 0)
      (𝓝 (∫ x, coneLaplace μ (realPoint x) * g x ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => μ.real univ * ‖g x‖) ?_ ?_
    (hg.norm.const_mul _)
    (ae_of_all _ fun x => (tendsto_coneLaplace_approach μ hμ hη x).mul_const (g x))
  · refine eventually_nhdsWithin_of_forall fun ε hε => ?_
    exact ((continuousOn_coneLaplace_closedTube μ hμ).comp_continuous (continuous_approach η ε)
      (fun x => approach_mem hη hε x)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun ε hε => ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_coneLaplace_le μ hμ (approach_mem hη hε x))
      (norm_nonneg _)

/-- Establishes `tendsto_coneLaplace_smeared`. -/
theorem tendsto_coneLaplace_smeared (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone)
    {η : Fin 4 → ℝ} (hη : η ∈ closedForwardCone) {ν : Measure (Fin 4 → ℝ)}
    {g : (Fin 4 → ℝ) → ℂ} (hg : Integrable g ν) :
    Tendsto (fun ε => ∫ x, coneLaplace μ (approach η ε x) * g x ∂ν) (𝓝[>] 0)
      (𝓝 (∫ x, coneLaplace μ (realPoint x) * g x ∂ν)) :=
  (tendsto_coneLaplace_smeared_Ici μ hμ hη hg).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- Establishes `smeared_boundary_eq_spectral`. -/
theorem smeared_boundary_eq_spectral {ν : Measure (Fin 4 → ℝ)} [SFinite ν]
    {g : (Fin 4 → ℝ) → ℂ} (hg : Integrable g ν) :
    ∫ x, coneLaplace μ (realPoint x) * g x ∂ν =
      ∫ q, (∫ x, phase q (realPoint x) * g x ∂ν) ∂μ := by
  have hint : Integrable (Function.uncurry fun x q => phase q (realPoint x) * g x)
      (ν.prod μ) := by
    refine (hg.norm.comp_fst μ).mono' ?_ (ae_of_all _ fun p => ?_)
    · refine AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable.comp_fst
      exact (by unfold phase realPoint; fun_prop :
        Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
          phase p.2 (realPoint p.1)).aestronglyMeasurable
    · change ‖phase p.2 (realPoint p.1) * g p.1‖ ≤ ‖g p.1‖
      rw [norm_mul, norm_phase_realPoint, one_mul]
  calc ∫ x, coneLaplace μ (realPoint x) * g x ∂ν
      = ∫ x, ∫ q, phase q (realPoint x) * g x ∂μ ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [coneLaplace]
        exact (integral_mul_const (g x) _).symm
    _ = ∫ q, (∫ x, phase q (realPoint x) * g x ∂ν) ∂μ := integral_integral_swap hint

/-- Establishes `smeared_approach_eq_spectral`. -/
theorem smeared_approach_eq_spectral (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone)
    {η : Fin 4 → ℝ} (hη : η ∈ closedForwardCone) {ε : ℝ} (hε : 0 ≤ ε)
    {ν : Measure (Fin 4 → ℝ)} [SFinite ν] {g : (Fin 4 → ℝ) → ℂ} (hg : Integrable g ν) :
    ∫ x, coneLaplace μ (approach η ε x) * g x ∂ν =
      ∫ q, (Real.exp (-(ε * ∑ i, q i * η i)) : ℂ) *
        (∫ x, phase q (realPoint x) * g x ∂ν) ∂μ := by
  have hint : Integrable (Function.uncurry fun x q => phase q (approach η ε x) * g x)
      (ν.prod μ) := by
    refine (hg.norm.comp_fst μ).mono' ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable.comp_fst
      exact (by unfold phase approach; fun_prop :
        Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
          phase p.2 (approach η ε p.1)).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hμ] with p hp
      change ‖phase p.2 (approach η ε p.1) * g p.1‖ ≤ ‖g p.1‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_phase_le_one hp (approach_mem hη hε p.1))
  calc ∫ x, coneLaplace μ (approach η ε x) * g x ∂ν
      = ∫ x, ∫ q, phase q (approach η ε x) * g x ∂μ ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [coneLaplace]
        exact (integral_mul_const (g x) _).symm
    _ = ∫ q, (∫ x, phase q (approach η ε x) * g x ∂ν) ∂μ := integral_integral_swap hint
    _ = ∫ q, (Real.exp (-(ε * ∑ i, q i * η i)) : ℂ) *
          (∫ x, phase q (realPoint x) * g x ∂ν) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only
        rw [phase_approach]
        ring

end Boundary

/-- Defines `phasePower` (phase Power) in Forward Cone Laplace. -/
def phasePower (n : ℕ) (q : Fin 4 → ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin 4 → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun _ => phaseForm q)

/-- Establishes `phasePower_apply_const` (phase Power apply const) in Forward Cone Laplace. -/
theorem phasePower_apply_const (n : ℕ) (q : Fin 4 → ℝ) (h : Fin 4 → ℂ) :
    phasePower n q (fun _ => h) = (phaseForm q h) ^ n := by
  simp [phasePower, ContinuousMultilinearMap.mkPiAlgebra_apply, Finset.prod_const]

/-- Establishes `norm_phasePower_le` (norm phase Power le) in Forward Cone Laplace. -/
theorem norm_phasePower_le {q : Fin 4 → ℝ} (hq : q ∈ closedForwardCone) (n : ℕ) :
    ‖phasePower n q‖ ≤ (4 * q 0) ^ n := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_phaseForm_le hq) n

/-- Establishes `continuous_phasePower` (continuous phase Power) in Forward Cone Laplace. -/
theorem continuous_phasePower (n : ℕ) : Continuous (phasePower n) := by
  have h1 : Continuous fun q : Fin 4 → ℝ =>
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ
        (fun _ : Fin n => Fin 4 → ℂ) (fun _ : Fin n => ℂ) ℂ (fun _ => phaseForm q) :=
    (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ
        (fun _ : Fin n => Fin 4 → ℂ) (fun _ : Fin n => ℂ) ℂ).cont.comp
      (continuous_pi fun _ => continuous_phaseForm)
  have h2 := h1.clm_apply
    (continuous_const (y := ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ))
  exact h2.congr fun q => by simp [phasePower]

/-- Defines `seriesTerm` (series Term) in Forward Cone Laplace. -/
def seriesTerm (z : Fin 4 → ℂ) (n : ℕ) (q : Fin 4 → ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin 4 → ℂ) ℂ :=
  ((n.factorial : ℂ)⁻¹ * phase q z) • phasePower n q

/-- Establishes `continuous_seriesTerm` (continuous series Term) in Forward Cone Laplace. -/
theorem continuous_seriesTerm (z : Fin 4 → ℂ) (n : ℕ) : Continuous (seriesTerm z n) :=
  (continuous_const.mul (continuous_phase_left z)).smul (continuous_phasePower n)

/-- Establishes `seriesTerm_apply_const` (series Term apply const) in Forward Cone Laplace. -/
theorem seriesTerm_apply_const (z : Fin 4 → ℂ) (n : ℕ) (q : Fin 4 → ℝ) (h : Fin 4 → ℂ) :
    seriesTerm z n q (fun _ => h) = (n.factorial : ℂ)⁻¹ * phase q z * (phaseForm q h) ^ n := by
  rw [seriesTerm, smul_apply, phasePower_apply_const, smul_eq_mul]

/-- Establishes `norm_seriesTerm_le` (norm series Term le) in Forward Cone Laplace. -/
theorem norm_seriesTerm_le {q : Fin 4 → ℝ} (hq : q ∈ closedForwardCone) (z : Fin 4 → ℂ)
    (n : ℕ) : ‖seriesTerm z n q‖ ≤
      (n.factorial : ℝ)⁻¹ * Real.exp (-(q 0 * margin (imPart z))) * (4 * q 0) ^ n := by
  rw [seriesTerm, norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 := norm_phase_le_exp_margin hq z
  have h2 := norm_phasePower_le hq n
  gcongr

/-- Establishes `scalar_bound` (scalar bound) in Forward Cone Laplace. -/
theorem scalar_bound {t m s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hsm : 8 * s ≤ m) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * Real.exp (-(t * m)) * (4 * t * s) ^ n ≤ Real.exp (-(t * m) / 2) := by
  have hx : 0 ≤ 4 * t * s := by positivity
  have h1 : (4 * t * s) ^ n / n.factorial ≤ Real.exp (4 * t * s) :=
    Real.pow_div_factorial_le_exp _ hx n
  have h2 : Real.exp (4 * t * s) * Real.exp (-(t * m)) ≤ Real.exp (-(t * m) / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc (n.factorial : ℝ)⁻¹ * Real.exp (-(t * m)) * (4 * t * s) ^ n
      = ((4 * t * s) ^ n / n.factorial) * Real.exp (-(t * m)) := by ring
    _ ≤ Real.exp (4 * t * s) * Real.exp (-(t * m)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := h2

/-- Establishes `scalar_bound_const` (scalar bound const) in Forward Cone Laplace. -/
theorem scalar_bound_const {t m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * Real.exp (-(t * m)) * (4 * t) ^ n ≤ (8 / m) ^ n := by
  have h := scalar_bound ht (le_of_lt (div_pos hm (by norm_num : (0 : ℝ) < 8)))
    (show 8 * (m / 8) ≤ m by linarith) n
  have he : Real.exp (-(t * m) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hk : (4 * t * (m / 8)) ^ n = (4 * t) ^ n * (m / 8) ^ n := by rw [mul_pow]
  have hpos : 0 < (m / 8) ^ n := by positivity
  have h' : (n.factorial : ℝ)⁻¹ * Real.exp (-(t * m)) * (4 * t) ^ n * (m / 8) ^ n ≤ 1 := by
    calc _ = (n.factorial : ℝ)⁻¹ * Real.exp (-(t * m)) * (4 * t * (m / 8)) ^ n := by rw [hk]; ring
      _ ≤ 1 := h.trans he
  have h8 : (8 / m) ^ n * (m / 8) ^ n = 1 := by
    rw [← mul_pow]
    field_simp
    simp
  nlinarith

/-- Establishes `tsum_bound` (tsum bound) in Forward Cone Laplace. -/
theorem tsum_bound (c x : ℝ) : ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * c * x ^ n = c * Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [div_eq_mul_inv]
  ring

section Analytic

variable (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ]

/-- Defines `coneLaplaceSeries` (cone Laplace Series) in Forward Cone Laplace. -/
def coneLaplaceSeries (z : Fin 4 → ℂ) : FormalMultilinearSeries ℂ (Fin 4 → ℂ) ℂ :=
  fun n => ∫ q, seriesTerm z n q ∂μ

/-- Establishes `integrable_seriesTerm` (integrable series Term) in Forward Cone Laplace. -/
theorem integrable_seriesTerm (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) {z : Fin 4 → ℂ}
    (hz : z ∈ forwardTube) (n : ℕ) : Integrable (seriesTerm z n) μ := by
  have hm := (mem_forwardTube_iff z).1 hz
  refine (integrable_const ((8 / margin (imPart z)) ^ n)).mono'
    (continuous_seriesTerm z n).aestronglyMeasurable (hμ.mono fun q hq => ?_)
  exact (norm_seriesTerm_le hq z n).trans (scalar_bound_const hq.1 hm n)

/-- Establishes `coneLaplaceSeries_apply_const`. -/
theorem coneLaplaceSeries_apply_const (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) {z : Fin 4 → ℂ}
    (hz : z ∈ forwardTube) (n : ℕ) (h : Fin 4 → ℂ) :
    coneLaplaceSeries μ z n (fun _ => h) =
      ∫ q, (n.factorial : ℂ)⁻¹ * phase q z * (phaseForm q h) ^ n ∂μ := by
  have hc := ContinuousLinearMap.integral_comp_comm
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin 4 → ℂ) ℂ (fun _ => h))
    (integrable_seriesTerm μ hμ hz n)
  simp only [ContinuousMultilinearMap.apply_apply, seriesTerm_apply_const] at hc
  rw [coneLaplaceSeries, ← hc]

/-- Establishes `phase_add` (phase add) in Forward Cone Laplace. -/
theorem phase_add (q : Fin 4 → ℝ) (z h : Fin 4 → ℂ) :
    phase q (z + h) = phase q z * Complex.exp (phaseForm q h) := by
  rw [phase, phase, phaseForm_apply, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Establishes `hasSum_seriesTerm` (has Sum series Term) in Forward Cone Laplace. -/
theorem hasSum_seriesTerm (q : Fin 4 → ℝ) (z h : Fin 4 → ℂ) :
    HasSum (fun n => (n.factorial : ℂ)⁻¹ * phase q z * (phaseForm q h) ^ n) (phase q (z + h)) := by
  have h1 := (NormedSpace.expSeries_div_hasSum_exp (phaseForm q h)).mul_left (phase q z)
  rw [← Complex.exp_eq_exp_ℂ, ← phase_add] at h1
  convert h1 using 1
  funext n
  rw [div_eq_mul_inv]
  ring


end Analytic
end PhysProof.ForwardConeLaplace
end

end
