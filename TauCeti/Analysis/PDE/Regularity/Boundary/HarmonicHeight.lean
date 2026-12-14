/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.Lifting
public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.Euclidean
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.PDE.Regularity.Boundary.ScalarBootstrap
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.SmoothClosure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Instances.Matrix
import TauCeti.Analysis.PDE.DirichletProblem.Poincare

/-!
# A Dirichlet harmonic height at a flat boundary

On the Euclidean half-disc `TauCeti.euclideanHalfDisc R`, whose inward normal is the second
coordinate, `exists_weak_harmonicHeight` solves the affine Dirichlet problem with boundary values
of the normal coordinate, for a measurable uniformly elliptic coefficient field.

For coefficients smooth on an open neighbourhood of the closed disc, `exists_smooth_harmonicHeight`
gives a smaller half-disc and a height `V` smooth across the flat side. It solves
`div(a ∇V) = 0` (`TauCeti.PDE.divMatrixGradient`) in the open half, vanishes on the flat
segment, and has strictly positive inward normal derivative at the centre. These properties allow
the height to normalize flat-boundary isothermal coordinates.

The proof bootstraps the weak solution to a solution smooth up to the flat side, extends it across
the flat side, and compares it with an exponential lower barrier of the boundary data.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix Topology

namespace TauCeti.PDE

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {R : ℝ} {U : Set E₂} {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}

private theorem closure_euclideanHalfDisc_subset (hRU : closedBall 0 R ⊆ U) :
    closure (euclideanHalfDisc R : Set E₂) ⊆ U :=
  (closure_euclideanHalfDisc_subset_closedBall R).trans hRU

/-- Continuity of the coefficient matrix on the closed half-disc, from its smooth entries. -/
private theorem continuousOn_harmonicHeight_coeff (hRU : closedBall 0 R ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U) :
    ContinuousOn a (closure (euclideanHalfDisc R : Set E₂)) :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
    (ha i j).continuousOn.mono (closure_euclideanHalfDisc_subset hRU)

private theorem memLp_harmonicHeight_energy (hRU : closedBall 0 R ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U) :
    MemLp (fun x ↦ energyIntegrand (a x) 0 0) (∞ : ℝ≥0∞)
      (volume.restrict (euclideanHalfDisc R)) :=
  memLp_energyIntegrand_of_continuousOn (isBounded_euclideanHalfDisc R).isCompact_closure
    (continuousOn_harmonicHeight_coeff hRU ha) continuousOn_const continuousOn_const

private theorem harmonicHeight_coeff_measurable (hRU : closedBall 0 R ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U) :
    AEStronglyMeasurable a (volume.restrict (euclideanHalfDisc R)) :=
  ((continuousOn_harmonicHeight_coeff hRU ha).mono subset_closure).aestronglyMeasurable
    (euclideanHalfDisc R).isOpen.measurableSet

private theorem harmonicHeight_coercive {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (euclideanHalfDisc R)))
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ∞ (volume.restrict (euclideanHalfDisc R))) :
    IsCoercive (energyFormH1L0 hcoeff) :=
  hEll.isCoercive_energyFormH1L0_of_subset_ball (beta := 0) (gamma := 0)
    ha aestronglyMeasurable_const aestronglyMeasurable_const
    (by simp) (by simp) (by simp) (euclideanHalfDisc_subset_ball R)
    (by simpa using hEll.pos) hcoeff

/-! ### The normal coordinate -/

private def heightNormal : E₂ := EuclideanSpace.single 1 1

private theorem heightNormal_eq : heightNormal = EuclideanSpace.single 1 1 := rfl

private theorem norm_heightNormal : ‖heightNormal‖ = 1 := by
  simp [heightNormal_eq, EuclideanSpace.single, PiLp.norm_single]

private theorem heightNormal_dual :
    (InnerProductSpace.toDual ℝ E₂ heightNormal) = EuclideanSpace.proj 1 := by
  ext x
  simp [heightNormal_eq, EuclideanSpace.inner_single_left]

private theorem heightNormal_apply : heightNormal 1 = 1 := by
  simp [heightNormal_eq]

private theorem fderiv_normalCoord :
    fderiv ℝ (fun x : E₂ ↦ x 1) = fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
  funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).fderiv

private theorem gradient_normalCoord : ∇ (fun x : E₂ ↦ x 1) = fun _ ↦ heightNormal :=
  funext fun x ↦ gradient_euclideanSpace_apply 1 x

private theorem contDiff_normalCoord : ContDiff ℝ ∞ (fun x : E₂ ↦ x 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- **The weak harmonic height.** For an almost-everywhere strongly measurable uniformly
elliptic coefficient field `a` on the Euclidean half-disc `Ω`, there are `v, g ∈ W^{1,2}(Ω)` such
that `g` represents the normal coordinate `x ↦ x 1` (its value is `x 1` and its gradient is `e₁`
almost everywhere), `v - g ∈ W^{1,2}_0(Ω)`, and `energyFormH1 a 0 0 v w = 0` for every
`w ∈ W^{1,2}_0(Ω)`. That is, `v` weakly solves `div(a ∇v) = 0` with boundary values `x 1`. -/
theorem exists_weak_harmonicHeight {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (euclideanHalfDisc R)))
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam) :
    let Ω := euclideanHalfDisc R
    ∃ v g : W1p volume Ω 2, v - g ∈ w1p0Submodule volume Ω 2 ∧
      (W1p.value g =ᵐ[volume.restrict Ω] fun x ↦ x 1) ∧
      (W1p.gradient g =ᵐ[volume.restrict Ω] fun _ ↦ EuclideanSpace.single 1 1) ∧
      ∀ w : W1p0 volume Ω 2, energyFormH1 a 0 0 v (w : W1p volume Ω 2) = 0 := by
  intro Ω
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hEll.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx ↦ hEll.upper_bound hx) (by simp) (by simp)
  have hCoer := harmonicHeight_coercive ha hEll hcoeff
  obtain ⟨g, hg, hg'⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) (isBounded_euclideanHalfDisc R)
    (InnerProductSpace.toDual ℝ E₂ heightNormal)
  let v := dirichletSolutionWithLiftingL hcoeff hCoer (g, 0)
  refine ⟨v, g, dirichletSolutionWithLiftingL_sub_mem hcoeff hCoer g 0, ?_, ?_, ?_⟩
  · refine hg.trans (.of_forall fun x ↦ ?_)
    simp only [heightNormal_dual, EuclideanSpace.coe_proj]
  · simpa only [heightNormal_eq, LinearIsometryEquiv.symm_apply_apply] using hg'
  · intro w
    simp [v]

/-- The conormal components of the normal coordinate are as smooth as the coefficients. -/
private theorem contDiffOn_conormal_normalCoord {k : WithTop ℕ∞} {s : Set E₂}
    (ha : ∀ i j, ContDiffOn ℝ k (fun x ↦ a x i j) s) (i : Fin 2) :
    ContDiffOn ℝ k (fun x ↦ matrixBilinearForm (a x) (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (∇ (fun x : E₂ ↦ x 1) x)) s := by
  simp only [gradient_normalCoord]
  exact contDiffOn_matrixBilinearForm_apply ha contDiffOn_const contDiffOn_const

private theorem contDiffOn_divMatrixGradient_normalCoord (hU : IsOpen U)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U) :
    ContDiffOn ℝ ∞ (divMatrixGradient a fun x : E₂ ↦ x 1) U :=
  contDiffOn_divMatrixGradient hU (fun i j ↦ (ha i j).of_le (by simp))
    contDiff_normalCoord.contDiffOn

/-! ### Boundary regularity of the weak height -/

private theorem harmonicHeight_correction_eq_forall_test (hRU : closedBall 0 R ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    {v g : W1p volume (euclideanHalfDisc R) 2}
    (hg : W1p.value g =ᵐ[volume.restrict (euclideanHalfDisc R)] fun x ↦ x 1)
    (hv : ∀ w : W1p0 volume (euclideanHalfDisc R) 2, energyFormH1 a 0 0 v w = 0)
    (φ : 𝓓(euclideanHalfDisc R, ℝ)) :
    energyFormH1 a 0 0 (v - g) (W1p.ofTestFunctionₗ volume (euclideanHalfDisc R) 2 φ) =
      ∫ z in euclideanHalfDisc R, divMatrixGradient a (fun x ↦ x 1) z * φ z := by
  have hv₀ : energyFormH1 a 0 0 v (W1p.ofTestFunctionₗ volume (euclideanHalfDisc R) 2 φ) = 0 :=
    hv ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hDU : (euclideanHalfDisc R : Set E₂) ⊆ U :=
    subset_closure.trans (closure_euclideanHalfDisc_subset hRU)
  have hN : ContDiffOn ℝ 1 (fun x : E₂ ↦ x 1) (euclideanHalfDisc R) :=
    contDiff_normalCoord.contDiffOn.of_le (by simp)
  have hgreen := hN.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient
    (contDiffOn_conormal_normalCoord fun i j ↦ ((ha i j).mono hDU).of_le (by simp)) hg φ
  have hsub := energyFormH1_sub_left (memLp_harmonicHeight_energy hRU ha) v
    (W1p.ofTestFunctionₗ volume (euclideanHalfDisc R) 2 φ) g
  simp only [← Pi.zero_def] at hsub
  rw [hsub, hv₀, hgreen, zero_sub, neg_neg]
  simp only [mul_comm]

private theorem exists_smooth_harmonicHeight_correction {lam Lam : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hRU : closedBall 0 R ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam)
    {v g : W1p volume (euclideanHalfDisc R) 2}
    (hw : v - g ∈ w1p0Submodule volume (euclideanHalfDisc R) 2)
    (hg : W1p.value g =ᵐ[volume.restrict (euclideanHalfDisc R)] fun x ↦ x 1)
    (hv : ∀ w : W1p0 volume (euclideanHalfDisc R) 2, energyFormH1 a 0 0 v w = 0) :
    ∃ f : E₂ → ℝ, ContDiffOn ℝ ∞ f (closure (euclideanHalfDisc (R / 2) : Set E₂)) ∧
      W1p.value (v - g) =ᵐ[volume.restrict (euclideanHalfDisc (R / 2))] f := by
  let D := euclideanHalfDisc R
  let H : Opens E₂ := ⟨{x | 0 < x 1}, isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous⟩
  let B : Opens E₂ := ⟨ball 0 R, isOpen_ball⟩
  let V : Opens E₂ := ⟨ball 0 (R / 2), isOpen_ball⟩
  let F := divMatrixGradient a fun x : E₂ ↦ x 1
  have hH (z : E₂) : z ∈ H ↔ 0 < inner ℝ z heightNormal := by
    simp [H, heightNormal_eq, EuclideanSpace.inner_single_right]
  have hDB : (D : Set E₂) ∩ B = (H : Set E₂) ∩ B := by
    simp only [D, H, B, coe_euclideanHalfDisc, Opens.coe_mk]
    rw [inter_comm (ball _ _) _, inter_assoc, inter_self]
  have hcoeff := memLp_harmonicHeight_energy hRU ha
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_divMatrixGradient_normalCoord hU ha
  have hF2 : MemLp F 2 (volume.restrict D) :=
    (hF.continuousOn.mono (closure_euclideanHalfDisc_subset hRU)).memLp_restrict_of_subset_isCompact
      (isBounded_euclideanHalfDisc R).isCompact_closure D.isOpen.measurableSet subset_closure 2
  have hμ := Measure.restrict_mono_set (volume : Measure E₂)
    (SetLike.coe_subset_coe.mpr (inf_le_left : D ⊓ B ≤ D))
  have hBU : (B : Set E₂) ⊆ U := ball_subset_closedBall.trans hRU
  have hVB : closure (V : Set E₂) ⊆ B := by
    refine (closure_minimal ball_subset_closedBall isClosed_closedBall).trans ?_
    exact closedBall_subset_ball (by linarith)
  have hQ := forall_exists_value_eq_value_restrictL_of_halfSpace hH hDB hEll.pos
    (fun z hz ξ ↦ by rw [matrixBilinearForm_self]; exact hEll.lower_bound hz.1 ξ)
    (fun i j ↦ (ha i j).mono hBU) (hF.mono hBU)
    (fun φ ↦ by
      let q : W1p0 volume (D ⊓ B) 2 := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      have h := forall_energyFormH1_restrictL_eq_setIntegral inf_le_left
        (hcoeff.mono_measure hμ) (harmonicHeight_correction_eq_forall_test hRU ha hg hv)
        (hF2.mono_measure hμ) q
      exact h.trans (integral_congr_ae <|
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono fun z hz ↦ by
          simpa only [q, Subtype.coe_mk] using congrArg (F z * ·) hz))
    (fun _ _ hψ hψc _ ↦ W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hw)
    (isBounded_ball.isCompact_closure) hVB
  have hDV : D ⊓ V = euclideanHalfDisc (R / 2) := euclideanHalfDisc_inf_ball (by linarith)
  have hcon := (convex_euclideanHalfDisc (R / 2)).exists_contDiffOn_closure_ae_eq_of_forall_wkp
    (u := W1p.value (v - g))
  refine hcon fun k ↦ ?_
  obtain ⟨Q, hQk⟩ := hQ k
  have hvQ : Wkp.value k Q =ᵐ[volume.restrict (D ⊓ V)] W1p.value (v - g) :=
    hQk ▸ W1p.value_restrictL_ae inf_le_left (v - g)
  have hwQ : ∃ W : Wkp volume (D ⊓ V) 2 k,
      Wkp.value k W =ᵐ[volume.restrict (D ⊓ V)] W1p.value (v - g) := ⟨Q, hvQ⟩
  exact hDV ▸ hwQ

/-! ### The exponential barrier -/

private def heightBarrier (R k : ℝ) (x : E₂) : ℝ :=
  (R / (Real.exp (k * R) - 1)) * (Real.exp (k * x 1) - 1)

private def heightBarrierSlope (R k : ℝ) (x : E₂) : ℝ :=
  (R / (Real.exp (k * R) - 1) * k) * Real.exp (k * x 1)

private theorem contDiff_heightBarrier (R k : ℝ) : ContDiff ℝ ∞ (heightBarrier R k) := by
  unfold heightBarrier
  -- Use the bundled projection so `fun_prop` can see the smooth coordinate map.
  change ContDiff ℝ ∞ (fun x ↦ _ * (Real.exp (k * EuclideanSpace.proj 1 x) - 1))
  fun_prop

private theorem heightBarrier_le_normal {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
    {x : E₂} (hx : x ∈ euclideanHalfDisc R) : heightBarrier R k x ≤ x 1 := by
  have hx0 := (mem_euclideanHalfDisc.1 hx).2.le
  have hxR : x 1 ≤ R := by
    have hnorm := PiLp.norm_apply_le (p := 2) x 1
    rw [Real.norm_eq_abs, abs_of_nonneg hx0] at hnorm
    exact hnorm.trans (mem_ball_zero_iff.1 (mem_euclideanHalfDisc.1 hx).1).le
  let t := x 1 / R
  have ht : 0 ≤ t := div_nonneg hx0 hR.le
  have ht1 : t ≤ 1 := (div_le_one hR).2 hxR
  have hconv : Real.exp ((1 - t) • (0 : ℝ) + t • (k * R)) ≤
      (1 - t) • Real.exp 0 + t • Real.exp (k * R) :=
    convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (k * R))
      (sub_nonneg.2 ht1) ht (sub_add_cancel _ _)
  have he : (1 - t) • (0 : ℝ) + t • (k * R) = k * x 1 := by
    simp only [smul_eq_mul]
    dsimp [t]
    field_simp
    ring
  rw [he, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
  have hden : 0 < Real.exp (k * R) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hk hR))
  have h : Real.exp (k * x 1) - 1 ≤ t * (Real.exp (k * R) - 1) := by linarith
  calc
    heightBarrier R k x ≤ (R / (Real.exp (k * R) - 1)) * (t * (Real.exp (k * R) - 1)) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hR.le hden.le)
    _ = x 1 := by
      dsimp [t]
      have hden' : Real.exp (R * k) - 1 ≠ 0 := by
        simpa only [mul_comm R k] using hden.ne'
      field_simp [hR.ne', hden.ne', hden']

private theorem heightBarrierSlope_pos {R k : ℝ} (hR : 0 < R) (hk : 0 < k) (x : E₂) :
    0 < heightBarrierSlope R k x := by
  have hden := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hk hR))
  exact mul_pos (mul_pos (div_pos hR hden) hk) (Real.exp_pos _)

/-- The derivative of `x ↦ exp (k * x 1)`, shared by the barrier and its slope. -/
private theorem hasFDerivAt_exp_mul_coord (k : ℝ) (x : E₂) :
    HasFDerivAt (fun y : E₂ ↦ Real.exp (k * y 1))
      ((k * Real.exp (k * x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have h := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul k).exp
  simp only [EuclideanSpace.coe_proj, smul_smul] at h
  exact h.congr_fderiv (by rw [mul_comm])

private theorem hasFDerivAt_heightBarrier (R k : ℝ) (x : E₂) :
    HasFDerivAt (heightBarrier R k)
      (heightBarrierSlope R k x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have h := ((hasFDerivAt_exp_mul_coord k x).sub_const 1).const_mul (R / (Real.exp (k * R) - 1))
  refine h.congr_fderiv ?_
  rw [smul_smul, heightBarrierSlope]
  congr 1
  ring

private theorem fderiv_heightBarrierSlope (R k : ℝ) (x : E₂) :
    fderiv ℝ (heightBarrierSlope R k) x =
      (heightBarrierSlope R k x * k) • EuclideanSpace.proj 1 := by
  have h : HasFDerivAt (heightBarrierSlope R k) _ x :=
    (hasFDerivAt_exp_mul_coord k x).const_mul (R / (Real.exp (k * R) - 1) * k)
  rw [h.fderiv, smul_smul, heightBarrierSlope]
  congr 1
  ring

private theorem fderiv_heightBarrier (R k : ℝ) :
    fderiv ℝ (heightBarrier R k) =
      fun x ↦ heightBarrierSlope R k x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
  funext fun x ↦ (hasFDerivAt_heightBarrier R k x).fderiv

private theorem differentiable_heightBarrierSlope (R k : ℝ) :
    Differentiable ℝ (heightBarrierSlope R k) := by
  unfold heightBarrierSlope
  -- Use the bundled projection rather than evaluation on the PiLp carrier.
  change Differentiable ℝ (fun z ↦ _ * Real.exp (k * EuclideanSpace.proj 1 z))
  fun_prop

/-- By the product rule `divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul`, the
divergence of the barrier is its slope times the divergence of the normal coordinate plus the
rate times the normal coefficient. -/
private theorem divMatrixGradient_heightBarrier {R k : ℝ} {x : E₂}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y ↦ a y i j) x) :
    divMatrixGradient a (heightBarrier R k) x =
      heightBarrierSlope R k x * (divMatrixGradient a (fun y ↦ y 1) x +
        k * matrixBilinearForm (a x) heightNormal heightNormal) := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hB : DifferentiableAt ℝ (fderiv ℝ (heightBarrier R k)) x := by
    rw [fderiv_heightBarrier]
    exact ((differentiable_heightBarrierSlope R k) x).smul_const P
  have hN : DifferentiableAt ℝ (fderiv ℝ (fun y : E₂ ↦ y 1)) x := by
    rw [fderiv_normalCoord]
    exact differentiableAt_const _
  have hHess : fderiv ℝ (fderiv ℝ (heightBarrier R k)) x =
      (fderiv ℝ (heightBarrierSlope R k) x).smulRight P := by
    rw [fderiv_heightBarrier]
    exact fderiv_smul_const ((differentiable_heightBarrierSlope R k) x) P
  rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul ha hB,
    divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul ha hN, hHess,
    fderiv_heightBarrierSlope, fderiv_heightBarrier, fderiv_normalCoord]
  simp [P, Fin.sum_univ_two, heightNormal_eq, matrixBilinearForm_apply, Matrix.mulVec,
    dotProduct]
  ring

private theorem exists_divMatrixGradient_heightBarrier_nonneg {lam Lam : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hRU : closedBall 0 R ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam) :
    ∃ k > 0, ∀ x ∈ euclideanHalfDisc R, 0 ≤ divMatrixGradient a (heightBarrier R k) x := by
  let d := divMatrixGradient a fun y : E₂ ↦ y 1
  have hd : ContinuousOn d (closure (euclideanHalfDisc R : Set E₂)) :=
    (contDiffOn_divMatrixGradient_normalCoord hU ha).continuousOn.mono
      (closure_euclideanHalfDisc_subset hRU)
  obtain ⟨m, hm⟩ := (isBounded_euclideanHalfDisc R).isCompact_closure.bddBelow_image hd
  let k := (|m| + 1) / lam
  have hk : 0 < k := div_pos (by positivity) hEll.pos
  refine ⟨k, hk, fun x hx ↦ ?_⟩
  have hxU : x ∈ U := closure_euclideanHalfDisc_subset hRU (subset_closure hx)
  have ha' (i j : Fin 2) : DifferentiableAt ℝ (fun y ↦ a y i j) x :=
    ((ha i j).differentiableOn (by simp) x hxU).differentiableAt (hU.mem_nhds hxU)
  have hm' : m ≤ d x := hm (mem_image_of_mem d (subset_closure hx))
  have he : lam ≤ matrixBilinearForm (a x) heightNormal heightNormal := by
    rw [matrixBilinearForm_self]
    simpa only [norm_heightNormal, one_pow, mul_one] using hEll.lower_bound hx heightNormal
  have hk' : k * lam = |m| + 1 := div_mul_cancel₀ _ hEll.pos.ne'
  have hcomp := mul_le_mul_of_nonneg_left he hk.le
  rw [hk'] at hcomp
  rw [divMatrixGradient_heightBarrier ha']
  refine mul_nonneg (heightBarrierSlope_pos hR hk x).le ?_
  linarith [neg_abs_le m]

private theorem heightBarrier_le_weakHarmonicHeight {lam Lam : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hRU : closedBall 0 R ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam)
    {v g : W1p volume (euclideanHalfDisc R) 2}
    (hw : v - g ∈ w1p0Submodule volume (euclideanHalfDisc R) 2)
    (hg : W1p.value g =ᵐ[volume.restrict (euclideanHalfDisc R)] fun x ↦ x 1)
    (hv : ∀ w : W1p0 volume (euclideanHalfDisc R) 2, energyFormH1 a 0 0 v w = 0) :
    ∃ k > 0, heightBarrier R k ≤ᵐ[volume.restrict (euclideanHalfDisc R)] W1p.value v := by
  let Ω := euclideanHalfDisc R
  obtain ⟨k, hk, hd⟩ := exists_divMatrixGradient_heightBarrier_nonneg hR hU hRU ha hEll
  let B := heightBarrier R k
  have hΩR : (Ω : Set E₂) ⊆ closedBall 0 R :=
    subset_closure.trans (closure_euclideanHalfDisc_subset_closedBall R)
  have hcl : closure (Ω : Set E₂) ⊆ U := closure_euclideanHalfDisc_subset hRU
  obtain ⟨b, hb, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) isOpen_univ ((contDiff_heightBarrier R k).of_le (by simp)).contDiffOn
    (isCompact_closedBall (0 : E₂) R) hΩR (subset_univ _)
  have hle : W1p.value b ≤ᵐ[volume.restrict Ω] W1p.value g := by
    filter_upwards [hb, hg, ae_restrict_mem Ω.isOpen.measurableSet] with x hbx hgx hx
    rw [hbx, hgx]
    exact heightBarrier_le_normal hR hk hx
  have hcoeff := memLp_harmonicHeight_energy hRU ha
  obtain ⟨C, hC, hcoer⟩ := harmonicHeight_coercive
    (harmonicHeight_coeff_measurable hRU ha) hEll hcoeff
  have hdC : ContinuousOn (divMatrixGradient a B) (closure (Ω : Set E₂)) :=
    (contDiffOn_divMatrixGradient (k := 0) hU (fun i j ↦ (ha i j).of_le (by simp))
      ((contDiff_heightBarrier R k).contDiffOn.of_le (by simp))).continuousOn.mono hcl
  have hdLp : MemLp (divMatrixGradient a B) 2 (volume.restrict Ω) :=
    hdC.memLp_restrict_of_subset_isCompact (isBounded_euclideanHalfDisc R).isCompact_closure
      Ω.isOpen.measurableSet subset_closure 2
  have hq (i : Fin 2) : ContDiffOn ℝ 1 (fun x ↦ matrixBilinearForm (a x)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (∇ B x)) Ω :=
    contDiffOn_matrixBilinearForm_apply
      (fun i j ↦ ((ha i j).mono (subset_closure.trans hcl)).of_le (by simp)) contDiffOn_const
      ((contDiff_heightBarrier R k).gradient_right (m := 1) (by simp)).contDiffOn
  refine ⟨k, hk, ?_⟩
  have h := value_le_of_energyFormH1_le hcoeff
    (W1p.posPart_sub_mem_w1p0Submodule_of_le (by norm_num) hw hle) hC
    (fun w ↦ by simpa only [pow_two, ← mul_assoc, energyFormH1L0_apply] using hcoer w) ?_
  · filter_upwards [hb, h] with x hbx hx
    exact hbx ▸ hx
  · intro w hwn
    simp only [← Pi.zero_def]
    have hB1 : ContDiffOn ℝ 1 B Ω := ((contDiff_heightBarrier R k).of_le (by simp)).contDiffOn
    rw [hv w, hB1.energyFormH1_eq_neg_setIntegral_divMatrixGradient hq hcoeff hdLp hb w]
    apply neg_nonpos.2 (integral_nonneg_of_ae ?_)
    filter_upwards [hwn, ae_restrict_mem Ω.isOpen.measurableSet] with x hwx hx
    exact mul_nonneg hwx (hd x hx)

/-! ### The smooth height -/

private theorem divMatrixGradient_harmonicHeight_eq_zero {ρ : ℝ} (hρR : ρ ≤ R)
    (hRU : closedBall 0 R ⊆ U) (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    {v : W1p volume (euclideanHalfDisc R) 2}
    (hv : ∀ w : W1p0 volume (euclideanHalfDisc R) 2, energyFormH1 a 0 0 v w = 0)
    {V : E₂ → ℝ} (hV : ContDiffOn ℝ ∞ V (ball 0 ρ))
    (hvV : W1p.value v =ᵐ[volume.restrict (euclideanHalfDisc ρ)] V) :
    ∀ x ∈ euclideanHalfDisc ρ, divMatrixGradient a V x = 0 := by
  let Ω := euclideanHalfDisc ρ
  have hΩ := euclideanHalfDisc_mono hρR
  have hB : (Ω : Set E₂) ⊆ ball 0 ρ := euclideanHalfDisc_subset_ball ρ
  have hΩU : (Ω : Set E₂) ⊆ U :=
    hB.trans ((ball_subset_ball hρR).trans (ball_subset_closedBall.trans hRU))
  have hq (i : Fin 2) : ContDiffOn ℝ 1 (fun x ↦ matrixBilinearForm (a x)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (∇ V x)) Ω :=
    contDiffOn_matrixBilinearForm_apply (fun i j ↦ ((ha i j).mono hΩU).of_le (by simp))
      contDiffOn_const ((hV.gradient_of_isOpen isOpen_ball (m := 1) (by simp)).mono hB)
  have hcoeff := (memLp_harmonicHeight_energy hRU ha).mono_measure
    (Measure.restrict_mono_set volume hΩ)
  have hzero (φ : 𝓓(Ω, ℝ)) :
      energyFormH1 a 0 0 (W1p.restrictL hΩ v) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, (0 : E₂ → ℝ) x * φ x := by
    have h := forall_energyFormH1_restrictL_eq_setIntegral hΩ hcoeff
      (f := (0 : E₂ → ℝ)) (fun ψ ↦ by
        simpa using hv ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩) MemLp.zero
      ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    simpa using h
  intro x hx
  exact (((hV.of_le (by simp)).mono hB).divMatrixGradient_eq_neg_of_forall_energyFormH1_eq
    hq continuousOn_const ((W1p.value_restrictL_ae hΩ v).trans hvV) hzero x hx).trans neg_zero

private theorem heightBarrier_slope_le_of_le {R k ρ : ℝ} (hρ : 0 < ρ) {V : E₂ → ℝ}
    (hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0)
    (hle : ∀ x ∈ euclideanHalfDisc ρ, heightBarrier R k x ≤ V x) :
    heightBarrierSlope R k 0 ≤ fderiv ℝ V 0 heightNormal := by
  have hB := (hasFDerivAt_heightBarrier R k 0).hasLineDerivAt heightNormal
  have hD := hV.hasFDerivAt.hasLineDerivAt heightNormal
  have h₀ : heightBarrier R k (0 : E₂) = 0 := by simp [heightBarrier]
  have hbe : (heightBarrierSlope R k 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) heightNormal =
      heightBarrierSlope R k 0 := by simp [heightNormal_apply]
  rw [hbe] at hB
  apply le_of_tendsto_of_tendsto hB.tendsto_slope_zero_right hD.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
  have hx : t • heightNormal ∈ euclideanHalfDisc ρ := by
    refine mem_euclideanHalfDisc.2 ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · simpa [norm_smul, norm_heightNormal, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
    · simpa [PiLp.smul_apply, heightNormal_apply] using ht.1
  simp only [zero_add, h₀, hV0, sub_zero, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hle _ hx) (inv_nonneg.2 ht.1.le)

/-- A uniformly elliptic coefficient field, smooth on an open neighbourhood `U` of the closed disc
of radius `R`, admits a local harmonic height at the flat boundary of the half-disc. The height
`V` is smooth on a smaller ball, solves `div(a ∇V) = 0` in the smaller half-disc, vanishes on the
flat side, and has strictly positive inward normal derivative at the centre. -/
theorem exists_smooth_harmonicHeight {lam Lam : ℝ} (hR : 0 < R) (hU : IsOpen U)
    (hRU : closedBall 0 R ⊆ U) (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∃ V : E₂ → ℝ, ContDiffOn ℝ ∞ V (ball 0 ρ) ∧
      (∀ x ∈ euclideanHalfDisc ρ, divMatrixGradient a V x = 0) ∧
      (∀ x ∈ ball 0 ρ, x 1 = 0 → V x = 0) ∧
      0 < fderiv ℝ V 0 (EuclideanSpace.single 1 1) := by
  obtain ⟨v, g, hw, hg, -, hv⟩ :=
    exists_weak_harmonicHeight (harmonicHeight_coeff_measurable hRU ha) hEll
  obtain ⟨f, hf, hwf⟩ := exists_smooth_harmonicHeight_correction hR hU hRU ha hEll hw hg hv
  obtain ⟨ρ, hρ, hρR, F, hF, hFf⟩ :=
    exists_contDiffOn_ball_eqOn_of_contDiffOn_closure_euclideanHalfDisc (n := ⊤)
      (by linarith) hf
  have hρR' : ρ < R := hρR.trans (by linarith)
  let Ω := euclideanHalfDisc ρ
  let V := fun x : E₂ ↦ F x + x 1
  have hV : ContDiffOn ℝ ∞ V (ball 0 ρ) := hF.add contDiff_normalCoord.contDiffOn
  have hvV : W1p.value v =ᵐ[volume.restrict Ω] V := by
    have hr := euclideanHalfDisc_mono hρR.le
    have hr' := euclideanHalfDisc_mono hρR'.le
    have hval := ae_restrict_of_ae_restrict_of_subset hr' (W1p.value_sub_ae v g)
    have hg' := ae_restrict_of_ae_restrict_of_subset hr' hg
    have hfw := ae_restrict_of_ae_restrict_of_subset hr hwf
    filter_upwards [hval, hg', hfw, ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ h₂ h₃ hx
    have hx' := mem_euclideanHalfDisc.1 hx
    have he := hFf ⟨hx'.1, hx'.2.le⟩
    dsimp only [V]
    rw [Pi.sub_apply, h₂] at h₁
    linarith
  have hseam (x : E₂) (hx : x ∈ ball 0 ρ) (h0 : x 1 = 0) : V x = 0 := by
    have h := W1p.eq_zero_on_flat_of_mem_w1p0Submodule_of_continuousOn (by norm_num) (by linarith)
      (by linarith) hw hf.continuousOn hwf
      (ball_subset_closedBall (ball_subset_ball hρR.le hx)) h0
    simp only [V, hFf ⟨hx, h0.ge⟩, h, h0, zero_add]
  obtain ⟨k, hk, hbar⟩ := heightBarrier_le_weakHarmonicHeight hR hU hRU ha hEll hw hg hv
  have hle : ∀ x ∈ Ω, heightBarrier R k x ≤ V x :=
    ContinuousOn.le_of_ae_le (μ := volume) Ω.isOpen
      (contDiff_heightBarrier R k).continuous.continuousOn
      (hV.continuousOn.mono (euclideanHalfDisc_subset_ball ρ))
      (by
        have hbar' : heightBarrier R k ≤ᵐ[volume.restrict Ω] W1p.value v :=
          ae_restrict_of_ae_restrict_of_subset (euclideanHalfDisc_mono hρR'.le) hbar
        filter_upwards [hbar', hvV] with x hx he
        exact he ▸ hx)
  have h0 : (0 : E₂) ∈ ball 0 ρ := mem_ball_self hρ
  have hV' : DifferentiableAt ℝ V 0 :=
    (hV.differentiableOn (by simp) 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
  exact ⟨ρ, hρ, hρR', V, hV, divMatrixGradient_harmonicHeight_eq_zero hρR'.le hRU ha hv hV hvV,
    hseam, heightNormal_eq ▸ (heightBarrierSlope_pos hR hk 0).trans_le
      (heightBarrier_slope_le_of_le hρ hV' (hseam 0 h0 (by simp)) hle)⟩

end TauCeti.PDE
