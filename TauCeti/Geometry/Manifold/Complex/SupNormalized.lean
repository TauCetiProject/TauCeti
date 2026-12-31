/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarHermitianForm
public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
public import TauCeti.Geometry.Manifold.Complex.Laplacian
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.LaplacianBound
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Chart
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Volume
import TauCeti.Geometry.Manifold.Complex.Laplacian.Kahler
import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.WeakHarnack
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Measure.Restrict.Chain.Pointwise

/-!
# `L¹` bounds for functions normalized by their supremum

Let `X` be a compact connected complex manifold of dimension `n` with a Hermitian metric, given by
its fundamental form `κ`. This file bounds `∫ (-φ) κⁿ` for two classes of `C²` functions `φ` with
`sup φ = 0`:

* **quasi-plurisubharmonic functions**: `α + i ∂∂bar φ ≥ 0` for a fixed continuous two-form `α`. The
  metric need not be Kähler, and `α` need not be closed;
* **subsolutions of the complex Laplacian**: `Δ_κ φ ≥ -A` for a constant `A`, when `κ` is closed.

The bound depends only on `X`, `κ` and `α`, respectively on `X`, `κ` and `A`. Both follow from
inequalities at every point `x` for functions `φ ≤ 0` without any normalization,

`∫ (-φ) κⁿ ≤ C (1 - φ x)`, respectively `∫ (-φ) κⁿ ≤ C (A - φ x)`,

evaluated at a maximum point.

In a holomorphic chart, a quasi-plurisubharmonic function has Euclidean Laplacian bounded below, and
the sub-mean-value inequality gives the estimate near a point. For a closed metric, `2 Δ_κ` is the
Laplace-Beltrami operator, and the weak Harnack inequality
`TauCeti.Manifold.exists_integral_riemannianVolume_le_mul_add_of_laplaceBeltrami_le` applies.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.exists_formPowIntegral_neg_le_mul_one_sub_of_ddbar_nonneg` and
  `TauCeti.SmoothTwoForm.Compatible.exists_formPowIntegral_neg_le_of_ddbar_nonneg`: the bounds for
  quasi-plurisubharmonic functions.
* `SmoothTwoForm.Compatible.exists_formPowIntegral_neg_le_mul_sub_of_neg_le_complexLaplacian`
  and `SmoothTwoForm.Compatible.exists_formPowIntegral_neg_le_of_neg_le_complexLaplacian`:
  the bounds for subsolutions of the complex Laplacian of a Kähler metric.

## References

* V. Guedj, A. Zeriahi, *Intrinsic capacities on compact Kähler manifolds*, J. Geom. Anal. 15
  (2005), Proposition 1.7.
* B. Guo, D. H. Phong, F. Tong, *On `L^∞` estimates for complex Monge-Ampère equations*,
  Ann. of Math. 198 (2023).
-/

public section

noncomputable section

open Bundle Complex MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Laplacian Manifold TauCeti.ComplexManifold Topology

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {ψ : X → ℝ}

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E X

section Local

attribute [local instance] InnerProductSpace.complexToReal

/-- In linear coordinates `L` which carry a unitary frame of `F` to the coordinate frame of the
chart at `z`, a quasi-plurisubharmonic function has Laplacian bounded below in terms of the diagonal
entries of the matrix of `α`. -/
private theorem laplacian_neg_comp_chartAt_symm_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ F)
    (L : F ≃L[ℂ] E) (hL : ∀ i, L (b i) = finBasis ℂ E i) (z : X)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ)
    (hpos : ∀ x, ∀ v : E, 0 ≤ (ddbarHermitianForm E α ψ x v v).re) {w : F}
    (hw : L w ∈ (chartAt E z).target) {M : ℝ}
    (hM : ∀ i, (chartFormMatrix z (twoFormHermitianForm E α) ((chartAt E z).symm (L w)) i i).re ≤
      M) :
    Δ (fun w ↦ -ψ ((chartAt E z).symm (L w))) w ≤ finrank ℝ F * M := by
  have : IsManifold 𝓘(ℂ, E) 2 X := .of_le (n := ∞) (by simp)
  have hy := (chartAt E z).map_target hw
  have : IsManifold 𝓘(ℝ, E) 2 X := .of_le (n := ∞) (by simp)
  have hf : ContDiffAt ℝ 2 (ψ ∘ (chartAt E z).symm) (L w) :=
    (contDiffOn_comp_chartAt_symm hψ z).contDiffAt ((chartAt E z).open_target.mem_nhds hw)
  have hlevi (i : Fin (finrank ℂ E)) :
      leviForm ((ψ ∘ (chartAt E z).symm) ∘ L) w (b i) (b i) =
        leviForm (ψ ∘ (chartAt E z).symm) (L w) (finBasis ℂ E i) (finBasis ℂ E i) := by
    rw [leviForm_comp_apply hf L.contDiff.contDiffAt, L.fderiv]
    simp [hL]
  have hterm (i : Fin (finrank ℂ E)) :
      -M ≤ 2 * (leviForm ((ψ ∘ (chartAt E z).symm) ∘ L) w (b i) (b i)).re := by
    have h := hpos ((chartAt E z).symm (L w))
      (tangentCoordChange 𝓘(ℂ, E) z ((chartAt E z).symm (L w)) ((chartAt E z).symm (L w))
        (finBasis ℂ E i))
    have hMi := hM i
    rw [chartFormMatrix_apply] at hMi
    rw [ddbarHermitianForm_def, manifoldLeviForm_tangentCoordChange hy (hψ _),
      (chartAt E z).right_inv hw] at h
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at h
    rw [hlevi]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [← Finset.mul_sum, sum_re_leviForm_apply_self b, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hneg : Δ (fun w ↦ -ψ ((chartAt E z).symm (L w))) w =
      -Δ ((ψ ∘ (chartAt E z).symm) ∘ L) w :=
    congrFun (InnerProductSpace.laplacian_neg (f := (ψ ∘ (chartAt E z).symm) ∘ L)) w
  have hdim : (finrank ℝ F : ℝ) = 2 * finrank ℂ E := by
    rw [finrank_real_of_complex, ← finrank_eq_card_basis b.toBasis |>.trans (Fintype.card_fin _)]
    push_cast
    ring
  rw [hneg, hdim]
  linarith

variable [MeasurableSpace X] [BorelSpace X] [LindelofSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Around the point with chart coordinates `L w₀` there is a neighbourhood, covered by the ball of
radius `r` about `w₀` in the coordinates `L` of the chart, on which Riemannian integrals are bounded
by Euclidean ones. The chart is defined on the closed ball of radius `3r`. -/
private theorem exists_mem_nhds_setIntegral_le_mul_setIntegral_ball {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [MeasurableSpace F] [BorelSpace F] (L : F ≃L[ℂ] E) (z : X) :
    ∃ (w₀ : F) (r : ℝ), 0 < r ∧ closedBall w₀ (3 * r) ⊆ L ⁻¹' (chartAt E z).target ∧
      ∃ V ∈ 𝓝 z, (∀ x ∈ V, ∃ w ∈ ball w₀ r, (chartAt E z).symm (L w) = x) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ u : X → ℝ, Continuous u → (∀ x, 0 ≤ u x) →
          ∫ y in V, u y ∂riemannianVolume 𝓘(ℝ, E) X ≤
            D * ∫ w in ball w₀ r, u ((chartAt E z).symm (L w)) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  set c := chartAt E z
  let e : E ≃L[ℝ] F := (L.symm.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  have he (w : F) : e.symm w = L w := e.symm_apply_eq.2 (L.symm_apply_apply w).symm
  have hO : IsOpen (L ⁻¹' c.target) := c.open_target.preimage L.continuous
  obtain ⟨ε, hε, hεt⟩ := nhds_basis_closedBall.mem_iff.1
    (hO.mem_nhds (show L.symm (c z) ∈ L ⁻¹' c.target by simp [c]))
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r = ε := ⟨ε / 3, by positivity, by ring⟩
  set w₀ := L.symm (c z)
  have hK := isCompact_closedBall w₀ (3 * r)
  have hball : ball w₀ r ⊆ closedBall w₀ (3 * r) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  obtain ⟨D, hD, hle⟩ :=
    exists_setLIntegral_inter_preimage_le_mul_setLIntegral_comp_extChartAt_symm
      (I := 𝓘(ℝ, E)) (M := X) e z (V := ball w₀ r) isOpen_ball hK hball
      (fun w hw ↦ by simpa [he] using hεt hw)
  refine ⟨w₀, r, hr, hεt, (extChartAt 𝓘(ℝ, E) z).source ∩
      extChartAt 𝓘(ℝ, E) z ⁻¹' (e.symm '' ball w₀ r), (isOpen_extChartAt_preimage' z
    (e.symm.toHomeomorph.isOpenMap _ isOpen_ball)).mem_nhds
      ⟨mem_extChartAt_source z, w₀, mem_ball_self hr, by simp [he, w₀, c]⟩,
    fun x ⟨hxs, w, hw, hwx⟩ ↦ ⟨w, hw, ?_⟩, D.toReal, ENNReal.toReal_nonneg, fun u hu hu₀ ↦ ?_⟩
  · have hwx' : L w = c x := by simpa [he] using hwx
    rw [hwx', c.left_inv (by simpa using hxs)]
  have hui : IntegrableOn (fun w ↦ u (c.symm (L w))) (ball w₀ r) :=
    ((hu.comp_continuousOn (c.continuousOn_symm.comp L.continuous.continuousOn hεt))
      |>.integrableOn_compact hK).mono_set hball
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hu₀) hu.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ hu₀ _) hui.aestronglyMeasurable,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hD hui.lintegral_lt_top.ne)
    (by simpa [he] using hle fun y ↦ ENNReal.ofReal (u y))

/-- The integral of a nonpositive quasi-plurisubharmonic function over a small neighbourhood of a
point is controlled by its values there. The unitary space `F` provides Euclidean coordinates. -/
private theorem exists_mem_nhds_setIntegral_neg_le_mul_of_ddbar_nonneg {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ F)
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (z : X) :
    ∃ V ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ →
      (∀ x, ∀ v : E, 0 ≤ (ddbarHermitianForm E α ψ x v v).re) → (∀ x, ψ x ≤ 0) →
      ∀ x ∈ V, ∫ y in V, -ψ y ∂riemannianVolume 𝓘(ℝ, E) X ≤ C * (-ψ x + 1) := by
  have : IsManifold 𝓘(ℝ, E) 2 X := .of_le (n := ∞) (by simp)
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  let L : F ≃L[ℂ] E := (b.toBasis.equiv (finBasis ℂ E) (Equiv.refl _)).toContinuousLinearEquiv
  have hL (i : Fin (finrank ℂ E)) : L (b i) = finBasis ℂ E i := by
    simpa [L] using b.toBasis.equiv_apply (b' := finBasis ℂ E) i (Equiv.refl _)
  obtain ⟨w₀, r, hr, hrt, V, hV, hVr, D, hD, hle⟩ :=
    exists_mem_nhds_setIntegral_le_mul_setIntegral_ball L z
  set c := chartAt E z
  -- The diagonal coefficients of `α` are bounded on the ball of radius `3r`.
  obtain ⟨M, hM⟩ := (isCompact_closedBall w₀ (3 * r)).exists_bound_of_continuousOn
    (f := fun w i ↦ chartFormMatrix z (twoFormHermitianForm E α) (c.symm (L w)) i i)
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.1 (continuousOn_pi.1
      ((continuousOn_chartFormMatrix_twoFormHermitianForm hα z).comp
        (c.continuousOn_symm.comp L.continuous.continuousOn hrt)
          fun w hw ↦ c.map_target (hrt hw)) i) i)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM w₀ (mem_closedBall_self (by positivity)))
  refine ⟨V, hV, D * (volume.real (ball (0 : F) (2 * r)) * (1 + 2 * M * r ^ 2)),
    by positivity, fun ψ hψ hpos hψ₀ x hx ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := hVr x hx
  have hU : ContDiffOn ℝ 2 (-fun w ↦ ψ (c.symm (L w))) (L ⁻¹' c.target) :=
    ((contDiffOn_comp_chartAt_symm hψ z).comp (L.contDiff.restrict_scalars ℝ).contDiffOn
      fun _ hw ↦ hw).neg
  have key := setIntegral_ball_le_mul_add_of_laplacian_le (μ := volume)
    (hU.mono (ball_subset_closedBall.trans hrt)) (fun _ _ ↦ neg_nonneg.2 (hψ₀ _)) hM₀
    (fun w hw ↦ laplacian_neg_comp_chartAt_symm_le b L hL z hψ hpos
      (hrt (ball_subset_closedBall hw)) fun i ↦ (re_le_norm _).trans
        ((norm_le_pi_norm (fun i ↦ chartFormMatrix z (twoFormHermitianForm E α)
          (c.symm (L w)) i i) i).trans (hM w (ball_subset_closedBall hw)))) hw
  refine (hle _ hψ.continuous.neg fun _ ↦ neg_nonneg.2 (hψ₀ _)).trans ?_
  rw [mul_assoc D, mul_assoc (volume.real _)]
  refine mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)) hD
  rw [Pi.neg_apply]
  have : 0 ≤ 2 * M * r ^ 2 := by positivity
  nlinarith [mul_nonneg this (neg_nonneg.2 (hψ₀ (c.symm (L w))))]

end Local

/-- A continuous function with supremum zero on a nonempty compact space is nonpositive and
vanishes somewhere. -/
private theorem exists_eq_zero_forall_nonpos_of_iSup_eq_zero {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [Nonempty Y] {f : Y → ℝ} (hf : Continuous f) (hsup : ⨆ y, f y = 0) :
    ∃ y, f y = 0 ∧ ∀ y', f y' ≤ 0 := by
  obtain ⟨y, hy⟩ := hf.exists_forall_ge_of_hasCompactSupport (.of_compactSpace f)
  have hy₀ : f y = 0 :=
    (IsGreatest.csSup_eq ⟨mem_range_self y, forall_mem_range.2 hy⟩).symm.trans hsup
  exact ⟨y, hy₀, fun y' ↦ (hy y').trans hy₀.le⟩

namespace SmoothTwoForm.Compatible

variable [CompactSpace X]

/-- **`L¹` bound for quasi-plurisubharmonic functions.** Let `κ` be the fundamental form of a
Hermitian metric on a compact connected complex manifold `X` of dimension `n`, and let `α` be a
continuous two-form. There is a constant `C > 0` such that every `C²` function `ψ ≤ 0` with
`α + i ∂∂bar ψ ≥ 0` satisfies `∫ (-ψ) κⁿ ≤ C (1 - ψ x)` at every point `x`. Neither form is assumed
closed. -/
theorem exists_formPowIntegral_neg_le_mul_one_sub_of_ddbar_nonneg [PreconnectedSpace X]
    (hκ : κ.Compatible J) (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ →
      (∀ x, ∀ v : E, 0 ≤ (ddbarHermitianForm E α ψ x v v).re) → (∀ x, ψ x ≤ 0) →
      ∀ x, formPowIntegral κ (fun y ↦ -ψ y) ≤ C * (1 - ψ x) := by
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContinuousRiemannianBundle E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨C, hC, h⟩ := exists_integral_le_mul_add_of_locally (μ := riemannianVolume 𝓘(ℝ, E) X)
    (ι := {ψ : X → ℝ // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ ∧
      (∀ x, ∀ v : E, 0 ≤ (ddbarHermitianForm E α ψ x v v).re) ∧ ∀ x, ψ x ≤ 0})
    (u := fun ψ x ↦ -ψ.val x) (N := fun _ ↦ 1)
    (fun ⟨_, _, _, hψ₀⟩ x ↦ neg_nonneg.2 (hψ₀ x)) (fun _ ↦ zero_le_one) fun z ↦ by
      obtain ⟨V, hV, C, hC, h⟩ := exists_mem_nhds_setIntegral_neg_le_mul_of_ddbar_nonneg
        (EuclideanSpace.basisFun (Fin (finrank ℂ E)) ℂ) hα z
      exact ⟨V, hV, C, hC, fun ⟨ψ, hψ, hpos, hψ₀⟩ ↦ h ψ hψ hpos hψ₀⟩
  refine ⟨(finrank ℂ E).factorial * C, by positivity, fun ψ hψ hpos hψ₀ x ↦ ?_⟩
  rw [hκ.formPowIntegral_eq_factorial_mul_integral (f := fun y ↦ -ψ y) hψ.continuous.neg
    (HasCompactSupport.of_compactSpace _), mul_assoc, sub_eq_neg_add]
  exact mul_le_mul_of_nonneg_left (h ⟨ψ, hψ, hpos, hψ₀⟩ x) (by positivity)

/-- **Uniform `L¹` bound for sup-normalized quasi-plurisubharmonic functions.** Let `κ` be the
fundamental form of a Hermitian metric on a compact connected complex manifold `X` of dimension `n`,
and let `α` be a continuous two-form. There is a constant `C > 0` such that every `C²` function `ψ`
with `α + i ∂∂bar ψ ≥ 0` and `sup ψ = 0` satisfies `∫ (-ψ) κⁿ ≤ C`. Neither form is assumed
closed. -/
theorem exists_formPowIntegral_neg_le_of_ddbar_nonneg [ConnectedSpace X]
    (hκ : κ.Compatible J) (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ →
      (∀ x, ∀ v : E, 0 ≤ (ddbarHermitianForm E α ψ x v v).re) → ⨆ x, ψ x = 0 →
      formPowIntegral κ (fun y ↦ -ψ y) ≤ C := by
  obtain ⟨C, hC, h⟩ := hκ.exists_formPowIntegral_neg_le_mul_one_sub_of_ddbar_nonneg hα
  refine ⟨C, hC, fun ψ hψ hpos hsup ↦ ?_⟩
  obtain ⟨x, hx₀, hx⟩ := exists_eq_zero_forall_nonpos_of_iSup_eq_zero hψ.continuous hsup
  simpa [hx₀] using h ψ hψ hpos hx x

/-- **`L¹` bound for subsolutions of the Kähler Laplacian.** Let `κ` be the fundamental form of a
Kähler metric on a compact connected complex manifold `X` of dimension `n`. There is a constant
`C > 0` such that, for every `A`, every `C²` function `φ ≤ 0` with `Δ_κ φ ≥ -A` satisfies
`∫ (-φ) κⁿ ≤ C (A - φ x)` at every point `x`. -/
theorem exists_formPowIntegral_neg_le_mul_sub_of_neg_le_complexLaplacian [PreconnectedSpace X]
    (hκ : κ.Compatible J) (hdκ : κ.IsClosed) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : X → ℝ) (A : ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ →
      (∀ x, -A ≤ complexLaplacian E κ φ x) → (∀ x, φ x ≤ 0) →
      ∀ x, formPowIntegral κ (fun y ↦ -φ y) ≤ C * (A - φ x) := by
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : IsManifold 𝓘(ℝ, E) 2 X := .of_le (n := ∞) (by simp)
  obtain ⟨C, hC, h⟩ := Manifold.exists_integral_riemannianVolume_le_mul_add_of_laplaceBeltrami_le
    (I := 𝓘(ℝ, E)) (M := X)
  refine ⟨(finrank ℂ E).factorial * (2 * C), by positivity, fun φ A hφ hle hφ₀ x ↦ ?_⟩
  have hneg := h (u := fun y ↦ -φ y) (A := 2 * A) hφ.neg (fun y ↦ neg_nonneg.2 (hφ₀ y))
    (fun y ↦ by
      have hc : complexLaplacian E κ (fun y ↦ -φ y) y = -complexLaplacian E κ φ y :=
        hκ.complexLaplacian_neg (hφ y)
      rw [← hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed hdκ (hφ.neg y), hc]
      linarith [hle y]) x
  rw [hκ.formPowIntegral_eq_factorial_mul_integral (f := fun y ↦ -φ y) hφ.continuous.neg
    (HasCompactSupport.of_compactSpace _), mul_assoc]
  refine mul_le_mul_of_nonneg_left (hneg.trans ?_) (by positivity)
  nlinarith [mul_nonneg hC.le (neg_nonneg.2 (hφ₀ x))]

/-- **Uniform `L¹` bound for sup-normalized subsolutions of the Kähler Laplacian.** Let `κ` be the
fundamental form of a Kähler metric on a compact connected complex manifold `X` of dimension `n`.
For every `A` there is a constant `C > 0`, depending only on `X`, `κ` and `A`, such that every `C²`
function `φ` with `Δ_κ φ ≥ -A` and `sup φ = 0` satisfies `∫ (-φ) κⁿ ≤ C`. -/
theorem exists_formPowIntegral_neg_le_of_neg_le_complexLaplacian [ConnectedSpace X]
    (hκ : κ.Compatible J) (hdκ : κ.IsClosed) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ →
      (∀ x, -A ≤ complexLaplacian E κ φ x) → ⨆ x, φ x = 0 →
      formPowIntegral κ (fun y ↦ -φ y) ≤ C := by
  obtain ⟨C, hC, h⟩ := hκ.exists_formPowIntegral_neg_le_mul_sub_of_neg_le_complexLaplacian hdκ
  refine ⟨C * (|A| + 1), by positivity, fun φ hφ hle hsup ↦ ?_⟩
  obtain ⟨x, hx₀, hx⟩ := exists_eq_zero_forall_nonpos_of_iSup_eq_zero hφ.continuous hsup
  refine (h φ A hφ hle hx x).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  linarith [le_abs_self A]

end SmoothTwoForm.Compatible

end TauCeti
