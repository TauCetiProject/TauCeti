/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.TestFunction
public import TauCeti.Analysis.Sobolev.WeakDeriv.Gradient
public import TauCeti.Analysis.Sobolev.W1p.ContDiff
public import TauCeti.Geometry.Euclidean.MinimalGraph.Equation.Linearization
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

/-!
# Weak linearization of the minimal graph equation at finite regularity

The normalized flux of a C² graph is C¹. Its actual derivative and the symmetry of the
second derivative identify the weak equation for each directional derivative with the
linearized divergence equation. On every relatively compact open subdomain, the derivative
has a native H¹ realization with the same value and gradient almost everywhere and with
zero principal energy against every compactly supported smooth test.

## References

* O. Chodosh, *Introduction to minimal surfaces*, proof of Lemma 19.1.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 13.
-/

public noncomputable section

open InnerProductSpace LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti.MinimalGraph

section Matrix

variable {ι : Type*} [Fintype ι]

/-- The actual flux Jacobian in the standard Euclidean orthonormal basis. -/
def fluxJacobianMatrix (p : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪EuclideanSpace.basisFun ι ℝ i,
    fluxJacobian p (EuclideanSpace.basisFun ι ℝ j)⟫_ℝ

/-- The entries of the flux Jacobian matrix are its orthonormal matrix coefficients. -/
@[simp] theorem fluxJacobianMatrix_apply (p : EuclideanSpace ℝ ι) (i j : ι) :
    fluxJacobianMatrix p i j = ⟪EuclideanSpace.basisFun ι ℝ i,
      fluxJacobian p (EuclideanSpace.basisFun ι ℝ j)⟫_ℝ := by rfl

/-- The matrix used by the native energy form is the genuine flux Jacobian. -/
theorem matrixBilinearForm_fluxJacobianMatrix (p η ξ : EuclideanSpace ℝ ι) :
    TauCeti.PDE.matrixBilinearForm (fluxJacobianMatrix p) η ξ =
      ⟪η, fluxJacobian p ξ⟫_ℝ := by
  let b := EuclideanSpace.basisFun ι ℝ
  have hs : ξ = ∑ j, ⟪ξ, b j⟫_ℝ • b j := by
    simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm] using (b.sum_repr ξ).symm
  have hcomp (i) : ⟪b i, fluxJacobian p ξ⟫_ℝ =
      ∑ j, ⟪b i, fluxJacobian p (b j)⟫_ℝ * ⟪ξ, b j⟫_ℝ := by
    conv_lhs => rw [hs, map_sum, inner_sum]
    simp only [map_smul, inner_smul_right]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [← b.sum_inner_mul_inner η (fluxJacobian p ξ)]
  simp only [fluxJacobianMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum, hcomp, b, EuclideanSpace.inner_basisFun_real]

/-- The coefficient matrix depends smoothly on the gradient variable. -/
theorem contDiff_fluxJacobianMatrix (i j : ι) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ ι ↦ fluxJacobianMatrix p i j) := by
  simp only [fluxJacobianMatrix_apply]
  exact contDiff_const.inner ℝ (contDiff_fluxJacobian.clm_apply contDiff_const)

end Matrix

section WeakEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ}

private theorem fderiv_areaFlux_apply_of_contDiffAt {x : E} (hu : ContDiffAt ℝ 2 u x) (e : E) :
    fderiv ℝ (areaFlux u) x e =
      fluxJacobian (∇ u x) (∇ (fun y ↦ fderiv ℝ u y e) x) := by
  rw [fderiv_areaFlux, ContinuousLinearMap.comp_apply]
  congr 1
  apply ext_inner_right ℝ
  intro v
  rw [TauCeti.inner_fderiv_gradient, iteratedFDeriv_two_apply, inner_gradient_left,
    TauCeti.fderiv_clm_apply_const_apply
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  exact hu.isSymmSndFDerivAt (by norm_num) e v

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E}

/-- A C² solution of the native graph equation has divergence-free actual area flux. -/
theorem integral_inner_areaFlux_gradient_eq_zero
    (hu : ContDiffOn ℝ 2 u Ω) (hPDE : ∀ x ∈ Ω, nondivergenceOperator u x = 0)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, ⟪areaFlux u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 := by
  have hF : HasWeakFDerivOn μ Ω (areaFlux u) (fderiv ℝ (areaFlux u)) :=
    (contDiffOn_areaFlux (n := 1) Ω.isOpen hu).hasWeakFDerivOn_fderiv
  rw [TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient
    φ (areaFlux u) φ.tsupport_subset]
  have h := hF.integral_inner_gradient_eq_neg_integral_smul_trace φ
  have hz : ∫ x, (φ : E → ℝ) x •
      LinearMap.trace ℝ E (fderiv ℝ (areaFlux u) x).toLinearMap ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with x
    by_cases hx : x ∈ Ω
    · have hg := (((hu x hx).contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hp := (fluxDivergence_eq_zero_iff hg).mpr (hPDE x hx)
      rw [fluxDivergence_def] at hp
      simp only [hp, smul_zero, Pi.zero_apply]
    · simp only [φ.zero_on_compl hx, Pi.zero_apply, zero_smul]
  simpa only [real_inner_comm, hz, neg_zero] using h

/-- Every directional derivative of a C² graph solution solves
the actual linearized weak equation. -/
theorem integral_inner_fluxJacobian_gradient_fderiv_eq_zero
    (hu : ContDiffOn ℝ 2 u Ω) (hPDE : ∀ x ∈ Ω, nondivergenceOperator u x = 0)
    (e : E) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, ⟪fluxJacobian (∇ u x) (∇ (fun y ↦ fderiv ℝ u y e) x),
      ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 := by
  have hF : HasWeakFDerivOn μ Ω (areaFlux u) (fderiv ℝ (areaFlux u)) :=
    (contDiffOn_areaFlux (n := 1) Ω.isOpen hu).hasWeakFDerivOn_fderiv
  have h := TauCeti.integral_inner_gradient_lineDeriv_eq_neg
    (hF.hasWeakLineDerivOn e) φ
  rw [integral_inner_areaFlux_gradient_eq_zero hu hPDE (∂_{e} φ)] at h
  calc
    _ = ∫ x in Ω, ⟪fderiv ℝ (areaFlux u) x e, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [fderiv_areaFlux_apply_of_contDiffAt ((hu x hx).contDiffAt
        (Ω.isOpen.mem_nhds hx))]
    _ = 0 := neg_eq_zero.mp h.symm

end WeakEquation

section Realization

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω V : Opens (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}

/-- On a relatively compact subdomain, a C² graph derivative has an actual native H¹ realization
solving the linearized equation. Its value and gradient agree with the classical ones. -/
theorem exists_w1p_energy_eq_zero_of_contDiffOn_two
    (hu : ContDiffOn ℝ 2 u Ω) (hPDE : ∀ x ∈ Ω, nondivergenceOperator u x = 0)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Ω) (e : EuclideanSpace ℝ ι) :
    ∃ w : W1p μ V 2,
      W1p.value w =ᵐ[μ.restrict V] (fun x ↦ fderiv ℝ u x e) ∧
      W1p.gradient w =ᵐ[μ.restrict V] ∇ (fun x ↦ fderiv ℝ u x e) ∧
      ∀ φ : 𝓓(V, ℝ), TauCeti.PDE.energyFormH1
        (fun x ↦ fluxJacobianMatrix (∇ u x)) 0 0 w (W1p.ofTestFunctionₗ μ V 2 φ) = 0 := by
  have hv : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ u x e) Ω :=
    (hu.fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply contDiffOn_const
  obtain ⟨w, hw, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := μ) (p := 2) (Omega := V) Ω.isOpen hv hVc subset_closure hVΩ
  refine ⟨w, hw, hgrad, fun φ ↦ ?_⟩
  rw [TauCeti.PDE.energyFormH1_test_eq_setIntegral]
  calc
    _ = ∫ x in V, ⟪fluxJacobian (∇ u x) (∇ (fun y ↦ fderiv ℝ u y e) x),
        ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad] with x hx
      rw [hx, matrixBilinearForm_fluxJacobianMatrix, real_inner_comm]
    _ = 0 := integral_inner_fluxJacobian_gradient_fderiv_eq_zero
      (hu.mono (subset_closure.trans hVΩ))
      (fun x hx ↦ hPDE x (hVΩ (subset_closure hx))) e φ

end Realization

end TauCeti.MinimalGraph
