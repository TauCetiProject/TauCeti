/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.TestFunction
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.WeakDeriv.Gradient
public import TauCeti.Analysis.Sobolev.W1p.ContDiff
public import TauCeti.Geometry.Euclidean.MinimalGraph.Equation.Linearization
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weak linearization of the minimal graph equation at finite regularity

For a C² height solving the minimal graph equation on the ambient domain, the normalized
flux is C¹. Its actual derivative and the symmetry of the
second derivative identify the weak equation for each directional derivative with the
linearized divergence equation. On every relatively compact open subdomain, the derivative
has a native H¹ realization with the same value and gradient almost everywhere and with
zero principal energy pairing against every H¹₀ test. This weak equation
supplies the solution input for divergence-form interior estimates on the height derivatives.
The weak equation holds on finite-dimensional real inner-product spaces; the H¹ realization
and its matrix energy pairing are stated in `EuclideanSpace ℝ ι`.

Adapted from Otis Chodosh's finite-regularity formalization in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/tree/f2d78185da1ed3b232e2cbdfeec25e7f18fbf23d).

## References

* O. Chodosh, *Introduction to minimal surfaces*, proof of Lemma 19.1.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 13.
-/

public noncomputable section

open InnerProductSpace LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti.MinimalGraph

section WeakEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E}

/-- A C² solution of the native graph equation has divergence-free actual area flux. -/
theorem isSolenoidalOn_areaFlux
    (hu : ContDiffOn ℝ 2 u Ω) (hPDE : ∀ x ∈ Ω, nondivergenceOperator u x = 0) :
    IsSolenoidalOn μ Ω (areaFlux u) := by
  refine ((contDiffOn_areaFlux (n := 1) Ω.isOpen hu).isSolenoidalOn_iff).mpr fun x hx ↦ ?_
  have hg := (((hu x hx).contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa only [fluxDivergence_def] using (fluxDivergence_eq_zero_iff hg).mpr (hPDE x hx)

/-- Every directional derivative of a C² graph solution solves
the actual linearized weak equation. -/
theorem integral_inner_fluxJacobian_gradient_fderiv_eq_zero
    (hu : ContDiffOn ℝ 2 u Ω) (hPDE : ∀ x ∈ Ω, nondivergenceOperator u x = 0)
    (e : E) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, ⟪fluxJacobian (∇ u x) (∇ (fun y ↦ fderiv ℝ u y e) x),
      ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 := by
  have hF : HasWeakFDerivOn μ Ω (areaFlux u) (fderiv ℝ (areaFlux u)) :=
    (contDiffOn_areaFlux (n := 1) Ω.isOpen hu).hasWeakFDerivOn_fderiv
  have hsol := (isSolenoidalOn_areaFlux (μ := μ) hu hPDE).of_hasWeakLineDerivOn
    (hF.hasWeakLineDerivOn e)
  have hlin : IsSolenoidalOn μ Ω
      (fun x ↦ fluxJacobian (∇ u x) (∇ (fun y ↦ fderiv ℝ u y e) x)) := by
    refine hsol.congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact fderiv_areaFlux_apply_of_contDiffAt ((hu x hx).contDiffAt (Ω.isOpen.mem_nhds hx)) e
  rw [TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ _ φ.tsupport_subset]
  exact (isSolenoidalOn_iff.mp hlin).2 φ

end WeakEquation

section Realization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [μ.IsAddHaarMeasure]
  {Ω V : Opens (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}

/-- If a directional derivative of a C² minimal graph solution and its gradient are in L²,
it has an H¹ realization with the same value and gradient almost everywhere and zero
linearized energy pairing against every H¹₀ test. No boundary condition is imposed on the
solution. -/
theorem exists_w1p_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero
    (hu : ContDiffOn ℝ 2 u Ω) (hPDE : ∀ x ∈ Ω, nondivergenceOperator u x = 0)
    (e : EuclideanSpace ℝ ι)
    (hv : MemLp (fun x ↦ fderiv ℝ u x e) 2 (μ.restrict Ω))
    (hg : MemLp (∇ (fun x ↦ fderiv ℝ u x e)) 2 (μ.restrict Ω)) :
    ∃ w : W1p μ Ω 2,
      W1p.value w =ᵐ[μ.restrict Ω] (fun x ↦ fderiv ℝ u x e) ∧
      W1p.gradient w =ᵐ[μ.restrict Ω] ∇ (fun x ↦ fderiv ℝ u x e) ∧
      ∀ φ : W1p0 μ Ω 2, PDE.energyFormH1
        (fun x ↦ fluxJacobianMatrix (∇ u x)) 0 0 w (φ : W1p μ Ω 2) = 0 := by
  have hd : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ u x e) Ω :=
    hu.fderiv_apply_of_isOpen Ω.isOpen (by norm_num) e
  obtain ⟨w, hw, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hd hv hg
  refine ⟨w, hw, hgrad, PDE.forall_energyFormH1_eq_zero_of_forall_testFunction ?_ ?_⟩
  · have hcont : ContinuousOn (fun x ↦ fluxJacobianMatrix (∇ u x)) Ω := by
      refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
      exact (contDiff_fluxJacobianMatrix_apply i j).continuous.comp_continuousOn
        (hu.gradient_of_isOpen (m := 1) Ω.isOpen (by norm_num)).continuousOn
    refine PDE.memLp_energyIntegrand_of_continuousOn_of_norm_le
      (Lam := 1) (beta := 0) (gamma := 0) hcont continuousOn_const continuousOn_const
      (fun x _ ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    rw [PDE.norm_matrixBilinearForm_eq_norm_toEuclideanCLM, toEuclideanCLM_fluxJacobianMatrix]
    exact norm_fluxJacobian_le_one (∇ u x)
  · intro φ
    rw [PDE.energyFormH1_test_eq_setIntegral]
    calc
      _ = ∫ x in Ω, ⟪fluxJacobian (∇ u x) (∇ (fun y ↦ fderiv ℝ u y e) x),
          ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad] with x hx
        rw [hx, PDE.matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM,
          toEuclideanCLM_fluxJacobianMatrix, real_inner_comm]
      _ = 0 := integral_inner_fluxJacobian_gradient_fderiv_eq_zero hu hPDE e φ

/-- On a relatively compact subdomain, each directional derivative of a C² minimal graph
solution has an H¹ realization with the same value and gradient almost everywhere and zero
linearized energy pairing against every H¹₀ test. -/
theorem exists_w1p_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero_of_isCompact
    (hu : ContDiffOn ℝ 2 u Ω) (hPDE : ∀ x ∈ Ω, nondivergenceOperator u x = 0)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Ω) (e : EuclideanSpace ℝ ι) :
    ∃ w : W1p μ V 2,
      W1p.value w =ᵐ[μ.restrict V] (fun x ↦ fderiv ℝ u x e) ∧
      W1p.gradient w =ᵐ[μ.restrict V] ∇ (fun x ↦ fderiv ℝ u x e) ∧
      ∀ φ : W1p0 μ V 2, PDE.energyFormH1
        (fun x ↦ fluxJacobianMatrix (∇ u x)) 0 0 w (φ : W1p μ V 2) = 0 := by
  have hd : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ u x e) Ω :=
    hu.fderiv_apply_of_isOpen Ω.isOpen (by norm_num) e
  have hgrad : ContinuousOn (∇ (fun x ↦ fderiv ℝ u x e)) Ω :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hd.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  exact exists_w1p_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero
    (hu.mono (subset_closure.trans hVΩ))
    (fun x hx ↦ hPDE x (hVΩ (subset_closure hx))) e
    ((hd.continuousOn.mono hVΩ).memLp_restrict_of_subset_isCompact hVc V.isOpen.measurableSet
      subset_closure 2)
    ((hgrad.mono hVΩ).memLp_restrict_of_subset_isCompact hVc V.isOpen.measurableSet
      subset_closure 2)

end Realization

end TauCeti.MinimalGraph
