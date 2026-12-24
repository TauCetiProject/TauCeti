/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ScalarElectrodynamics.Maxwell
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball
import TauCeti.Geometry.Symplectic.Hamiltonian.ScalarElectrodynamics.Interaction
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Tactic.Ring

/-!
# Gauss law from the scalar–Maxwell Hamiltonian

On Euclidean space the temporal potential enters the density through the
canonical charge and the pairing of the electric momentum with its gradient.
Changing the potential by `h` adds `h (e j⁰ − div P) + div (h P)`. Compact
support of the **product** removes the divergence from the integral. In
particular all smooth compactly supported variations detect precisely
Gauss law. The scalar field and spatial potential are held fixed, so no
regularity of those fields beyond the stated hypotheses on the densities
is used in the variation.

On constrained data the total charge in a ball is the flux of the electric
momentum. For integrable charge this gives the flux at infinity, which can
be nonzero even though compactly supported variations have zero boundary
term. Compactly supported electric momentum forces zero total charge.
-/

public section

noncomputable section

open MeasureTheory Metric Filter Module
open scoped Gradient RealInnerProductSpace ContDiff Topology

namespace TauCeti.ScalarElectrodynamics

variable {ι : Type*}

local notation "V" => EuclideanSpace ℝ ι

/-- Residual of Gauss law for the canonical charge and electric momentum. -/
def gauss (e : ℝ) (φ : V → ℂ) (p : V → StrongDual ℝ ℂ) (P : V → V) (x : V) : ℝ :=
  e * charge (φ x) (momentum (p x)) - LinearMap.trace ℝ V (fderiv ℝ P x : V →ₗ[ℝ] V)

theorem gauss_apply (e : ℝ) (φ : V → ℂ) (p : V → StrongDual ℝ ℂ) (P : V → V) (x : V) :
    gauss e φ p P x = e * charge (φ x) (momentum (p x)) -
      LinearMap.trace ℝ V (fderiv ℝ P x : V →ₗ[ℝ] V) :=
  (rfl)

theorem gauss_eq_zero_iff (e : ℝ) (φ : V → ℂ) (p : V → StrongDual ℝ ℂ) (P : V → V) :
    gauss e φ p P = 0 ↔ ∀ x, e * charge (φ x) (momentum (p x)) =
      LinearMap.trace ℝ V (fderiv ℝ P x : V →ₗ[ℝ] V) := by
  simp only [funext_iff, gauss, Pi.zero_apply, sub_eq_zero]

variable [Fintype ι]
variable (e m : ℝ) (φ : EuclideanSpace ℝ ι → ℂ) (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (p : EuclideanSpace ℝ ι → StrongDual ℝ ℂ) (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The primary Hamiltonian density on a spatial slice, with the coordinate
first jet of the fields. Only the temporal potential `a` will be varied. -/
def sliceDensity (a : V → ℝ) (x : V) : ℝ :=
  hamiltonianDensity e m (fun i ↦ fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i))
    (∇ a x) (fun i j ↦ fderiv ℝ A x (EuclideanSpace.basisFun ι ℝ i) j)
    (φ x, a x, A x) (p x) (P x)

theorem sliceDensity_apply (a : V → ℝ) (x : V) :
    sliceDensity e m φ A p P a x =
      hamiltonianDensity e m (fun i ↦ fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i))
        (∇ a x) (fun i j ↦ fderiv ℝ A x (EuclideanSpace.basisFun ι ℝ i) j)
        (φ x, a x, A x) (p x) (P x) :=
  (rfl)

variable {a h : EuclideanSpace ℝ ι → ℝ}

/-- The exact change before discarding a boundary term. Setting `a = 0`
gives the decomposition with the temporal potential as multiplier. -/
theorem sliceDensity_add {x : V} (ha : DifferentiableAt ℝ a x)
    (hh : DifferentiableAt ℝ h x) (hP : DifferentiableAt ℝ P x) :
    sliceDensity e m φ A p P (a + h) x = sliceDensity e m φ A p P a x +
      h x * gauss e φ p P x +
        LinearMap.trace ℝ V (fderiv ℝ (fun y ↦ h y • P y) x : V →ₗ[ℝ] V) := by
  rw [sliceDensity_apply, sliceDensity_apply, hamiltonianDensity_apply,
    hamiltonianDensity_apply, Pi.add_apply, inner_gradient_right, inner_gradient_right,
    fderiv_add ha hh, add_apply, trace_fderiv_smul hh hP, gauss]
  simp only [conj_trivial]
  have ht := legendreHamiltonian_sub_temporal e m (a x) (A x)
    (fun i ↦ fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i)) (φ x) (p x) (h x)
  rw [sub_eq_iff_eq_add.mp ht]
  ring

variable {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]

private theorem integral_divergence {W : V → V} (hW : ContDiff ℝ 1 W) (hc : HasCompactSupport W) :
    Integrable (fun x ↦ LinearMap.trace ℝ V (fderiv ℝ W x : V →ₗ[ℝ] V)) μ ∧
      ∫ x, LinearMap.trace ℝ V (fderiv ℝ W x : V →ₗ[ℝ] V) ∂μ = 0 := by
  have hi := (hW.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (μ := μ) (hc.fderiv (𝕜 := ℝ))
  simp_rw [← traceCLM_apply]
  refine ⟨(traceCLM ℝ V).integrable_comp hi, ?_⟩
  rw [(traceCLM ℝ V).integral_comp_comm hi, integral_fderiv_eq_zero_of_hasCompactSupport hW hc,
    map_zero]

/-- The integral of the Hamiltonian changes by the Gauss pairing whenever the
initial density and pairing are integrable and the flux term has compact support.
In particular the perturbed density is then integrable. -/
theorem integral_sliceDensity_add (ha : Differentiable ℝ a) (hh : ContDiff ℝ 1 h)
    (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport (fun y ↦ h y • P y))
    (hi : Integrable (sliceDensity e m φ A p P a) μ)
    (hg : Integrable (fun x ↦ h x * gauss e φ p P x) μ) :
    Integrable (sliceDensity e m φ A p P (a + h)) μ ∧
      (∫ x, sliceDensity e m φ A p P (a + h) x ∂μ) =
        (∫ x, sliceDensity e m φ A p P a x ∂μ) + ∫ x, h x * gauss e φ p P x ∂μ := by
  obtain ⟨hd, hz⟩ := integral_divergence (μ := μ) (W := fun x ↦ h x • P x) (hh.smul hP) hc
  have heq (x : V) := sliceDensity_add e m φ A p P (ha x)
    (hh.differentiable one_ne_zero x) (hP.differentiable one_ne_zero x)
  have hf : Integrable (fun x ↦ sliceDensity e m φ A p P a x + h x * gauss e φ p P x) μ :=
    hi.add hg
  refine ⟨(hf.add hd).congr (.of_forall fun x ↦ (heq x).symm), ?_⟩
  simp_rw [heq]
  rw [integral_add hf hd, hz, add_zero, integral_add hi hg]

/-- First variation in the temporal potential, at fixed canonical momenta.
The result holds at every parameter because the dependence is affine. -/
theorem hasDerivAt_integral_sliceDensity (ha : Differentiable ℝ a) (hh : ContDiff ℝ 1 h)
    (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport (fun y ↦ h y • P y))
    (hi : Integrable (sliceDensity e m φ A p P a) μ)
    (hg : Integrable (fun x ↦ h x * gauss e φ p P x) μ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, sliceDensity e m φ A p P (a + t • h) x ∂μ)
      (∫ x, h x * gauss e φ p P x ∂μ) s := by
  have heq : (fun t : ℝ ↦ ∫ x, sliceDensity e m φ A p P (a + t • h) x ∂μ) =
      fun t ↦ (∫ x, sliceDensity e m φ A p P a x ∂μ) +
        t * ∫ x, h x * gauss e φ p P x ∂μ := by
    funext t
    have hc' : HasCompactSupport (fun x ↦ (t • h) x • P x) := by
      simp only [Pi.smul_apply, smul_assoc]
      exact hc.smul_left (f := fun _ ↦ t)
    have hg' : Integrable (fun x ↦ (t • h) x * gauss e φ p P x) μ := by
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hg.const_mul t
    rw [(integral_sliceDensity_add e m φ A p P (h := t • h) ha (hh.const_smul t) hP hc' hi hg').2]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  rw [heq]
  simpa only [one_mul] using ((hasDerivAt_id' s).mul_const
    (∫ x, h x * gauss e φ p P x ∂μ)).const_add (∫ x, sliceDensity e m φ A p P a x ∂μ)

/-- **Gauss constraint.** Stationarity in all compactly supported smooth
temporal variations is equivalent to Gauss law on the slice. -/
theorem stationary_iff_gauss_eq_zero (ha : Differentiable ℝ a) (hP : ContDiff ℝ 1 P)
    (hi : Integrable (sliceDensity e m φ A p P a) μ) (hg : Continuous (gauss e φ p P)) :
    (∀ h : V → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      HasDerivAt (fun t : ℝ ↦ ∫ x, sliceDensity e m φ A p P (a + t • h) x ∂μ) 0 0) ↔
      gauss e φ p P = 0 := by
  have hd (h : V → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :=
    hasDerivAt_integral_sliceDensity e m φ A p P ha (hh.of_le (by simp)) hP hc.smul_right hi
      ((hh.continuous.mul hg).integrable_of_hasCompactSupport hc.mul_right) 0
  constructor
  · intro hstat
    have H := isOpen_univ.eqOn_zero_of_integral_contDiff_smul_eq_zero
      (μ := μ) hg.continuousOn fun h hh hc _ ↦ (hd h hh hc).unique (hstat h hh hc)
    exact funext fun x ↦ H (Set.mem_univ x)
  · intro heq h hh hc
    simpa only [heq, Pi.zero_apply, mul_zero, integral_zero] using hd h hh hc

/-- A ball encloses exactly the flux through its bounding sphere.
The surface integral is written on the unit sphere. -/
theorem integral_charge_ball (hP : ContDiff ℝ 1 P) (hg : gauss e φ p P = 0)
    (c : V) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in ball c r, e * charge (φ x) (momentum (p x)) ∂μ =
      r ^ (finrank ℝ V - 1) * ∫ θ : sphere (0 : V) 1, ⟪P (c + r • (θ : V)), θ⟫ ∂μ.toSphere := by
  simp_rw [(gauss_eq_zero_iff e φ p P).mp hg]
  exact setIntegral_ball_trace_fderiv c hr fun x _ ↦ hP.contDiffAt

/-- The flux at infinity is the total charge. No compact support of the
electric momentum is assumed. -/
theorem tendsto_flux (hP : ContDiff ℝ 1 P) (hg : gauss e φ p P = 0)
    (hi : Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) μ) (c : V) :
    Tendsto (fun r : ℝ ↦ r ^ (finrank ℝ V - 1) *
      ∫ θ : sphere (0 : V) 1, ⟪P (c + r • (θ : V)), θ⟫ ∂μ.toSphere) atTop
        (𝓝 (∫ x, e * charge (φ x) (momentum (p x)) ∂μ)) := by
  have hu : ⋃ r : ℝ, ball c r = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr
      ⟨dist x c + 1, mem_ball.mpr (lt_add_one _)⟩
  have ht := tendsto_setIntegral_of_monotone (s := fun r : ℝ ↦ ball c r)
    (fun _ ↦ measurableSet_ball) (fun _ _ h ↦ ball_subset_ball h) hi.integrableOn
  rw [hu, setIntegral_univ] at ht
  exact ht.congr' ((eventually_ge_atTop 0).mono fun _ hr ↦
    integral_charge_ball e φ p P hP hg c hr)

/-- Compact electric data satisfying Gauss law must have zero total charge. -/
theorem integral_charge_eq_zero (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport P)
    (hg : gauss e φ p P = 0) :
    Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) μ ∧
      ∫ x, e * charge (φ x) (momentum (p x)) ∂μ = 0 := by
  simp_rw [(gauss_eq_zero_iff e φ p P).mp hg]
  exact integral_divergence hP hc

end TauCeti.ScalarElectrodynamics
