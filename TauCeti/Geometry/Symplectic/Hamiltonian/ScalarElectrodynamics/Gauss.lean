/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ScalarElectrodynamics.Maxwell
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball
import TauCeti.Geometry.Symplectic.Hamiltonian.ScalarElectrodynamics.Interaction
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.LineDeriv.Divergence
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.Trace.EuclideanSpace

/-!
# Gauss law from the scalar–Maxwell Hamiltonian

On Euclidean space the temporal potential enters the density through the
canonical charge and the pairing of the electric momentum with its gradient.
Changing the potential by `h` adds `h (e j⁰ − div P) + div (h P)`. In the integral
the background potential need only be differentiable almost everywhere.
For `C¹` variations and electric momentum, compact support of the **product**
removes the divergence term. With integrable background density and continuous
Gauss residual, smooth compactly supported variations detect Gauss law.
The scalar field and spatial potential are held fixed. The variation needs no
regularity of those fields beyond the stated hypotheses on the densities.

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

/-- Residual of Gauss law. The divergence is the sum of the spatial diagonal derivatives. -/
def gaussResidual [Finite ι] (e : ℝ) (φ : V → ℂ) (p : V → StrongDual ℝ ℂ)
    (P : V → V) (x : V) : ℝ :=
  letI := Fintype.ofFinite ι
  e * charge (φ x) (momentum (p x)) -
    ∑ i, fderiv ℝ P x (EuclideanSpace.basisFun ι ℝ i) i

/-- In any orthonormal coordinates, the Gauss residual is `e j⁰ - tr (DP)`. -/
theorem gaussResidual_apply [Finite ι] (e : ℝ) (φ : V → ℂ) (p : V → StrongDual ℝ ℂ)
    (P : V → V) (x : V) :
    gaussResidual e φ p P x = e * charge (φ x) (momentum (p x)) -
      LinearMap.trace ℝ V (fderiv ℝ P x : V →ₗ[ℝ] V) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  simp only [gaussResidual, LinearMap.trace_eq_sum_apply_euclideanSpace_single,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]

/-- The residual vanishes precisely when Gauss law `e j⁰ = div P` holds at every point. -/
theorem gaussResidual_eq_zero_iff [Finite ι] (e : ℝ) (φ : V → ℂ)
    (p : V → StrongDual ℝ ℂ) (P : V → V) :
    gaussResidual e φ p P = 0 ↔ ∀ x, e * charge (φ x) (momentum (p x)) =
      LinearMap.trace ℝ V (fderiv ℝ P x : V →ₗ[ℝ] V) := by
  simp only [funext_iff, gaussResidual_apply, Pi.zero_apply, sub_eq_zero]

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
      h x * gaussResidual e φ p P x +
        LinearMap.trace ℝ V (fderiv ℝ (fun y ↦ h y • P y) x : V →ₗ[ℝ] V) := by
  rw [sliceDensity_apply, sliceDensity_apply, hamiltonianDensity_apply,
    hamiltonianDensity_apply, Pi.add_apply, inner_gradient_right, inner_gradient_right,
    fderiv_add ha hh, add_apply, trace_fderiv_smul hh hP, gaussResidual_apply]
  simp only [conj_trivial]
  have ht := legendreHamiltonian_add_temporal_sub e m (a x) (A x)
    (fun i ↦ fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i)) (φ x) (p x) (h x)
  rw [sub_eq_iff_eq_add.mp ht]
  ring

variable {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]

/-- For an almost everywhere differentiable potential `a` and `C¹` fields `h` and `P`,
the Hamiltonian changes by the Gauss pairing if the initial density and pairing are
integrable and the flux has compact support. The perturbed density is then integrable. -/
theorem integral_sliceDensity_add (ha : ∀ᵐ x ∂μ, DifferentiableAt ℝ a x) (hh : ContDiff ℝ 1 h)
    (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport (fun y ↦ h y • P y))
    (hi : Integrable (sliceDensity e m φ A p P a) μ)
    (hg : Integrable (fun x ↦ h x * gaussResidual e φ p P x) μ) :
    Integrable (sliceDensity e m φ A p P (a + h)) μ ∧
      (∫ x, sliceDensity e m φ A p P (a + h) x ∂μ) =
        (∫ x, sliceDensity e m φ A p P a x ∂μ) + ∫ x, h x * gaussResidual e φ p P x ∂μ := by
  have hflux : ContDiff ℝ 1 (fun y ↦ h y • P y) := hh.smul hP
  have hd := hflux.integrable_trace_fderiv_of_hasCompactSupport (μ := μ) hc
  have hz := integral_trace_fderiv_eq_zero_of_hasCompactSupport
    (μ := μ) (hflux.differentiable one_ne_zero) hc
  have heq : sliceDensity e m φ A p P (a + h) =ᵐ[μ]
      fun x ↦ sliceDensity e m φ A p P a x + h x * gaussResidual e φ p P x +
        LinearMap.trace ℝ V (fderiv ℝ (fun y ↦ h y • P y) x : V →ₗ[ℝ] V) := by
    filter_upwards [ha] with x hx
    exact sliceDensity_add e m φ A p P hx
      (hh.differentiable one_ne_zero x) (hP.differentiable one_ne_zero x)
  have hf : Integrable
      (fun x ↦ sliceDensity e m φ A p P a x + h x * gaussResidual e φ p P x) μ :=
    hi.add hg
  refine ⟨(hf.add hd).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  rw [integral_add hf hd, hz, add_zero, integral_add hi hg]

/-- First variation in the temporal potential, at fixed canonical momenta.
The result holds at every parameter because the dependence is affine. -/
theorem hasDerivAt_integral_sliceDensity (ha : ∀ᵐ x ∂μ, DifferentiableAt ℝ a x)
    (hh : ContDiff ℝ 1 h) (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport (fun y ↦ h y • P y))
    (hi : Integrable (sliceDensity e m φ A p P a) μ)
    (hg : Integrable (fun x ↦ h x * gaussResidual e φ p P x) μ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, sliceDensity e m φ A p P (a + t • h) x ∂μ)
      (∫ x, h x * gaussResidual e φ p P x ∂μ) s := by
  have heq : (fun t : ℝ ↦ ∫ x, sliceDensity e m φ A p P (a + t • h) x ∂μ) =
      fun t ↦ (∫ x, sliceDensity e m φ A p P a x ∂μ) +
        t * ∫ x, h x * gaussResidual e φ p P x ∂μ := by
    funext t
    have hc' : HasCompactSupport (fun x ↦ (t • h) x • P x) := by
      simp only [Pi.smul_apply, smul_assoc]
      exact hc.smul_left (f := fun _ ↦ t)
    have hg' : Integrable (fun x ↦ (t • h) x * gaussResidual e φ p P x) μ := by
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hg.const_mul t
    rw [(integral_sliceDensity_add e m φ A p P (h := t • h) ha (hh.const_smul t) hP hc' hi hg').2]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  rw [heq]
  simpa only [one_mul] using ((hasDerivAt_id' s).mul_const
    (∫ x, h x * gaussResidual e φ p P x ∂μ)).const_add (∫ x, sliceDensity e m φ A p P a x ∂μ)

/-- **Gauss constraint.** With integrable background density and continuous Gauss residual,
stationarity in all compactly supported smooth temporal variations is equivalent to Gauss law
for almost everywhere differentiable `a` and `C¹` electric momentum. -/
theorem stationary_iff_gaussResidual_eq_zero
    (ha : ∀ᵐ x ∂μ, DifferentiableAt ℝ a x) (hP : ContDiff ℝ 1 P)
    (hi : Integrable (sliceDensity e m φ A p P a) μ) (hg : Continuous (gaussResidual e φ p P)) :
    (∀ h : V → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      HasDerivAt (fun t : ℝ ↦ ∫ x, sliceDensity e m φ A p P (a + t • h) x ∂μ) 0 0) ↔
      gaussResidual e φ p P = 0 := by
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

/-- Under Gauss law on a ball, its total charge equals the flux of the electric
momentum through its bounding sphere, written as an integral on the unit sphere. -/
theorem integral_mul_charge_ball (c : V) {r : ℝ} (hr : 0 ≤ r)
    (hP : ∀ x ∈ closedBall c r, ContDiffAt ℝ 1 P x)
    (hg : ∀ x ∈ ball c r, gaussResidual e φ p P x = 0) :
    ∫ x in ball c r, e * charge (φ x) (momentum (p x)) ∂μ =
      r ^ (finrank ℝ V - 1) * ∫ θ : sphere (0 : V) 1, ⟪P (c + r • (θ : V)), θ⟫ ∂μ.toSphere := by
  refine Eq.trans ?_ (setIntegral_ball_trace_fderiv (μ := μ) c hr hP)
  exact setIntegral_congr_fun measurableSet_ball fun x hx ↦
    sub_eq_zero.mp ((gaussResidual_apply e φ p P x).symm.trans (hg x hx))

/-- The flux at infinity is the total charge. No compact support of the
electric momentum is assumed. -/
theorem tendsto_flux (hP : ContDiff ℝ 1 P) (hg : gaussResidual e φ p P = 0)
    (hi : Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) μ) (c : V) :
    Tendsto (fun r : ℝ ↦ r ^ (finrank ℝ V - 1) *
      ∫ θ : sphere (0 : V) 1, ⟪P (c + r • (θ : V)), θ⟫ ∂μ.toSphere) atTop
        (𝓝 (∫ x, e * charge (φ x) (momentum (p x)) ∂μ)) := by
  simp_rw [(gaussResidual_eq_zero_iff e φ p P).mp hg] at hi ⊢
  exact tendsto_flux_sphere_of_integrable_trace_fderiv c hP hi

/-- A compactly supported electric momentum satisfying Gauss law gives zero total charge. -/
theorem integral_mul_charge_eq_zero_of_hasCompactSupport
    (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport P) (hg : gaussResidual e φ p P = 0) :
    Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) μ ∧
      ∫ x, e * charge (φ x) (momentum (p x)) ∂μ = 0 := by
  simp_rw [(gaussResidual_eq_zero_iff e φ p P).mp hg]
  exact ⟨hP.integrable_trace_fderiv_of_hasCompactSupport hc,
    integral_trace_fderiv_eq_zero_of_hasCompactSupport (hP.differentiable one_ne_zero) hc⟩

end TauCeti.ScalarElectrodynamics
