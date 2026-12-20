/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.EndLinearization
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.Energy
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Floer.Plane.ExponentialDecay
import TauCeti.Topology.Instances.Real.TSupport
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The linearized Floer operator on the end of a PSS plane

Let `p` be a PSS plane, with the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a
period-one Hamiltonian `H` on a symplectic vector space `(V, ω)`, and let `u` solve the Floer
equation `(du - X_K)^{0,1} = 0` on the plane for structures `J(z, x)`. The linearized operator
`D_u` along `u` (`TauCeti.SymplecticForm.floerLinearization`) is written in the coordinate
`z = s + i t` of `ℂ`. The Fredholm theory of `D_u` is governed by the end at `∞`, where `u`
converges to its asymptotic orbit and the natural coordinates are those of the end lift
`φ(z) = exp (2π ε z)` (`TauCeti.Floer.PSSPlane.cylindricalEndLift`), in which the end is a
half-cylinder `ε s > a` and the datum is `H(t) dt` from `ε s = 2` on.

* **The Floer operator in end coordinates.** On the part `ε s ≥ 2` of the end, where the Floer
  data are structures `J_e(t)` and the perturbation of the plane, the Floer operator of the
  cylindrical data `(J_e, 0, H(t) dt)` along `w ∘ φ` is `a F(w) - b J_e F(w)` at `φ(s, t)`
  (`TauCeti.SymplecticForm.floerOperator_comp_realChart_cylindricalEndLift`), so solutions of the
  Floer equation on the plane solve the end equation, and inverting `a - b J_e`, the Jacobian
  `det (dφ)` times `‖F(w)‖²` is at most `((1 + ‖J_e‖) ‖F'‖)²` for the Floer operator `F'` read in
  end coordinates
  (`TauCeti.SymplecticForm.det_mul_norm_floerOperator_sq_le_comp_realChart_cylindricalEndLift`).
  Where the structures of the positive plane are a continuous family `J_e(t)` read in the end lift,
  the Floer operator of a `C¹` map for `C¹` data is continuous
  (`TauCeti.Floer.PSSPlane.continuousOn_floerOperator_of_contDiff`).
* **The operator in end coordinates.** On the part `ε s ≥ 2` of the end, the linearized operator
  along `u ∘ φ` in the direction `ξ ∘ φ`, for the cylindrical datum `K_s = 0`, `K_t = H(t)` and the
  structures `J(φ(·), ·)`, is `a D_u ξ - b J D_u ξ` at `φ(s, t)`, where `a + i b` is the complex
  derivative of `φ` (`TauCeti.SymplecticForm.floerLinearization_comp_realChart_cylindricalEndLift`).
  Its square norm is at most `(1 + B²) det (dφ) ‖D_u ξ‖²` where `‖J‖ ≤ B`
  (`TauCeti.SymplecticForm.norm_floerLinearization_comp_realChart_cylindricalEndLift_sq_le`).
* **The end estimate.** Suppose that the loops of `u` along the end converge uniformly to an orbit
  `x` of `H` starting at a nondegenerate fixed point of the time-one map, while the slice defect
  `∂t (u ∘ φ) - X_{H_t}` tends uniformly to zero, and that far out on the end `J` is a `C¹` family
  `J_e(t)` compatible along `x`. Then the `W^{1,2}` energy of `ξ ∘ φ` over the cylinder is
  controlled by `∫ ‖D_u ξ‖²` over the plane, for every `C²` section `ξ` with compact support far out
  on the end
  (`exists_forall_setIntegral_comp_realChart_le_mul_integral_floerLinearization`, in the namespace
  `TauCeti.SymplecticForm`).
  This is the estimate of the linearized operator of a half-cylinder at a nondegenerate orbit
  (`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq`)
  carried to the plane: the factor `det (dφ)` is the Jacobian of the end lift, which is injective
  on a strip of angular width one, so changing variables bounds the integral over the cylinder by
  the integral over the plane.

* **Finite-energy planes.** The convergence hypotheses hold for a finite-energy solution with
  image in a compact set, structures cylindrical on the end and nondegenerate orbits, by the
  exponential decay at the end of a PSS plane
  (`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_pssPlanePerturbation`):
  the loops along the end converge to a nondegenerate orbit and the slice defect tends to zero
  (`TauCeti.SymplecticForm.exists_tendstoUniformlyOn_sliceDefect_of_finite_energy`). So the end
  estimate holds for such planes
  (`exists_forall_setIntegral_comp_realChart_le_mul_integral_floerLinearization_of_finite_energy`).
* **The formal adjoint.** A covector field `η` is read in end coordinates as the `(0, 1)`-form
  `η' = η (φ ·) ∘ (a + b J)` (`TauCeti.Floer.covectorPullback`); for a `C¹` field with compact
  support in the end, `η'` has integrable `W^{1,2}` energy density over the cylinder
  (`TauCeti.Floer.PSSPlane.integrableOn_sobolevDensity_covectorPullback`), and for any `C¹` field
  with compact support it has integrable density beyond every height of the end of the positive
  plane (`TauCeti.Floer.PSSPlane.integrableOn_sobolevDensity_covectorPullback_positive`). On the
  part `ε s ≥ 2` of the end, the formal adjoint of the cylindrical end data on `η'` is `det (dφ)`
  times `D_u^* η` (`TauCeti.SymplecticForm.floerLinearizationAdjoint_covectorPullback_of_chart`). On
  the positive plane, whose end lies at `s → ∞` in end coordinates, the estimate of the adjoint of a
  half-cylinder at a nondegenerate orbit then bounds the `W^{1,2}` energy of `η'` by
  `∫ ‖w‖² ‖D_u^* η‖²` over the plane, by
  `exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_positive`.
  The adjoint on `η'` is the Jacobian `det (dφ) = (2π ‖w‖)²` times `D_u^* η`, so its squared
  norm carries the Jacobian twice; the change of variables absorbs one copy, leaving the weight
  `4π² ‖w‖²`. The kernel of `D_u^*` is the cokernel of `D_u`. Every PSS plane is the positive
  plane for the Hamiltonian `ε H(ε t)` (`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the
  estimate covers the negative plane as well. This is the plane counterpart of the end estimate
  of the adjoint on the pair of pants
  (`exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint`);
  both are instances of the adjoint end estimate in a holomorphic end chart
  (`exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_of_chart`).

The end estimate is the end ingredient of the semi-Fredholm estimate of `D_u` on the plane, on
which the counts of PSS planes rest. The target is a symplectic vector space throughout.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  Fredholm theory of the perturbed planes of the PSS maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1,
  on the semi-Fredholm estimate on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Filter Function Set MeasureTheory
open TauCeti.Complex (realChart realChart_apply contDiff_realChart)
open scoped Topology NNReal Manifold Real

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A component of the perturbation of a PSS plane is the Hamiltonian at the angular coordinate,
scaled by a factor depending only on the domain point. -/
private theorem perturbation_apply_eq_mul (p : PSSPlane) (H : ℝ → V → ℝ) (w v : ℂ) :
    (fun x ↦ p.perturbation H w x v) = fun x ↦
      (Real.smoothTransition (p.endSign * (p.endCoord w).re - 1) * p.endAngularForm w v) *
        H (p.endCoord w).im x := by
  funext x
  rw [perturbation_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- For a Hamiltonian `H(t)` which is `C²` on `V`, the Hamiltonian vector field of every component
of the perturbation of a PSS plane is differentiable. -/
theorem differentiableAt_hamiltonianVectorField_pssPlanePerturbation (ω : SymplecticForm V)
    {p : PSSPlane} {H : ℝ → V → ℝ} (hHs : ∀ t, ContDiff ℝ 2 (H t)) (w v : ℂ) (y : V) :
    DifferentiableAt ℝ (ω.hamiltonianVectorField (fun x ↦ p.perturbation H w x v)) y := by
  rw [perturbation_apply_eq_mul, funext (ω.hamiltonianVectorField_const_mul _ _)]
  exact ((ω.contDiff_hamiltonianVectorField (n := 1) (hHs _)).differentiable
    (by norm_num) _).const_smul _

omit [FiniteDimensional ℝ V] in
/-- For a Hamiltonian `H(t)` which is `C²` on `V`, every component of the perturbation of a PSS
plane is differentiable near every point of `V`. -/
private theorem eventually_differentiableAt_perturbation {p : PSSPlane} {H : ℝ → V → ℝ}
    (hHs : ∀ t, ContDiff ℝ 2 (H t)) (w v : ℂ) (y : V) :
    ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ (fun x ↦ p.perturbation H w x v) x :=
  .of_forall fun x ↦ by
    rw [perturbation_apply_eq_mul]
    exact ((hHs _).differentiable two_ne_zero x).const_mul _

/-- At a point `ζ = (s, t)` of the end with `ε s ≥ 2`, the components of the perturbation of a PSS
plane pulled back along the end lift are those of the cylindrical datum `H(t) dt`. -/
private theorem perturbationPullback_realChart_cylindricalEndLift_eq_of_two_le {X : Type*}
    {p : PSSPlane} {H : ℝ → X → ℝ} (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : 2 ≤ p.endSign * ζ.1) :
    perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineReal ζ = (fun _ _ ↦ 0 : ℝ × ℝ → X → ℝ) ζ ∧
      perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineImag ζ = (fun ζ' ↦ H ζ'.2) ζ := by
  refine ⟨by rw [perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal], ?_⟩
  rw [perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag p hH]
  funext y
  beta_reduce
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- **The linearized operator of a PSS plane on its end.** Let `u` solve the Floer equation for
the perturbation of the PSS plane `p` at the point `φ(ζ)` of the end, with `ζ = (s, t)` and
`ε s ≥ 2`, where `φ` is the end lift and `ε = p.endSign`, and let each `H(t)` be `C²` on `V`.
Read in the end coordinates, the linearized operator along `u ∘ φ` in the direction `ξ ∘ φ`, for
the cylindrical datum `H(t) dt` and the structures `J(φ(·), ·)`, is `a D_u ξ - b J D_u ξ`, where
`D_u ξ` is the linearized operator in the coordinate of `ℂ` at `φ(ζ)` and `(a, b) = dφ (1, 0)`. -/
theorem floerLinearization_comp_realChart_cylindricalEndLift (ω : SymplecticForm V)
    {p : PSSPlane} {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ∀ t, ContDiff ℝ 2 (H t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ p.endSign * ζ.1) (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hξ : DifferentiableAt ℝ ξ (realChart p.cylindricalEndLift ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerLinearization
        (fun ζ' y ↦ (J (realChart p.cylindricalEndLift ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ H ζ'.2) (u ∘ realChart p.cylindricalEndLift)
        (ξ ∘ realChart p.cylindricalEndLift) ζ =
      (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).1 • ω.floerLinearization
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u ξ (realChart p.cylindricalEndLift ζ) -
        (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).2 •
          J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ))
            (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              u ξ (realChart p.cylindricalEndLift ζ)) := by
  set w := Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)
  have hK (v : ℂ) := eventually_differentiableAt_perturbation (p := p) hHs w v
    (u (realChart p.cylindricalEndLift ζ))
  have hX (v : ℂ) := ω.differentiableAt_hamiltonianVectorField_pssPlanePerturbation (p := p) hHs
    w v (u (realChart p.cylindricalEndLift ζ))
  -- The linearized operator at `ζ` sees the pulled-back datum only at `ζ`, where it is the
  -- cylindrical datum `H(t) dt`.
  refine Eq.trans ?_ (ω.floerLinearization_perturbationPullback
    ((contDiff_realChart p.contDiff_cylindricalEndLift).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _)) hu hξ (hK 1)
    (hK Complex.I) (hX 1) (hX Complex.I) ((floerOperator_eq_zero_iff ω J _ _ u _).2 hfl))
  obtain ⟨hKs, hKt⟩ := perturbationPullback_realChart_cylindricalEndLift_eq_of_two_le hH hζ
  exact ω.floerLinearization_congr_data _ _ rfl hKs.symm hKt.symm

/-- **The zeroth-order part of the linearized operator on the end, off solutions.** Let `u` be
differentiable at the point `φ(ζ)` of the end of the PSS plane `p`, with `ζ = (s, t)` and
`ε s ≥ 2`, where `φ` is the end lift and `ε = p.endSign`, and let each `H(t)` be `C²` on `V`. Read
in the end coordinates, the zeroth-order part of the linearized operator of the cylindrical datum
`H(t) dt` along `u ∘ φ`, with the structures `J(φ(·), ·)`, is `a C - b J C - b (dJ(·)) F`, where
`C` and `F` are the zeroth-order part of the linearized operator and the Floer operator in the
coordinate of `ℂ` at `φ(ζ)`, `J = J(φ(ζ), u(φ(ζ)))`, `dJ` is the target derivative of
`J(φ(ζ), ·)` and `(a, b) = dφ (1, 0)`. Where `u` solves the Floer equation, `F = 0`
(`TauCeti.SymplecticForm.floerLinearizationCoeff_comp_realChart_cylindricalEndLift_apply`). -/
theorem floerLinearizationCoeff_comp_realChart_cylindricalEndLift_eq_sub (ω : SymplecticForm V)
    {p : PSSPlane} {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ∀ t, ContDiff ℝ 2 (H t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ p.endSign * ζ.1) (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ)) :
    ω.floerLinearizationCoeff
        (fun ζ' y ↦ (J (realChart p.cylindricalEndLift ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ H ζ'.2) (u ∘ realChart p.cylindricalEndLift) ζ =
      (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).1 •
          ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u (realChart p.cylindricalEndLift ζ) -
        (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).2 •
          ((J (realChart p.cylindricalEndLift ζ)
              (u (realChart p.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap.comp
            (ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              u (realChart p.cylindricalEndLift ζ))) -
        (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).2 •
          (fderiv ℝ (fun y ↦
              (J (realChart p.cylindricalEndLift ζ) y).toLinearMap.toContinuousLinearMap)
            (u (realChart p.cylindricalEndLift ζ))).flip
            (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              u (realChart p.cylindricalEndLift ζ)) := by
  set w := Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)
  have hK (v : ℂ) := eventually_differentiableAt_perturbation (p := p) hHs w v
    (u (realChart p.cylindricalEndLift ζ))
  have hX (v : ℂ) := ω.differentiableAt_hamiltonianVectorField_pssPlanePerturbation (p := p) hHs
    w v (u (realChart p.cylindricalEndLift ζ))
  -- The zeroth-order part at `ζ` sees the pulled-back datum only at `ζ`, where it is the
  -- cylindrical datum `H(t) dt`.
  refine Eq.trans ?_ (ω.floerLinearizationCoeff_perturbationPullback_eq_sub
    ((contDiff_realChart p.contDiff_cylindricalEndLift).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _)) hu (hK 1)
    (hK Complex.I) (hX 1) (hX Complex.I))
  obtain ⟨hKs, hKt⟩ := perturbationPullback_realChart_cylindricalEndLift_eq_of_two_le hH hζ
  exact ω.floerLinearizationCoeff_congr_data _ rfl hKs.symm hKt.symm

/-- **The operator in end coordinates, pointwise.** Under the hypotheses of
`floerLinearization_comp_realChart_cylindricalEndLift`, if moreover `‖J‖ ≤ B` at `φ(ζ)`, then the
linearized operator read in end coordinates satisfies
`‖D' (ξ ∘ φ)‖² ≤ (1 + B²) det (dφ) ‖D_u ξ‖²` at `ζ`. -/
theorem norm_floerLinearization_comp_realChart_cylindricalEndLift_sq_le (ω : SymplecticForm V)
    {p : PSSPlane} {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ∀ t, ContDiff ℝ 2 (H t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ p.endSign * ζ.1) (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hξ : DifferentiableAt ℝ ξ (realChart p.cylindricalEndLift ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) {B : ℝ}
    (hB : ‖(J (realChart p.cylindricalEndLift ζ)
      (u (realChart p.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B) :
    ‖ω.floerLinearization
        (fun ζ' y ↦ (J (realChart p.cylindricalEndLift ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ H ζ'.2) (u ∘ realChart p.cylindricalEndLift)
        (ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2 ≤
      (1 + B ^ 2) * ((fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
        ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u ξ (realChart p.cylindricalEndLift ζ)‖ ^ 2) := by
  rw [ω.floerLinearization_comp_realChart_cylindricalEndLift hH hHs hζ hu hξ hfl,
    ContinuousLinearMap.det,
    (isComplexLinearMap_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _)).det_eq_sq_add_sq,
    ContinuousLinearMap.coe_coe]
  set a := (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).1
  set b := (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).2
  set Jx := J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ))
  set D := ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    u ξ (realChart p.cylindricalEndLift ζ)
  have h := ContinuousLinearMap.norm_smul_add_smul_apply_sq_le _ hB a (-b) D
  rwa [neg_sq, neg_smul, ← sub_eq_add_neg, mul_assoc] at h

/-- **The Floer operator of a PSS plane on its end.** Let `ζ = (s, t)` with `ε s ≥ 2`, where `φ`
is the end lift of the PSS plane `p` and `ε = p.endSign`, and let the Floer data `(J, K_s, K_t)` at
`φ(ζ)` be the structures `J_e(t)` and the components of the perturbation of `p` for a jointly `C²`
Hamiltonian `H` of period one. Read in the end coordinates, the Floer operator of the cylindrical
data `(J_e, 0, H(t) dt)` along `w ∘ φ` at `ζ` is `a F(w) - b J_e F(w)`, where `F(w)` is the Floer
operator in the coordinate of `ℂ` at `φ(ζ)` and `(a, b) = dφ (1, 0)`. -/
theorem floerOperator_comp_realChart_cylindricalEndLift (ω : SymplecticForm V) {p : PSSPlane}
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ p.endSign * ζ.1)
    (hJ : J (realChart p.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : Ks (realChart p.cylindricalEndLift ζ) = fun y ↦ p.perturbation H
      (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) y 1)
    (hKt : Kt (realChart p.cylindricalEndLift ζ) = fun y ↦ p.perturbation H
      (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) y Complex.I)
    (hw : DifferentiableAt ℝ w (realChart p.cylindricalEndLift ζ)) :
    ω.floerOperator (fun q y ↦ (Je q.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun q ↦ H q.2) (w ∘ realChart p.cylindricalEndLift) ζ =
      (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).1 •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
            (realChart p.cylindricalEndLift ζ) -
        (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).2 •
          Je ζ.2 (w (realChart p.cylindricalEndLift ζ))
            (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
              (realChart p.cylindricalEndLift ζ)) := by
  -- The pullback at `ζ` sees `Ks` and `Kt` only at `φ ζ`, where they are the components of the
  -- perturbation of the plane.
  have hpb (e : ℝ × ℝ) : perturbationPullback (realChart p.cylindricalEndLift) Ks Kt e ζ =
      perturbationPullback (realChart p.cylindricalEndLift)
        (fun z y ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) e ζ := by
    funext y
    simp only [perturbationPullback_apply, hKs, hKt]
  have h := ω.floerOperator_comp_of_chart hHs
    ((contDiff_realChart p.contDiff_cylindricalEndLift (n := 1)).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _))
    (TauCeti.Complex.fderiv_realChart_ne_zero (p.hasDerivAt_cylindricalEndLift _)
      (mul_ne_zero (by simp [Real.pi_ne_zero, p.endSign_ne_zero])
        (p.cylindricalEndLift_ne_zero _)))
    hJ (by rw [hpb, perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal]; rfl)
    (by
      rw [hpb, perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag p hH]
      funext y
      simp [Real.smoothTransition.one_of_one_le (show 1 ≤ p.endSign * ζ.1 - 1 by linarith)])
    hw
  rwa [hJ] at h

/-- **Solutions of the Floer equation of a PSS plane solve the end equation.** Under the
hypotheses of `floerOperator_comp_realChart_cylindricalEndLift`, if the Floer operator of `w`
vanishes at `φ(ζ)`, then so does the Floer operator of the cylindrical data along `w ∘ φ` at
`ζ`. -/
theorem floerOperator_comp_realChart_cylindricalEndLift_eq_zero (ω : SymplecticForm V)
    {p : PSSPlane} {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ p.endSign * ζ.1)
    (hJ : J (realChart p.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : Ks (realChart p.cylindricalEndLift ζ) = fun y ↦ p.perturbation H
      (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) y 1)
    (hKt : Kt (realChart p.cylindricalEndLift ζ) = fun y ↦ p.perturbation H
      (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) y Complex.I)
    (hw : DifferentiableAt ℝ w (realChart p.cylindricalEndLift ζ))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
      (realChart p.cylindricalEndLift ζ) = 0) :
    ω.floerOperator (fun q y ↦ (Je q.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun q ↦ H q.2) (w ∘ realChart p.cylindricalEndLift) ζ = 0 := by
  rw [ω.floerOperator_comp_realChart_cylindricalEndLift hH hHs hζ hJ hKs hKt hw, hF, smul_zero,
    map_zero, smul_zero, sub_zero]

/-- **Inverting the end law of the Floer operator of a PSS plane.** Under the hypotheses of
`floerOperator_comp_realChart_cylindricalEndLift`, the Jacobian of the end lift `φ` at `ζ` times
`‖F(w)‖²` at `φ(ζ)` is at most `((1 + ‖J_e‖) ‖F'‖)²` for the Floer operator `F'` of the cylindrical
data along `w ∘ φ` at `ζ`: the Jacobian is `a² + b²` for `(a, b) = dφ (1, 0)`, and
`F' = a F(w) - b J_e F(w)` is inverted by
`TauCeti.AlmostComplexStructure.mul_norm_le_mul_norm_smul_sub_smul`. -/
theorem det_mul_norm_floerOperator_sq_le_comp_realChart_cylindricalEndLift (ω : SymplecticForm V)
    {p : PSSPlane} {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ p.endSign * ζ.1)
    (hJ : J (realChart p.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : Ks (realChart p.cylindricalEndLift ζ) = fun y ↦ p.perturbation H
      (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) y 1)
    (hKt : Kt (realChart p.cylindricalEndLift ζ) = fun y ↦ p.perturbation H
      (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) y Complex.I)
    (hw : DifferentiableAt ℝ w (realChart p.cylindricalEndLift ζ)) :
    (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
        ‖ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
          (realChart p.cylindricalEndLift ζ)‖ ^ 2 ≤
      ((1 + ‖LinearMap.toContinuousLinearMap
          (Je ζ.2 (w (realChart p.cylindricalEndLift ζ))).toLinearMap‖) *
        ‖ω.floerOperator (fun q y ↦ (Je q.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun q ↦ H q.2) (w ∘ realChart p.cylindricalEndLift) ζ‖) ^ 2 := by
  have hD := p.det_fderiv_realChart_cylindricalEndLift_pos ζ
  have hab := TauCeti.Complex.sq_add_sq_fderiv_realChart (w := ζ)
    (p.hasDerivAt_cylindricalEndLift _)
  rw [← stdComplexLineReal_eq, ← Real.sq_sqrt hD.le] at hab
  have h := AlmostComplexStructure.mul_norm_le_mul_norm_smul_sub_smul
    (Je ζ.2 (w (realChart p.cylindricalEndLift ζ))) hab (Real.sqrt_pos.2 hD)
    (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
      (realChart p.cylindricalEndLift ζ))
  rw [← ω.floerOperator_comp_realChart_cylindricalEndLift hH hHs hζ hJ hKs hKt hw] at h
  calc _ = (√(fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
        ‖ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
          (realChart p.cylindricalEndLift ζ)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hD.le]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2

/-- The linearized operator of a PSS plane applied to a `C¹` section `ξ` with compact support in a
set `Ω`, along a map `u` which is `C¹` on `Ω` with `J` also `C¹` along `u` there, is continuous
on the plane and has compact support. -/
private theorem continuous_floerLinearization_perturbation (ω : SymplecticForm V)
    {p : PSSPlane} {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u ξ : ℝ × ℝ → V} {Ω : Set (ℝ × ℝ)}
    (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ Ω, ContDiffAt ℝ 1 u z) (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξΩ : tsupport ξ ⊆ Ω) :
    Continuous (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u ξ) ∧
    HasCompactSupport (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u ξ) := by
  set D := ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u ξ
  -- The support of `D ξ` lies in that of `ξ`.
  have hsupp : tsupport D ⊆ tsupport ξ := ω.tsupport_floerLinearization_subset _ _ _ u ξ
  have hD : Continuous D := continuous_iff_continuousAt.2 fun z ↦ by
    by_cases hz : z ∈ tsupport ξ
    · exact ω.continuousAt_floerLinearization (hJ z (hξΩ hz))
        ((contDiff_uncurry_perturbation (p := p) hH hHs 1).contDiffAt)
        ((contDiff_uncurry_perturbation (p := p) hH hHs Complex.I).contDiffAt) (hu z (hξΩ hz))
        hξ.contDiffAt
    · exact continuousAt_const.congr
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hsupp h)).symm
  exact ⟨hD, hξc.mono' ((subset_tsupport _).trans hsupp)⟩

/-- **The half-cylinder estimate at the end of a PSS plane.** Under the convergence hypotheses of
`exists_forall_setIntegral_comp_realChart_le_mul_integral_floerLinearization`, there are `C₁`,
`B` and `R₀` such that on every band `[a, b]` with `ε s ≥ R₀`, the structure `J_e` is bounded by
`B` along `u ∘ φ`, and the linearized operator of the cylindrical end data along `u ∘ φ` controls
the `W^{1,2}` energy of sections of period one in `t` vanishing on the two boundary slices. -/
private theorem exists_setIntegral_le_mul_setIntegral_floerLinearization_comp_realChart
    (ω : SymplecticForm V) (p : PSSPlane) {H : ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry H))
    {L : ℝ≥0} (hX : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ t, ω.Compatible (Je t (x t))) {r : ℝ} {u : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, r < p.endSign * ζ.1 → ContDiffAt ℝ 1 (u ∘ realChart p.cylindricalEndLift) ζ)
    (hux : TendstoUniformlyOn
      (fun s t ↦ u (realChart p.cylindricalEndLift (p.endSign * s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
      (u ∘ realChart p.cylindricalEndLift) (p.endSign * s, t)) 0 atTop (Icc 0 1)) :
    ∃ C₁ B R₀ : ℝ, ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s ∈ Icc a b, R₀ ≤ p.endSign * s) →
      (∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ‖(Je t (u (realChart p.cylindricalEndLift
        (s, t)))).toLinearMap.toContinuousLinearMap‖ ≤ B) ∧
      ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
        (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ ζ stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ ζ stdComplexLineImag‖ ^ 2 + ‖ξ ζ‖ ^ 2) ≤
          C₁ * ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift) ξ ζ‖ ^ 2 := by
  set φ := realChart p.cylindricalEndLift
  -- Far out on the end, in the longitudinal coordinate `s`, means along `l`.
  set l : Filter ℝ := map (p.endSign * ·) atTop
  have hl {P : ℝ → Prop} (h : ∀ᶠ s in l, P s) : ∃ R, ∀ s, R ≤ p.endSign * s → P s := by
    obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_map.1 h)
    exact ⟨R, fun s hs ↦ by simpa [← mul_assoc] using hR _ hs⟩
  have hlr : ∀ᶠ s in l, r < p.endSign * s :=
    eventually_map.2 ((eventually_gt_atTop r).mono fun s hs ↦ by
      rwa [← mul_assoc, endSign_mul_endSign, one_mul])
  have hux' : TendstoUniformlyOn (fun s t ↦ (u ∘ φ) (s, t)) x l (Icc 0 1) :=
    tendstoUniformlyOn_map_iff.2 hux
  obtain ⟨C₁, -, U, hU, hest⟩ :=
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq hX hHs hx hnd
      hJe hJex (u := u ∘ φ) (hlr.mono fun s hs t _ ↦ hu (s, t) hs) hux'
      (tendstoUniformlyOn_map_iff.2 hδ)
  -- A bound for `J_e` along `u ∘ φ` far out on the end, where `u ∘ φ` is close to `x`.
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod ((isCompact_Icc.image hxc).cthickening (r := 1))
    ).exists_bound_of_continuousOn hJe.continuous.continuousOn
  have hBl : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(Je t ((u ∘ φ) (s, t))).toLinearMap.toContinuousLinearMap‖ ≤ B := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hux' 1 one_pos] with s hs t ht
    exact hB (t, _) ⟨ht, Metric.mem_cthickening_of_dist_le _ (x t) 1 _ (mem_image_of_mem x ht)
      (by rw [dist_comm]; exact (hs t ht).le)⟩
  obtain ⟨R₀, hR₀⟩ := hl ((eventually_mem_set.2 hU).and hBl)
  exact ⟨C₁, B, R₀, fun a b hab hR ↦ ⟨fun s hs ↦ (hR₀ s (hR s hs)).2,
    fun ξ hξ hper ha hb ↦ hest hξ hper hab (fun s hs ↦ (hR₀ s (hR s hs)).1) ha hb⟩⟩

/-- **Comparing the two operators on a band.** On a band `[a, b]` of the end where `ε s > r`,
`ε s ≥ 2` and `‖J_e‖ ≤ B` along `u ∘ φ`, the `L²` norm of the linearized operator of the
cylindrical end data along `u ∘ φ` on `ξ ∘ φ` is at most `1 + B²` times the `L²` norm over the
plane of the linearized operator `D_u ξ` of the perturbation of the plane. -/
private theorem setIntegral_norm_floerLinearization_comp_realChart_sq_le (ω : SymplecticForm V)
    {p : PSSPlane} {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < p.endSign * ζ.1 → J (realChart p.cylindricalEndLift ζ) = Je ζ.2)
    {u ξ : ℝ × ℝ → V}
    (hu : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ → ContDiffAt ℝ 1 u z)
    (hF : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hξ : ContDiff ℝ 2 ξ)
    (hD : Continuous (ω.floerLinearization (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u ξ))
    (hDs : HasCompactSupport (ω.floerLinearization
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u ξ))
    {a b B : ℝ} (hab : ∀ s ∈ Icc a b, r < p.endSign * s ∧ 2 ≤ p.endSign * s)
    (hB : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ‖(Je t (u (realChart p.cylindricalEndLift
        (s, t)))).toLinearMap.toContinuousLinearMap‖ ≤ B) :
    ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift)
        (ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2 ≤
      (1 + B ^ 2) * ∫ z, ‖ω.floerLinearization
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u ξ z‖ ^ 2 := by
  set φ := realChart p.cylindricalEndLift
  set D := ω.floerLinearization (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u ξ
  have hφ : ContDiff ℝ 2 φ := contDiff_realChart p.contDiff_cylindricalEndLift
  have hDi : Integrable fun z ↦ ‖D z‖ ^ 2 := Continuous.integrable_of_hasCompactSupport
    (f := fun z ↦ ‖D z‖ ^ 2) (hD.norm.pow 2) (hDs.comp_left (g := fun v : V ↦ ‖v‖ ^ 2) (by simp))
  have hmem {ζ : ℝ × ℝ} (hζ : ζ ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :
      Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm (φ ζ)‖ :=
    p.exp_lt_norm_symm_realChart_cylindricalEndLift_iff.2 (hab _ hζ.1).1
  have hrect : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  -- The operator of the end data along `u ∘ φ` on `ξ ∘ φ` is continuous on the band.
  have hD' : ContinuousOn (fun ζ ↦ ‖ω.floerLinearization
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
      (u ∘ φ) (ξ ∘ φ) ζ‖ ^ 2) (Icc a b ×ˢ Icc (0 : ℝ) 1) := fun ζ hζ ↦
    ((ω.continuousAt_floerLinearization
      (J := fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
      (Kt := fun w ↦ H w.2) (hJe.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt
      contDiffAt_const (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt
      ((hu _ (hmem hζ)).comp _ (hφ.contDiffAt.of_le one_le_two))
      ((hξ.comp hφ).contDiffAt.of_le one_le_two)).norm.pow 2).continuousWithinAt
  have hJac : Continuous fun ζ ↦ (fderiv ℝ φ ζ).det :=
    ContinuousLinearMap.continuous_det.comp (hφ.continuous_fderiv two_ne_zero)
  calc _ ≤ ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, (1 + B ^ 2) * ((fderiv ℝ φ ζ).det * ‖D (φ ζ)‖ ^ 2) :=
        setIntegral_mono_on (hD'.integrableOn_compact hrect)
          ((continuous_const.mul (hJac.mul ((hD.norm.pow 2).comp hφ.continuous))).continuousOn
            |>.integrableOn_compact hrect) (measurableSet_Icc.prod measurableSet_Icc)
          fun ζ hζ ↦ by
            -- Beyond `r` the structure on the end is `J_e`, so the two operators agree at `ζ`.
            have hJζ := hJeq ζ (hab _ hζ.1).1
            rw [ω.floerLinearization_congr_data (J' := fun ζ' y ↦
              (J (φ ζ') y).toLinearMap.toContinuousLinearMap) _ _ (by simp [hJζ]) rfl rfl]
            refine ω.norm_floerLinearization_comp_realChart_cylindricalEndLift_sq_le hH
              (fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id))
              (hab _ hζ.1).2 ((hu _ (hmem hζ)).differentiableAt one_ne_zero)
              (hξ.differentiable two_ne_zero _) (hF _ (hmem hζ)) ?_
            rw [hJζ]
            exact hB ζ.1 hζ.1 ζ.2 hζ.2
    _ = (1 + B ^ 2) * ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ φ ζ).det * ‖D (φ ζ)‖ ^ 2 :=
        integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (p.setIntegral_det_mul_comp_realChart_cylindricalEndLift_le_integral
          (fun _ ↦ sq_nonneg _) hDi a b) (by positivity)

/-- **The end estimate on a PSS plane.** Let `u` be `C¹` on a part `‖w‖ > exp (2π r)` of the end
of the PSS plane `p`, solving there the Floer equation for the perturbation of a jointly `C²`
period-one Hamiltonian `H`. Suppose that, with `φ` the end lift and
`ε = p.endSign`, the loops `t ↦ u(φ(ε s, t))` converge uniformly as `s → ∞` to an orbit `x` of
`H` starting at a nondegenerate fixed point of the time-one map, while the slice defect
`∂t (u ∘ φ) - X_{H_t}(u ∘ φ)` at `(ε s, t)` tends uniformly to zero, and that from `ε s > r` on,
`J(φ(s, t)) = J_e(t)` for a `C¹` family `J_e` compatible along `x`. Then there are `C` and `R`
such that every `C²` section `ξ` with compact support in the part `‖w‖ > exp (2π R)` of the end
satisfies

`∫_{ℝ × [0, 1]} (‖∂s (ξ ∘ φ)‖² + ‖∂t (ξ ∘ φ)‖² + ‖ξ ∘ φ‖²) ≤ C ∫ ‖D_u ξ‖²`

for the linearized Floer operator `D_u` of the perturbation of the plane, the integral on the
right being over the plane. -/
theorem exists_forall_setIntegral_comp_realChart_le_mul_integral_floerLinearization
    (ω : SymplecticForm V) (p : PSSPlane) {H : ℝ → V → ℝ} (hH : Periodic H 1)
    (hHs : ContDiff ℝ 2 (uncurry H)) {L : ℝ≥0}
    (hX : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ t, ω.Compatible (Je t (x t))) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < p.endSign * ζ.1 → J (realChart p.cylindricalEndLift ζ) = Je ζ.2)
    {u : ℝ × ℝ → V}
    (hu : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ → ContDiffAt ℝ 1 u z)
    (hF : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn
      (fun s t ↦ u (realChart p.cylindricalEndLift (p.endSign * s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
      (u ∘ realChart p.cylindricalEndLift) (p.endSign * s, t)) 0 atTop (Icc 0 1)) :
    ∃ C R : ℝ, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖} →
      ∫ ζ in univ ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
            ‖(ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2) ≤
        C * ∫ z, ‖ω.floerLinearization (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u ξ z‖ ^ 2 := by
  set φ := realChart p.cylindricalEndLift
  have hφ : ContDiff ℝ 2 φ := contDiff_realChart p.contDiff_cylindricalEndLift
  have huφ (ζ : ℝ × ℝ) (hζ : r < p.endSign * ζ.1) : ContDiffAt ℝ 1 (u ∘ φ) ζ :=
    (hu _ (p.exp_lt_norm_symm_realChart_cylindricalEndLift_iff.2 hζ)).comp _
      (hφ.contDiffAt.of_le one_le_two)
  obtain ⟨C₁, B, R₀, hfar⟩ :=
    ω.exists_setIntegral_le_mul_setIntegral_floerLinearization_comp_realChart p hHs hX hx hnd hJe
      hJex huφ hux hδ
  set R := max R₀ (max (r + 1) 2)
  have hrR : r + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h2R : 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max C₁ 0 * (1 + B ^ 2), R, fun ξ hξ hξc hξR ↦ ?_⟩
  have hRΩ : {z : ℝ × ℝ | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖} ⊆
      {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖} :=
    fun z hz ↦ lt_trans (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])) hz
  obtain ⟨hD, hDs⟩ := ω.continuous_floerLinearization_perturbation hH hHs
    (fun z hz ↦ contDiffAt_of_comp_realChart_cylindricalEndLift_eq p hJe hJeq hz (u z))
    (fun z hz ↦ hu z hz) (hξ.of_le one_le_two) hξc (hξR.trans hRΩ)
  set D := ω.floerLinearization (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u ξ
  -- In end coordinates, `ξ ∘ φ` is supported in a band `[a, b]` on which `ε s ≥ R`.
  obtain ⟨a, b, hab, hband, ha, hb, hout⟩ := p.exists_band_of_tsupport_subset hξc hξR
  obtain ⟨hB, hest⟩ := hfar hab fun s hs ↦ (le_max_left _ _).trans (hband s hs)
  calc _ = ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (ξ ∘ φ) ζ stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ (ξ ∘ φ) ζ stdComplexLineImag‖ ^ 2 + ‖(ξ ∘ φ) ζ‖ ^ 2) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (MeasurableSet.univ.prod measurableSet_Icc) (prod_mono (subset_univ _) subset_rfl)
          fun ζ hζ ↦ ?_
        have h0 := hout ζ fun h ↦ hζ.2 ⟨h, hζ.1.2⟩
        rw [h0.fderiv_eq, h0.eq_of_nhds]
        simp
    _ ≤ C₁ * ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
          (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) (u ∘ φ) (ξ ∘ φ) ζ‖ ^ 2 :=
        hest (hξ.comp hφ) (fun s t ↦ congrArg ξ (realChart_cylindricalEndLift_add_one p s t))
          ha hb
    _ ≤ max C₁ 0 * ((1 + B ^ 2) * ∫ z, ‖ω.floerLinearization
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u ξ z‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (setIntegral_nonneg
          (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (ω.setIntegral_norm_floerLinearization_comp_realChart_sq_le
            hH hHs hJe hJeq hu hF hξ hD hDs
            (fun s hs ↦ ⟨by linarith [hband s hs], h2R.trans (hband s hs)⟩) hB)
            (le_max_right _ _))
    _ = _ := by ring

/-- **The slice defect at the end of a decaying plane.** If the loops of `u` along the end come
within `A exp (-κ s)` of an orbit `x` of `H` in `C¹`, for large `s`, with `κ > 0`, and the suspended
Hamiltonian vector field is `L`-Lipschitz, then the slice defect `∂t (u ∘ φ) - X_{H_t}(u ∘ φ)` at
`(ε s, t)` tends uniformly to zero as `s → ∞`. -/
private theorem tendstoUniformlyOn_sliceDefect_of_le_exp (ω : SymplecticForm V) (p : PSSPlane)
    {H : ℝ → V → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    {u : ℝ × ℝ → V} {x : ℝ → V} {κ A : ℝ} (hκ : 0 < κ)
    (hdecay : ∀ᶠ s in atTop, ∀ t,
      ‖u (realChart p.cylindricalEndLift (p.endSign * s, t)) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart p.cylindricalEndLift) (p.endSign * s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        A * Real.exp (-(κ * s))) (S : Set ℝ) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
      (u ∘ realChart p.cylindricalEndLift) (p.endSign * s, t)) 0 atTop S := by
  refine tendstoUniformlyOn_of_dist_le (u := fun s ↦ (1 + L) * A * Real.exp (-(κ * s)))
    (Real.tendsto_const_mul_exp_neg_mul_atTop _ hκ) ?_
  filter_upwards [hdecay] with s hs t _
  set y := u (realChart p.cylindricalEndLift (p.endSign * s, t))
  set d := fderiv ℝ (u ∘ realChart p.cylindricalEndLift) (p.endSign * s, t)
  have hd : ‖d (0, 1) - ω.hamiltonianVectorField (H t) (x t)‖ ≤
      ‖d - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ := by
    simpa using (d - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (H t) (x t))).le_opNorm (0, 1)
  -- The Lipschitz bound of the suspended vector field bounds `X_{H_t}`.
  have hX : ‖ω.hamiltonianVectorField (H t) (x t) - ω.hamiltonianVectorField (H t) y‖ ≤
      L * ‖y - x t‖ := by
    rw [norm_sub_rev y]
    simpa [Prod.dist_eq, dist_eq_norm] using hL.dist_le_mul (t, x t) (t, y)
  have hy : ‖y - x t‖ ≤ A * Real.exp (-(κ * s)) := by
    linarith [hs t, norm_nonneg (d -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t)))]
  rw [Pi.zero_apply, dist_zero_right, sliceDefect_def]
  calc _ ≤ ‖d (0, 1) - ω.hamiltonianVectorField (H t) (x t)‖ +
        ‖ω.hamiltonianVectorField (H t) (x t) - ω.hamiltonianVectorField (H t) y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A * Real.exp (-(κ * s)) + L * (A * Real.exp (-(κ * s))) := by
        linarith [hs t, mul_le_mul_of_nonneg_left hy L.coe_nonneg, norm_nonneg (y - x t)]
    _ = _ := by ring

/-! ### The formal adjoint on the end -/

/-- On the positive PSS plane, where `J` is a `C¹` end structure `J_e(t)` beyond `s > r` in end
coordinates and `u` is `C¹` on the part `‖w‖ > exp (2π r)`, the formal adjoint of the perturbation
of the plane on a `C¹` covector field with compact support in that part has integrable square norm
against the weight `4π² ‖w‖²`. -/
private theorem integrable_mul_norm_floerLinearizationAdjoint_sq_positive (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < positive.endSign * ζ.1 →
      J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {u : ℝ × ℝ → V}
    (hu : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ → ContDiffAt ℝ 1 u z)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηr : tsupport η ⊆ {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖}) :
    Integrable fun z ↦ 4 * π ^ 2 * ‖Complex.equivRealProdCLM.symm z‖ ^ 2 *
      ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u η z‖ ^ 2 :=
  ω.integrable_mul_norm_floerLinearizationAdjoint_sq (isOpen_lt continuous_const (by fun_prop))
    (fun z hz ↦ by simpa only [uncurry_def] using
      contDiffAt_of_comp_realChart_cylindricalEndLift_eq positive hJe hJeq hz (u z))
    (fun _ _ ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs 1).contDiffAt)
    (fun _ _ ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I).contDiffAt) hu
    (by fun_prop) hη subset_rfl hηc hηr

/-- **The end estimate of the formal adjoint on the positive PSS plane.** Let `u` be `C²` on a part
`‖w‖ > exp (2π r)` of the end of the positive PSS plane, solving there the Floer equation for the
perturbation of a jointly `C²` period-one Hamiltonian `H`, with `J` compatible along `u` there.
Suppose that, with `φ(s, t) = exp (2π (s + i t))` the end lift, the loops `t ↦ u(φ(s, t))` converge
uniformly as `s → ∞` to an orbit `x` of `H` starting at a nondegenerate fixed point of the
time-one map, while the slice defect `∂t (u ∘ φ) - X_{H_t}(u ∘ φ)` tends uniformly to zero, and
that from `s > r` on, `J(φ(s, t)) = J_e(t)` for a `C²` family `J_e` compatible along `x`. Then there
are `C` and `R` such that every `C²` covector field `η` with compact support in the part
`‖w‖ > exp (2π R)` of the end satisfies

`∫_{ℝ × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C ∫ ‖w‖² ‖D_u^* η (w)‖²`

for the formal adjoint `D_u^*` of the linearized Floer operator of the perturbation of the plane,
where `η' = η (φ ·) ∘ (a + b J)` is `η` read in end coordinates as a `(0, 1)`-form
(`TauCeti.Floer.covectorPullback`), the integral on the right being over the plane.

The weight `‖w‖²` is, up to `4π²`, the Jacobian of the end lift; it is comparable on the end to the
inverse of the weight `TauCeti.Floer.PSSPlane.cylindricalWeight` of the Sobolev space of the plane,
as for the dual of `W^{1,2}`. Every PSS plane is the positive plane for the Hamiltonian `ε H(ε t)`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the estimate applies to the negative plane
as well.

This is the plane counterpart of the end estimate of the adjoint on the pair of pants,
`exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint`; both are
instances of the adjoint end estimate in a holomorphic end chart,
`exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_of_chart`. -/
theorem
    exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_positive
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {L : ℝ≥0} (hX : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 2 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ t, ω.Compatible (Je t (x t))) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {u : ℝ × ℝ → V}
    (hu : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ → ContDiffAt ℝ 2 u z)
    (hc : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ →
      ω.Compatible (J z (u z)))
    (hF : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn
      (fun s t ↦ u (realChart positive.cylindricalEndLift (s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
      (u ∘ realChart positive.cylindricalEndLift) (s, t)) 0 atTop (Icc 0 1)) :
    ∃ C R : ℝ, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖} →
      ∫ ζ in univ ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ ≤
        C * ∫ z, ‖Complex.equivRealProdCLM.symm z‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u η z‖ ^ 2 := by
  set φ := realChart positive.cylindricalEndLift
  have hmem {R : ℝ} {ζ : ℝ × ℝ} :
      Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm (φ ζ)‖ ↔ R < ζ.1 := by
    rw [positive.exp_lt_norm_symm_realChart_cylindricalEndLift_iff, endSign_positive, one_mul]
  have hJeq' (ζ : ℝ × ℝ) (hζ : r < positive.endSign * ζ.1) : J (φ ζ) = Je ζ.2 :=
    hJeq ζ (by rwa [endSign_positive, one_mul] at hζ)
  -- Beyond the height `max r 2` in end coordinates, `J` is `J_e(t)` and the datum is `H(t) dt`.
  have hR₀ {ζ : ℝ × ℝ} (hζ : max r 2 < ζ.1) : r < ζ.1 ∧ 2 ≤ ζ.1 :=
    ⟨(le_max_left _ _).trans_lt hζ, (le_max_right _ _).trans hζ.le⟩
  -- The adjoint end estimate in the chart `φ`, whose Jacobian is `4π² ‖w‖²`.
  obtain ⟨C, R, hR, hest⟩ :=
    ω.exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_of_chart
      (R₁ := max r 2) hX hHs hx hnd hJe hJex
      (fun ζ _ ↦ (contDiff_realChart positive.contDiff_cylindricalEndLift).contDiffAt)
      (fun ζ _ ↦ isComplexLinearMap_fderiv_realChart (positive.hasDerivAt_cylindricalEndLift _))
      (fun ζ _ ↦ TauCeti.Complex.fderiv_realChart_ne_zero (positive.hasDerivAt_cylindricalEndLift _)
        (mul_ne_zero (by simp [Real.pi_ne_zero]) (positive.cylindricalEndLift_ne_zero _)))
      (realChart_cylindricalEndLift_add_one positive)
      ((injOn_realChart_cylindricalEndLift positive 0).mono
        (prod_mono (subset_univ _) (by rw [zero_add]; exact Ioo_subset_Ico_self)))
      (fun ζ hζ ↦ hJeq ζ (hR₀ hζ).1)
      (fun ζ _ ↦ congrFun (perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal
        positive H) ζ)
      (fun ζ hζ ↦ funext fun x ↦ by
        simp [perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag positive hH,
          Real.smoothTransition.one_of_one_le (show 1 ≤ ζ.1 - 1 by linarith [(hR₀ hζ).2])])
      (fun ζ hζ ↦ contDiffAt_of_comp_realChart_cylindricalEndLift_eq positive
        (hJe.of_le one_le_two) hJeq' (hmem.2 (hR₀ hζ).1) _)
      (fun ζ hζ ↦ hu _ (hmem.2 (hR₀ hζ).1)) (fun ζ hζ ↦ hc _ (hmem.2 (hR₀ hζ).1))
      (fun ζ hζ ↦ hF _ (hmem.2 (hR₀ hζ).1)) hux hδ
      (w := fun z ↦ 4 * π ^ 2 * ‖Complex.equivRealProdCLM.symm z‖ ^ 2) (fun z ↦ by positivity)
      (fun ζ _ ↦ (det_fderiv_realChart_cylindricalEndLift positive ζ).trans_le (le_of_eq (by ring)))
  refine ⟨C * (4 * π ^ 2), R, fun η hη hηc hηR ↦ ?_⟩
  -- In end coordinates `η` vanishes off a band `(R, b) × ℝ`, and so does `η'`.
  obtain ⟨b, hvan⟩ := exists_forall_notMem_Ioo_realChart_cylindricalEndLift_eq_zero hηc hηR
  have hvan' (s t : ℝ) (hs : s ∉ Ioo R b) : covectorPullback φ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η (s, t) = 0 :=
    covectorPullback_eq_zero_of_apply_eq_zero _ _ u (hvan s t hs)
  calc _ = ∫ ζ in Ioi (max r 2) ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback φ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (MeasurableSet.univ.prod measurableSet_Icc) (prod_mono (subset_univ _) subset_rfl)
          fun ζ hζ ↦ ?_
        have h := eventuallyEq_zero_of_forall_notMem_Ioo_of_fst_notMem_Icc hvan'
          fun h ↦ hζ.2 ⟨hR.trans_le h.1, hζ.1.2⟩
        rw [sobolevDensity_congr_of_eventuallyEq h, sobolevDensity_zero]
    _ ≤ _ := (hest hη hvan (integrable_mul_norm_floerLinearizationAdjoint_sq_positive ω hH hHs
          (hJe.of_le one_le_two) hJeq' (fun z hz ↦ (hu z hz).of_le one_le_two) (hη.of_le one_le_two)
          hηc fun z hz ↦ lt_trans (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos, le_max_left r 2]))
            (hηR hz))).trans_eq (by simp_rw [mul_assoc, integral_const_mul])

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The asymptotic orbit of a finite-energy PSS plane.** Let `u` be `C³` on a part `‖w‖ > r` of
the end of the PSS plane `p`, with image in a compact set `K`, solving there the Floer equation for
the perturbation of a jointly `C³` period-one Hamiltonian `H` whose suspended vector field is
globally Lipschitz, with finite energy there. Suppose that the structures are cylindrical there,
`J(w) = J_t` with `t` the angular coordinate of `w`, for a one-periodic `C²` family `J_t` which is
tamed by `ω` on `K`, and that every one-periodic orbit of `H` in `K` is nondegenerate. Then there
are a one-periodic orbit `x` of `H` in `K` and a height `a`, with the part `‖w‖ > exp (2π a)` of
the plane inside the part `‖w‖ > r`, such that in the coordinates of the end lift `φ`, from
`ε s > a` on, `J(φ(s, t)) = J_t`, and the loops `t ↦ u(φ(ε s, t))` converge uniformly to `x` as
`s → ∞` while the slice defect `∂t (u ∘ φ) - X_{H_t}(u ∘ φ)` at `(ε s, t)` tends uniformly to
zero. These are the hypotheses of the end estimates of `D_u` and of its formal adjoint; they follow
from the exponential decay of the end
(`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_pssPlanePerturbation`). -/
theorem exists_tendstoUniformlyOn_sliceDefect_of_finite_energy (ω : SymplecticForm V)
    (p : PSSPlane) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V} (hK : IsCompact K)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Tames (Jq t y))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {r : ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (p.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hu : ContDiffOn ℝ 3 u {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0)) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      (∀ t, x t ∈ K) ∧ ∃ a : ℝ,
        {z : ℝ × ℝ | Real.exp (2 * π * a) < ‖Complex.equivRealProdCLM.symm z‖} ⊆
          {z | r < ‖Complex.equivRealProdCLM.symm z‖} ∧
        (∀ ζ : ℝ × ℝ, a < p.endSign * ζ.1 → J (realChart p.cylindricalEndLift ζ) = Jq ζ.2) ∧
        TendstoUniformlyOn (fun s t ↦ u (realChart p.cylindricalEndLift (p.endSign * s, t))) x
          atTop (Icc 0 1) ∧
        TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
          (u ∘ realChart p.cylindricalEndLift) (p.endSign * s, t)) 0 atTop (Icc 0 1) := by
  -- The end converges exponentially fast in `C¹` to the stationary cylinder of an orbit `x`.
  obtain ⟨x, hxper, hx, κ, hκ, A, hdecay⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_pssPlanePerturbation
      (J := fun z ↦ J z (u z)) p hH hHs hu hK huK hF hE isOpen_univ hJq.contDiffOn hJqper
      (subset_univ _) hJqK (fun z hz ↦ by rw [hJ z hz]) hL hnd
  have hrealChart (s t : ℝ) : Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑s + ↑t * Complex.I)) = realChart p.cylindricalEndLift (s, t) := by
    rw [realChart_apply, Complex.equivRealProdCLM_symm_apply]
  simp only [hrealChart] at hdecay
  have hloop (S : Set ℝ) : TendstoUniformlyOn
      (fun s t ↦ u (realChart p.cylindricalEndLift (p.endSign * s, t))) x atTop S :=
    tendstoUniformlyOn_of_dist_le (Real.tendsto_const_mul_exp_neg_mul_atTop A hκ)
      (hdecay.mono fun s hs t _ ↦ by
        rw [dist_eq_norm]
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t))
  obtain ⟨a, -, hsub⟩ := exists_le_exp_lt_norm_subset 2 r
  -- The orbit stays in `K`, as a limit of loops in `K`.
  have hxK (t : ℝ) : x t ∈ K := by
    refine hK.isClosed.mem_of_tendsto ((hloop {t}).tendsto_at (mem_singleton t)) ?_
    filter_upwards [eventually_gt_atTop a] with s hs
    exact huK _ (hsub (p.exp_lt_norm_symm_realChart_cylindricalEndLift_iff.2
      (by simpa [← mul_assoc] using hs)))
  -- Far out on the end, `J` is `J_t` in end coordinates.
  refine ⟨x, hxper, hx, hxK, a, hsub, fun ζ hζ ↦ ?_, hloop _,
    tendstoUniformlyOn_sliceDefect_of_le_exp ω p hL hκ hdecay _⟩
  rw [hJ _ (hsub (p.exp_lt_norm_symm_realChart_cylindricalEndLift_iff.2 hζ)), realChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, apply_im_endCoord_cylindricalEndLift hJqper,
    Complex.equivRealProdCLM_symm_apply_im]

/-- **The end estimate on a finite-energy PSS plane.** Let `u` be `C³` on a part `‖w‖ > r` of the
end of the PSS plane `p`, with image in a compact set `K`, solving there the Floer equation for
the perturbation of a jointly `C³` period-one Hamiltonian `H` whose suspended vector field is
globally Lipschitz, with finite energy there. Suppose that the structures are cylindrical there,
`J(w) = J_t` with `t` the angular coordinate of `w`, for a one-periodic `C²` family `J_t` which is
compatible with `ω` on `K`, and that every one-periodic orbit of `H` in `K` is nondegenerate.
Then there are `C` and `R` such that every `C²` section `ξ` with compact support in the part
`‖w‖ > exp (2π R)` of the end satisfies

`∫_{ℝ × [0, 1]} (‖∂s (ξ ∘ φ)‖² + ‖∂t (ξ ∘ φ)‖² + ‖ξ ∘ φ‖²) ≤ C ∫ ‖D_u ξ‖²`

where `φ` is the end lift and `D_u` the linearized Floer operator of the perturbation of the
plane. The end of `u` converges exponentially fast to a nondegenerate orbit
(`exists_tendstoUniformlyOn_sliceDefect_of_finite_energy`), which gives the hypotheses of
`exists_forall_setIntegral_comp_realChart_le_mul_integral_floerLinearization`. -/
theorem exists_forall_setIntegral_comp_realChart_le_mul_integral_floerLinearization_of_finite_energy
    (ω : SymplecticForm V) (p : PSSPlane) {H : ℝ → V → ℝ} (hH : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V} (hK : IsCompact K)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Compatible (Jq t y))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {r : ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (p.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hu : ContDiffOn ℝ 3 u {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0)) :
    ∃ C R : ℝ, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖} →
      ∫ ζ in univ ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
            ‖(ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2) ≤
        C * ∫ z, ‖ω.floerLinearization (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u ξ z‖ ^ 2 := by
  have hΩ : IsOpen {z : ℝ × ℝ | r < ‖Complex.equivRealProdCLM.symm z‖} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨x, hxper, hx, hxK, a, hsub, hJeq, hux, hδ⟩ :=
    ω.exists_tendstoUniformlyOn_sliceDefect_of_finite_energy p hH hHs hL hK hJq hJqper
      (fun t y hy ↦ (hJqK t y hy).tames) hJ hu huK hF hE hnd
  exact ω.exists_forall_setIntegral_comp_realChart_le_mul_integral_floerLinearization
    p hH (hHs.of_le (by norm_num)) hL hx (hnd x hxper hx hxK) (Je := Jq) (hJq.of_le one_le_two)
    (fun t ↦ hJqK t _ (hxK t)) hJeq
    (fun z hz ↦ (hu.contDiffAt (hΩ.mem_nhds (hsub hz))).of_le (by norm_num))
    (fun z hz ↦ hF z (hsub hz)) hux hδ

end InnerProductSpace

end TauCeti.SymplecticForm

namespace TauCeti.Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Floer operator is continuous on the end.** On the part `‖w‖ > exp (2π r)` of the plane,
where the structures `J` are the continuous family `J_e(t)` read in the end lift, the Floer
operator of a `C¹` map for perturbation data `(P_s, P_t)` which are `C¹` on the whole plane is
continuous. -/
theorem continuousOn_floerOperator_of_contDiff [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    {Ps Pt : ℝ × ℝ → V → ℝ} (hPs : ContDiff ℝ 1 (uncurry Ps)) (hPt : ContDiff ℝ 1 (uncurry Pt))
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ 1 w) :
    ContinuousOn (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ps Pt w)
      {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖} := by
  refine fun z hz ↦ ContinuousAt.continuousWithinAt ?_
  have hd := hw.continuous_fderiv one_ne_zero
  have hXs := (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) hPs).continuous
  have hXt := (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) hPt).continuous
  -- On the end, `J` is continuous jointly in the domain and the target point.
  have hJz : ContinuousAt (fun z ↦ (J z (w z)).toLinearMap.toContinuousLinearMap) z :=
    ((contDiffAt_of_comp_realChart_cylindricalEndLift_eq positive (n := 0)
      (contDiff_zero.2 hJe) (fun ζ hζ ↦ hJeq ζ (by simpa using hζ)) hz (w z)).continuousAt).comp
      (f := fun z ↦ (z, w z)) (continuous_id.prodMk hw.continuous).continuousAt
  rw [funext (ω.floerOperator_def (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ps Pt w)]
  exact ((hd.clm_apply continuous_const).sub
    (hXs.comp (continuous_id.prodMk hw.continuous))).continuousAt.add
    (hJz.clm_apply ((hd.clm_apply continuous_const).sub
      (hXt.comp (continuous_id.prodMk hw.continuous))).continuousAt)

/-- If `J` is `C¹` along `u` and `u` is `C¹`, a `C¹` covector field `η` with compact support in the
part `‖w‖ > exp (2π R)` of the end has integrable `W^{1,2}` energy density over `ℝ × [0, 1]` when
read in end coordinates as the pulled-back form: in end coordinates it vanishes off a band. -/
theorem integrableOn_sobolevDensity_covectorPullback (p : PSSPlane)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {u : ℝ × ℝ → V} (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hu : ContDiff ℝ 1 u) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) {R : ℝ}
    (hηR : tsupport η ⊆ {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖}) :
    IntegrableOn (sobolevDensity (covectorPullback (realChart p.cylindricalEndLift) J u η))
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  set φ := realChart p.cylindricalEndLift
  have hφ : ContDiff ℝ 2 φ := contDiff_realChart p.contDiff_cylindricalEndLift
  -- The pulled-back form is `C¹`, since `J` is `C¹` along `u`.
  have hη' : ContDiff ℝ 1 (covectorPullback φ J u η) := by
    refine contDiff_covectorPullback_of_contDiffOn isOpen_univ (fun ζ _ ↦ ?_)
      (hη.comp (hφ.of_le one_le_two)) (subset_univ _)
    have hdφ : ContDiff ℝ 1 fun ζ ↦ fderiv ℝ φ ζ stdComplexLineReal :=
      (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hJu : ContDiffAt ℝ 1 (fun ζ ↦ J (φ ζ) (u (φ ζ))) ζ :=
      (hJ (φ ζ)).comp (f := fun ζ ↦ (φ ζ, u (φ ζ))) ζ
        ((hφ.of_le one_le_two).contDiffAt.prodMk (hu.comp (hφ.of_le one_le_two)).contDiffAt)
    exact (((contDiff_fst.comp hdφ).contDiffAt.smul
      (contDiffAt_const (c := (1 : V →L[ℝ] V)))).add
      ((contDiff_snd.comp hdφ).contDiffAt.smul hJu)).contDiffWithinAt
  -- In end coordinates, `η` vanishes off a band `[a, b] × ℝ`.
  obtain ⟨a, b, -, -, -, -, hout⟩ := p.exists_band_of_tsupport_subset hηc hηR
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc a b ×ˢ Icc 0 1)
    ((continuous_sobolevDensity hη').continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)) (MeasurableSet.univ.prod measurableSet_Icc)
    fun ζ hζ ↦ ?_
  have h0 : covectorPullback φ J u η =ᶠ[𝓝 ζ] 0 := by
    filter_upwards [hout ζ fun h ↦ hζ.2 ⟨h, hζ.1.2⟩] with ζ' h
    have h' : η (φ ζ') = 0 := by simpa only [Function.comp_apply, Pi.zero_apply] using h
    exact covectorPullback_eq_zero_of_apply_eq_zero φ J u h'
  rw [sobolevDensity_congr_of_eventuallyEq h0, sobolevDensity_zero]

/-- If `J` is `C¹` along `u` and `u` is `C¹`, a `C¹` covector field `η` with compact support, read
in the end lift of the positive plane as the pulled-back form, has integrable `W^{1,2}` energy
density on every half-cylinder `s > R`, `0 ≤ t ≤ 1`: far out on the end it vanishes. -/
theorem integrableOn_sobolevDensity_covectorPullback_positive {J : ℝ × ℝ → V → V →L[ℝ] V}
    {u : ℝ × ℝ → V} (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, u z)) (hu : ContDiff ℝ 1 u)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (R : ℝ) :
    IntegrableOn (sobolevDensity (covectorPullback (realChart positive.cylindricalEndLift) J u η))
      (Ioi R ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨N, hN⟩ := positive.exists_eventuallyEq_zero_comp_realChart_cylindricalEndLift hηc
  exact integrableOn_sobolevDensity_of_eventuallyEq_zero
    (continuous_sobolevDensity (contDiff_covectorPullback (n := 1)
      (contDiff_realChart positive.contDiff_cylindricalEndLift) (fun z _ ↦ hJ z)
      (fun z _ ↦ hu.contDiffAt) hη (subset_univ _)))
    (N := N) (fun ζ hζ ↦ (hN ζ (by rwa [endSign_positive, one_mul])).mono fun _ h ↦
      covectorPullback_eq_zero_of_apply_eq_zero _ _ _ h) R

end TauCeti.Floer.PSSPlane
