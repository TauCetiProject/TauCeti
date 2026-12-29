/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.ODE.SuperlinearBound
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Plane.Action
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bounded Floer planes have bounded energy

Let `K` be a Hamiltonian perturbation on the plane `ℂ` which is `H(t) dt` far out on the cylindrical
end, for a one-periodic Hamiltonian `H` on a symplectic vector space `(V, ω)`, and let `B ⊆ V` be
compact. Let `J(z, x)` be almost complex structures on `V` which are tamed by `ω` for `x ∈ B`, and
which far out on the end are `J_e(t, x)`. The components of `K` are assumed to be `C³` and `J` to be
`C²`. This file shows that the solutions `u : ℂ → V` of the Floer equation `(du - X_K)^{0,1} = 0`
for `J(z, u)` with values in `B` have uniformly bounded energy
(`TauCeti.SymplecticForm.exists_forall_lintegral_floerEnergyDensity_le_of_isCompact`). Nothing is
assumed about `u` at the end, neither finiteness of the energy nor an asymptotic orbit. So in the
definition of a moduli space of planes in `B` a bound on the energy is not a condition.

The energy is the limit of the actions of the loops along the end, up to a bounded term, and the
proof shows that these actions cannot be large.

* **The energy identity.** The energy over the disc `‖w‖ ≤ exp (2πR)` is the action of the loop on
  its boundary circle minus the integral of the curvature of `K`
  (`TauCeti.SymplecticForm.`
  `integral_floerEnergyDensity_closedBall_eq_endSign_mul_hamiltonianAction_sub`). The curvature
  vanishes on the end
  (`TauCeti.SymplecticForm.hamiltonianCurvature_eq_zero_of_exp_lt_norm`), so its integral is bounded
  (`TauCeti.SymplecticForm.exists_forall_abs_setIntegral_hamiltonianCurvature_closedBall_le`). If
  the actions of the loops converge, the identity on discs gives the energy of the whole plane
  (`TauCeti.SymplecticForm.`
  `integrable_and_integral_floerEnergyDensity_eq_endSign_mul_sub`).
* **The action grows at least quadratically.** On the end the action `y(s)` of the loop at height
  `s` has derivative `y'(s) = ∫ ‖∂_s u‖²`, for the norm of `ω` and `J`
  (`TauCeti.SymplecticForm.hasDerivAt_hamiltonianAction_slice`). A loop `x` in `B` satisfies
  `A_H(x)² ≤ C (1 + ∫ ‖x' - X_H(x)‖²)`
  (`TauCeti.SymplecticForm.exists_forall_sq_hamiltonianAction_le`), and by the Floer equation the
  right-hand side is at most a constant times `1 + y'(s)`.
* **Comparison.** Hence `y² ≤ C (1 + y')` on a half-line. A solution of this inequality which
  exceeds `√(2C)` blows up in finite time, so `y ≤ √(2C)`
  (`TauCeti.le_sqrt_of_forall_sq_le_mul_one_add`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  planes with a Hamiltonian perturbation on the end and their energy identity.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 8, on the energy and the curvature of Hamiltonian
  perturbations.
-/

public section

open Filter Set Function Topology MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ}

/-! ### The energy over discs -/

section Disc

variable {p : PSSPlane} {K : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {u : ℝ × ℝ → V}

omit [FiniteDimensional ℝ V] in
/-- Along a map `u`, the components of a perturbation that is `H(t) dt` beyond the height `T₀` of
the end and those of the perturbation of the PSS plane given by `H` have derivatives with the same
integrals over the disc `‖w‖ ≤ exp (2πR)`, `R ≥ max T₀ 2`: their difference is supported there. -/
private theorem setIntegral_fderiv_apply_sub_fderiv_perturbation_apply_eq_zero
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) (hH : Periodic H 1)
    (hHs : ContDiff ℝ 1 (uncurry H)) (hu : ContDiff ℝ 1 u) {R : ℝ} (hR : max T₀ 2 ≤ R) (v : ℂ)
    (hv : ContDiff ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)) (e : ℝ × ℝ) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * Real.pi * R)),
      (fderiv ℝ (fun z ↦ K (Complex.equivRealProdCLM.symm z) (u z) v) z e -
        fderiv ℝ (fun z ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) (u z) v) z e) =
      0 := by
  set D := Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * Real.pi * R))
  have hDc : IsCompact D := Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    (isCompact_closedBall _ _)
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h1 : ContDiff ℝ 1 (fun z ↦ K (Complex.equivRealProdCLM.symm z) (u z) v) :=
    hv.comp (contDiff_id.prodMk hu)
  have h2 : ContDiff ℝ 1 (fun z ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) (u z) v) :=
    (contDiff_uncurry_perturbation (p := p) hH hHs v).comp (contDiff_id.prodMk hu)
  have hsupp : ∀ z ∉ D, K (Complex.equivRealProdCLM.symm z) (u z) v -
      p.perturbation H (Complex.equivRealProdCLM.symm z) (u z) v = 0 := fun z hz ↦ by
    rw [p.eq_perturbation_of_exp_le_norm hKH hR (le_of_lt (by simpa [D] using hz)), sub_self]
  have hzero := integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
    (u := fun z ↦ K (Complex.equivRealProdCLM.symm z) (u z) v -
      p.perturbation H (Complex.equivRealProdCLM.symm z) (u z) v) (h1.sub h2)
    (HasCompactSupport.intro hDc hsupp) e
  simp only [fderiv_fun_sub (h1.differentiable one_ne_zero _) (h2.differentiable one_ne_zero _),
    _root_.sub_apply] at hzero
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).trans hzero
  rw [← _root_.sub_apply, ← fderiv_fun_sub (h1.differentiable one_ne_zero _)
    (h2.differentiable one_ne_zero _), fderiv_of_notMem_tsupport, _root_.zero_apply]
  exact fun h ↦ hz (closure_minimal (support_subset_iff'.2 hsupp) hDc.isClosed h)

/-- **The energy identity on discs of a plane with a cylindrical end.** Let `K` be a `C¹`
perturbation on the plane that is `H(t) dt` beyond the height `T₀` of the end, for a one-periodic
Hamiltonian `H`, and let `u` be a `C²` map. For `R ≥ max T₀ 2`, the Floer energy of `u` over the
disc `D_R = {‖w‖ ≤ exp (2πR)}` is `ε` times the action of the loop `t ↦ u(φ(ε R, t))` along the
boundary circle, minus the integrated curvature over the disc, for the end lift `φ` and the sign
`ε` of the end. No condition is imposed on `K` inside the disc. This extends
`integral_floerEnergyDensity_pssPlanePerturbation_closedBall_eq_endSign_mul_hamiltonianAction`, the
case of the perturbation of the PSS plane given by `H`. -/
theorem integral_floerEnergyDensity_closedBall_eq_endSign_mul_hamiltonianAction_sub
    (ω : SymplecticForm V)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) (hH : Periodic H 1)
    (hKs : ContDiff ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hu : ContDiff ℝ 2 u) {R : ℝ} (hR : max T₀ 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * Real.pi * R)),
        ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      p.endSign * ω.hamiltonianAction H
          (fun t ↦ (u ∘ realChart p.cylindricalEndLift) (p.endSign * R, t)) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * Real.pi * R)),
          ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  set D := Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * Real.pi * R))
  have hDc : IsCompact D := Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    (isCompact_closedBall _ _)
  have hHs : ContDiff ℝ 1 (uncurry H) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH hKs hKt
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  -- The components of `K` and those of the model perturbation have the same boundary terms.
  have hsi := setIntegral_fderiv_apply_sub_fderiv_perturbation_apply_eq_zero hKH hH hHs hu1 hR 1 hKs
    stdComplexLineImag
  have hti := setIntegral_fderiv_apply_sub_fderiv_perturbation_apply_eq_zero hKH hH hHs hu1 hR
    Complex.I hKt stdComplexLineReal
  have hP (v : ℂ) := contDiff_uncurry_perturbation (p := p) hH hHs v
  have hdc {f : ℝ × ℝ → V → ℝ} (hf : ContDiff ℝ 1 (uncurry f)) (e : ℝ × ℝ) :
      Continuous fun z ↦ fderiv ℝ (fun z ↦ f z (u z)) z e :=
    ((hf.comp (contDiff_id.prodMk hu1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f D :=
    hf.continuousOn.integrableOn_compact hDc
  -- So the energy of `K` plus its curvature has the integral it has for the model perturbation.
  have hmodel :=
    integral_floerEnergyDensity_pssPlanePerturbation_closedBall_eq_endSign_mul_hamiltonianAction
      (p := p) ω hH hHs hu ((le_max_right _ _).trans hR)
  rw [← ω.setIntegral_hamiltonianCurvature_pssPlanePerturbation_closedBall (p := p) hH hHs u
    ((le_max_right _ _).trans hR)] at hmodel
  have hloop : (fun t ↦ (u ∘ realChart p.cylindricalEndLift) (p.endSign * R, t)) =
      fun t : ℝ ↦ u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))) := funext fun t ↦ by
    simp [TauCeti.Complex.realChart_apply, Complex.equivRealProdCLM_symm_apply]
  have hcK := hint (ω.continuous_hamiltonianCurvature_comp hu.continuous hKs hKt)
  have hcP := hint (ω.continuous_hamiltonianCurvature_comp hu.continuous (hP 1) (hP Complex.I))
  have hEc := continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity isOpen_univ
    hu1.contDiffOn (by simpa using hKs.contDiffOn) (by simpa using hKt.contDiffOn))
  have hEP := hint (continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity isOpen_univ
    hu1.contDiffOn (by simpa using (hP 1).contDiffOn) (by simpa using (hP Complex.I).contDiffOn)))
  have hpt (z : ℝ × ℝ) := ω.floerEnergyDensity_eq (z := z) (hu1.differentiable one_ne_zero z)
    (hKs.differentiable one_ne_zero (z, u z)) (hKt.differentiable one_ne_zero (z, u z))
  have hpt' (z : ℝ × ℝ) := ω.floerEnergyDensity_eq (z := z) (hu1.differentiable one_ne_zero z)
    ((hP 1).differentiable one_ne_zero (z, u z))
    ((hP Complex.I).differentiable one_ne_zero (z, u z))
  have hkey := integral_sub
    (hint ((hdc hKt stdComplexLineReal).sub (hdc (hP Complex.I) stdComplexLineReal)))
    (hint ((hdc hKs stdComplexLineImag).sub (hdc (hP 1) stdComplexLineImag)))
  simp only [Pi.sub_apply] at hkey
  rw [hti, hsi, sub_zero] at hkey
  have hsum := integral_sub ((hint hEc).add hcK) (hEP.add hcP)
  simp only [Pi.add_apply] at hsum
  have hdiff := hsum.symm.trans ((integral_congr_ae (.of_forall fun z ↦ by
    simp only [hpt, hpt']
    ring)).trans hkey)
  rw [hloop]
  linarith [integral_add (hint hEc) hcK, integral_add hEP hcP]

end Disc

section Bound

variable {p : PSSPlane} {K : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {B : Set V}

/-- **The curvature vanishes on the end.** Let `K` be a perturbation on the plane that is `H(t) dt`
beyond the height `T₀` of the end, for a one-periodic Hamiltonian `H` of class `C¹`. Then the
curvature of `K` vanishes at the points of the plane of height more than `max T₀ 2`. -/
theorem hamiltonianCurvature_eq_zero_of_exp_lt_norm (ω : SymplecticForm V)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) (hH : Periodic H 1)
    (hHs : ContDiff ℝ 1 (uncurry H)) {z : ℝ × ℝ}
    (hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) (x : V) :
    ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z x = 0 := by
  -- Near `z` the perturbation is the model perturbation, which has no curvature there.
  have hev : ∀ᶠ z' in 𝓝 z, K (Complex.equivRealProdCLM.symm z') =
      p.perturbation H (Complex.equivRealProdCLM.symm z') := by
    filter_upwards [(isOpen_lt continuous_const
      Complex.equivRealProdCLM.symm.continuous.norm).mem_nhds hz] with z' hz'
    exact p.eq_perturbation_of_exp_le_norm hKH le_rfl (le_of_lt hz')
  rw [ω.hamiltonianCurvature_congr_of_eventuallyEq
    (Ks' := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hev.mono fun z' h ↦ by simp only [h]) (hev.mono fun z' h ↦ by simp only [h])]
  refine ω.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt hH hHs ?_ _
  rw [endSign_mul_re_endCoord, lt_div_iff₀ Real.two_pi_pos,
    Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hz)]
  refine lt_of_le_of_lt ?_ hz
  rw [mul_comm]
  gcongr
  exact le_max_right _ _

/-- **The energy of a plane with a cylindrical end.** Let `K` be a `C¹` perturbation on the plane
that is `H(t) dt` beyond the height `T₀` of the end, for a one-periodic Hamiltonian `H`, and let `u`
be a `C²` solution of the Floer equation `(du - X_K)^{0,1} = 0` on the plane, for almost complex
structures `J(z)` tamed by `ω`. If the actions of the loops `t ↦ u(φ(ε R, t))` along the end tend to
`a` as `R → ∞`, then the energy density of `u` is integrable, and the energy is

`E(u) = ε a - ∫_ℂ R_K(u)`,

for the end lift `φ` and the sign `ε` of the end. In particular the right-hand side is nonnegative.
For the perturbation of the PSS plane given by `H`, the energy as an integral with values in
`[0, ∞]` is computed in
`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_pssPlanePerturbation_eq`. -/
theorem integrable_and_integral_floerEnergyDensity_eq_endSign_mul_sub
    (ω : SymplecticForm V)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) (hH : Periodic H 1)
    (hKs : ContDiff ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z, ω.Tames (J z))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a : ℝ} (ha : Tendsto (fun R ↦ ω.hamiltonianAction H
      (fun t ↦ (u ∘ realChart p.cylindricalEndLift) (p.endSign * R, t))) atTop (𝓝 a)) :
    Integrable (ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∧
      ∫ z, ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
        p.endSign * a -
          ∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hHs : ContDiff ℝ 1 (uncurry H) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH hKs hKt
  have hEc := continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity isOpen_univ
    (hu.of_le one_le_two).contDiffOn (by simpa using hKs.contDiffOn)
    (by simpa using hKt.contDiffOn))
  -- The curvature is supported in a disc, so the energies of the discs `D_R` converge.
  have hlim : Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
      Metric.closedBall 0 (Real.exp (2 * Real.pi * R)), ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) atTop
      (𝓝 (p.endSign * a -
        ∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))) := by
    refine ((ha.const_mul p.endSign).sub_const _).congr' <|
      (eventually_ge_atTop (max T₀ 2)).mono fun R hR ↦ ?_
    beta_reduce
    rw [ω.integral_floerEnergyDensity_closedBall_eq_endSign_mul_hamiltonianAction_sub hKH hH hKs hKt
      hu hR, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_]
    have hz' : Real.exp (2 * Real.pi * R) < ‖Complex.equivRealProdCLM.symm z‖ := by simpa using hz
    exact ω.hamiltonianCurvature_eq_zero_of_exp_lt_norm hKH hH hHs
      (lt_of_le_of_lt (by gcongr) hz') _
  have hae : AECover volume atTop fun R : ℝ ↦ Complex.equivRealProdCLM.symm ⁻¹'
      Metric.closedBall (0 : ℂ) (Real.exp (2 * Real.pi * R)) :=
    aecover_preimage_closedBall Complex.equivRealProdCLM.symm.continuous
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.two_pi_pos))
  have hE0 := ae_of_all volume fun z ↦ ω.floerEnergyDensity_nonneg (hJ z) (hfl z)
  have hEi (R : ℝ) := hEc.continuousOn.integrableOn_compact (μ := volume)
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall (0 : ℂ) (Real.exp (2 * Real.pi * R))))
  exact ⟨hae.integrable_of_integral_tendsto_of_nonneg_ae _ hEi hE0 hlim,
    hae.integral_eq_of_tendsto_of_nonneg_ae _ hE0 hEi hlim⟩

/-- **The integrated curvature over discs is uniformly bounded.** Let `K` be a `C¹` perturbation on
the plane that is `H(t) dt` beyond the height `T₀` of the end, for a one-periodic Hamiltonian `H`,
and let `B` be a compact set. The integrals of the curvature `R_K(u)` over the discs
`‖w‖ ≤ exp (2πR)`, `R ≥ max T₀ 2`, are bounded, uniformly in `R` and in the map `u` into `B`: the
curvature vanishes on the end. -/
theorem exists_forall_abs_setIntegral_hamiltonianCurvature_closedBall_le (ω : SymplecticForm V)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) (hH : Periodic H 1) (hB : IsCompact B)
    (hKs : ContDiff ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)) :
    ∃ C, ∀ u : ℝ × ℝ → V, (∀ z, u z ∈ B) → ∀ R, max T₀ 2 ≤ R →
      |∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * Real.pi * R)),
        ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ C := by
  set D : ℝ → Set (ℝ × ℝ) := fun R ↦
    Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * Real.pi * R))
  have hDc (R : ℝ) : IsCompact (D R) :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hHs : ContDiff ℝ 1 (uncurry H) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH hKs hKt
  have hcont : Continuous fun q : (ℝ × ℝ) × V ↦
      ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) q.1 q.2 :=
    (ω.continuous_hamiltonianCurvature_family (P := ℝ)
      (Ks := fun _ z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun _ z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (hKs.comp (contDiff_fst.snd.prodMk contDiff_snd))
      (hKt.comp (contDiff_fst.snd.prodMk contDiff_snd))).comp
        (((continuous_const (y := (0 : ℝ))).prodMk continuous_fst).prodMk continuous_snd)
  obtain ⟨C, hC⟩ := ((hDc (max T₀ 2)).prod hB).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C * volume.real (D (max T₀ 2)), fun u hu R hR ↦ ?_⟩
  have hsub : D (max T₀ 2) ⊆ D R := preimage_mono (Metric.closedBall_subset_closedBall (by gcongr))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hDc R).isClosed.measurableSet hsub]
  · exact norm_setIntegral_le_of_norm_le_const (hDc _).measure_lt_top fun z hz ↦
      hC (z, u z) ⟨hz, hu z⟩
  · -- Off the smaller disc there is no curvature.
    rintro z ⟨-, hz⟩
    exact ω.hamiltonianCurvature_eq_zero_of_exp_lt_norm hKH hH hHs (by simpa [D] using hz) _

end Bound

section Energy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **The actions of the loops of bounded solutions are bounded above.** For the data of
`TauCeti.SymplecticForm.exists_forall_lintegral_floerEnergyDensity_le_of_isCompact`, the actions of
the loops on the end `s ≥ T₀` of the solutions with values in `B` have a common upper bound. The
action `y(s)` satisfies `y ^ 2 ≤ C (1 + y')`, and a solution of this inequality that exceeds
`√(2C)` blows up in finite time. -/
private theorem exists_forall_hamiltonianAction_comp_realChart_le (ω : SymplecticForm V)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ positive.endSign * (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) (hB : IsCompact B)
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    ∃ A : ℝ, ∀ u : ℝ × ℝ → V, ContDiff ℝ 2 u → (∀ z, u z ∈ B) →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      ∀ s, T₀ ≤ s → ω.hamiltonianAction H
        (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) ≤ A := by
  have hH1 := hHs.of_le one_le_two
  have hHt (t : ℝ) : Differentiable ℝ (H t) :=
    (hHs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  obtain ⟨C₀, hC₀, hiso⟩ := ω.exists_forall_sq_hamiltonianAction_le hH1 hB
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le (ω := ω) hB
    (J := Je)
    (contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) hJ).continuous.continuousOn
    (periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive T₀)
      fun t ↦ hJeq (T₀, t) le_rfl)
    fun t x hx ↦ by
      simpa only [hJeq (T₀, t) le_rfl] using
        hJt (realChart positive.cylindricalEndLift (T₀, t)) x hx
  set C := C₀ * max 1 ((1 + M ^ 2) / c)
  refine ⟨√(2 * C), fun u hu huB hfl s hs ↦ ?_⟩
  set v := u ∘ realChart positive.cylindricalEndLift
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_realChart positive.contDiff_cylindricalEndLift)
  have hvfl {s : ℝ} (hs : T₀ ≤ s) (t : ℝ) :=
    isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift (p := positive)
      (ζ := (s, t)) hKH hH (by simpa using hs) (hu.differentiable two_ne_zero _) (hHt _ _) (hfl _)
  have hg {s : ℝ} (hs : T₀ ≤ s) : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v (s, t) :=
    setIntegral_nonneg measurableSet_Icc fun t _ ↦
      ω.floerEnergyDensity_nonneg (hJt _ _ (huB _)) (hvfl hs t)
  refine le_sqrt_of_forall_sq_le_mul_one_add (by positivity)
    (fun s _ ↦ ω.hasDerivAt_hamiltonianAction_slice hH1 hv
      (fun s ↦ by simpa [v] using periodic_comp_realChart_cylindricalEndLift positive u s 0) s)
    (fun s hs ↦ ?_) hs
  have hdef := ω.integral_norm_sq_sub_le_mul_setIntegral_floerEnergyDensity
    (J := fun z ↦ J (realChart positive.cylindricalEndLift z) (v z)) (s := s) (M := M)
    hHs isOpen_univ (hv.of_le one_le_two).contDiffOn
    (fun _ ↦ mem_univ _) hc (fun t _ w ↦ by rw [hJeq (s, t) hs]; exact (hcM t _ (huB _) w).1)
    (fun t _ w ↦ by rw [hJeq (s, t) hs]; exact (hcM t _ (huB _) w).2) fun t _ ↦ hvfl hs t
  have h := hiso (x := fun t ↦ v (s, t)) (x' := fun t ↦ fderiv ℝ v (s, t) (0, 1))
    (((hv.continuous_fderiv two_ne_zero).comp (Continuous.prodMk_right s)).clm_apply
      continuous_const)
    (fun t ↦ hasDerivAt_slice_right (hv.differentiable two_ne_zero _)) fun _ ↦ huB _
  have hg := hg hs
  set g := ∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v (s, t)
  calc _ ≤ C₀ * (1 + (1 + M ^ 2) / c * g) := h.trans (by gcongr)
    _ ≤ C₀ * (max 1 ((1 + M ^ 2) / c) * 1 + max 1 ((1 + M ^ 2) / c) * g) := by
        gcongr
        · simp
        · exact le_max_right _ _
    _ = C * (1 + g) := by simp only [C]; ring

/-- **Bounded solutions of the Floer equation on the plane have uniformly bounded energy.** Let `K`
be a perturbation on the plane that is `H(t) dt` beyond the height `T₀` of the end, for a
one-periodic Hamiltonian `H`, and suppose that beyond `T₀` the structures `J(z, x)`, read in the end
lift, are `J_e(t, x)`. Let `B` be a compact set such that `J(z, x)` is tamed by `ω` for every `z`
and every `x ∈ B`. Then there is a constant `E` such that every solution of the Floer equation on
the plane with values in `B` has energy at most `E`. Neither finiteness of the energy nor
convergence at the end is assumed, and `H` may be degenerate. -/
theorem exists_forall_lintegral_floerEnergyDensity_le_of_isCompact (ω : SymplecticForm V)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    ∃ E : ℝ, ∀ u : ℝ × ℝ → V, ContDiff ℝ 1 u → (∀ z, u z ∈ B) →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E := by
  have hKH' : ∀ w x, w ≠ 0 → T₀ ≤ positive.endSign * (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w := by simpa using hKH
  have hHs : ContDiff ℝ 3 (uncurry H) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH' hH hKs hKt
  have hKs1 := hKs.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hKt1 := hKt.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  obtain ⟨A, hA⟩ := ω.exists_forall_hamiltonianAction_comp_realChart_le hKH' hH
    (hHs.of_le (by norm_num)) hB hJt hJeq hJ
  obtain ⟨C, hcurv⟩ :=
    ω.exists_forall_abs_setIntegral_hamiltonianCurvature_closedBall_le hKH' hH hB hKs1 hKt1
  refine ⟨A + C, fun u hu huB hfl ↦ ?_⟩
  have hu2 : ContDiff ℝ 2 u := contDiffOn_univ.1
    (ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv (ℓ := 2) isOpen_univ isOpen_univ
      hJ.contDiffOn hKs.contDiffOn hKt.contDiffOn (fun _ _ ↦ mem_univ _) hu.contDiffOn
      fun z _ ↦ hfl z)
  have hE0 (z : ℝ × ℝ) := ω.floerEnergyDensity_nonneg (hJt z _ (huB z)) (hfl z)
  have hEc := continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity isOpen_univ
    hu.contDiffOn (by simpa using hKs1.contDiffOn) (by simpa using hKt1.contDiffOn))
  -- The energies over the discs are bounded by the energy identity, and they exhaust the energy.
  have hae : AECover volume atTop fun R : ℝ ↦ Complex.equivRealProdCLM.symm ⁻¹'
      Metric.closedBall (0 : ℂ) (Real.exp (2 * Real.pi * R)) :=
    aecover_preimage_closedBall Complex.equivRealProdCLM.symm.continuous
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.two_pi_pos))
  refine le_of_tendsto (hae.lintegral_tendsto_of_countably_generated
    (ENNReal.continuous_ofReal.comp hEc).measurable.aemeasurable)
    ((eventually_ge_atTop (max T₀ 2)).mono fun R hR ↦ ?_)
  have hDc : IsCompact (Complex.equivRealProdCLM.symm ⁻¹'
      Metric.closedBall (0 : ℂ) (Real.exp (2 * Real.pi * R))) :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hEc.continuousOn.integrableOn_compact hDc)
      (.of_forall hE0),
    ω.integral_floerEnergyDensity_closedBall_eq_endSign_mul_hamiltonianAction_sub hKH' hH hKs1 hKt1
      hu2 hR]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [endSign_positive, one_mul]
  linarith [hA u hu2 huB hfl R ((le_max_left _ _).trans hR), neg_le_of_abs_le (hcurv u huB R hR)]

end Energy

end SymplecticForm

end TauCeti
