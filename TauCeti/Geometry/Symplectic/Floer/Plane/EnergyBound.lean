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
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Bounded Floer planes have bounded energy

Let `K` be a Hamiltonian perturbation on the plane `ℂ` which is `H(t) dt` far out on the cylindrical
end, for a one-periodic Hamiltonian `H` on a symplectic vector space `(V, ω)`, and let `B ⊆ V` be
compact. This file shows that the solutions `u : ℂ → V` of the Floer equation `(du - X_K)^{0,1} = 0`
with values in `B` have uniformly bounded energy
(`TauCeti.SymplecticForm.exists_forall_lintegral_floerEnergyDensity_le_of_isCompact`). Nothing is
assumed about `u` at the end, neither finiteness of the energy nor an asymptotic orbit. So in the
definition of a moduli space of planes in `B` a bound on the energy is not a condition.

The energy is the limit of the actions of the loops along the end, up to a bounded term, and the
proof shows that these actions cannot be large.

* **The energy identity.** The energy over the disc `‖w‖ ≤ exp (2πR)` is the action of the loop on
  its boundary circle minus the integral of the curvature of `K`
  (`TauCeti.SymplecticForm.`
  `integral_floerEnergyDensity_closedBall_eq_endSign_mul_hamiltonianAction_sub`). The curvature
  vanishes on the end, so its integral is bounded
  (`TauCeti.SymplecticForm.exists_forall_abs_setIntegral_hamiltonianCurvature_closedBall_le`).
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

/-- On a compact set the integrand of the action is at most linear in the defect `x' - X_H(x)` of
the Hamilton equation. -/
private theorem exists_forall_abs_action_integrand_le (ω : SymplecticForm V)
    (hH : ContDiff ℝ 2 (uncurry H)) {B : Set V} (hB : IsCompact B) :
    ∃ P Q : ℝ, 0 ≤ P ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, ∀ v : V,
      |1 / 2 * ω x v + H t x| ≤ P * ‖v - ω.hamiltonianVectorField (H t) x‖ + Q := by
  have hXc : Continuous fun w : ℝ × V ↦ ω.hamiltonianVectorField (H w.1) w.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous
  obtain ⟨R, hR⟩ := hB.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨h, hh⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn hH.continuous.continuousOn
  obtain ⟨X, hX⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn hXc.continuousOn
  set P := ‖ω.toBilinForm.toContinuousBilinearMap‖ * max R 0
  have hP : 0 ≤ P := by positivity
  refine ⟨P, P * X + h, hP, fun t ht x hx v ↦ ?_⟩
  have h1 : ‖v‖ ≤ ‖v - ω.hamiltonianVectorField (H t) x‖ + X := by
    linarith [norm_le_norm_sub_add v (ω.hamiltonianVectorField (H t) x), hX (t, x) ⟨ht, hx⟩]
  have h2 : |ω x v| ≤ P * ‖v‖ :=
    (ω.abs_apply_le_opNorm_mul_norm_mul_norm _ _).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hR _ hx).trans (le_max_left _ _)) (by positivity))
      (norm_nonneg _)
  have h3 : |H t x| ≤ h := hh (t, x) ⟨ht, hx⟩
  have h4 := mul_le_mul_of_nonneg_left h1 hP
  calc _ ≤ |1 / 2 * ω x v| + |H t x| := abs_add_le _ _
    _ = 1 / 2 * |ω x v| + |H t x| := by rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ _ := by nlinarith [abs_nonneg (ω x v)]

/-- **A quadratic isoperimetric inequality for the action.** Let `H` be a `C²` time-dependent
Hamiltonian and `B` a compact set. There is a constant `C ≥ 0` such that every loop `x` in `B` with
continuous derivative `x'` satisfies `A_H(x) ^ 2 ≤ C (1 + ∫₀¹ ‖x' - X_{H_t}(x)‖ ^ 2 dt)`. No
condition is imposed at the endpoints of `[0, 1]`, or on the orbits of `H`. -/
theorem exists_forall_sq_hamiltonianAction_le (ω : SymplecticForm V)
    (hH : ContDiff ℝ 2 (uncurry H)) {B : Set V} (hB : IsCompact B) :
    ∃ C, 0 ≤ C ∧ ∀ {x x' : ℝ → V}, Continuous x' → (∀ t, HasDerivAt x (x' t) t) →
      (∀ t, x t ∈ B) → ω.hamiltonianAction H x ^ 2 ≤
        C * (1 + ∫ t in (0 : ℝ)..1, ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ ^ 2) := by
  have hXc : Continuous fun w : ℝ × V ↦ ω.hamiltonianVectorField (H w.1) w.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous
  obtain ⟨P, Q, hP, hPQ⟩ := ω.exists_forall_abs_action_integrand_le hH hB
  refine ⟨2 * P ^ 2 + 2 * Q ^ 2, by positivity, fun {x x'} hx' hx hxB ↦ ?_⟩
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hdc : Continuous fun t ↦ x' t - ω.hamiltonianVectorField (H t) (x t) :=
    hx'.sub (hXc.comp (continuous_id.prodMk hxc))
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |1 / 2 * ω (x t) (x' t) + H t (x t)| ≤
      P * ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ + Q := hPQ t ht _ (hxB t) _
  have hac : Continuous fun t ↦ 1 / 2 * ω (x t) (x' t) :=
    continuous_const.mul (ω.continuous_apply_comp hxc hx')
  have hHc : Continuous fun t ↦ H t (x t) := hH.continuous.comp (continuous_id.prodMk hxc)
  have hA : ω.hamiltonianAction H x =
      ∫ t in (0 : ℝ)..1, (1 / 2 * ω (x t) (x' t) + H t (x t)) := by
    rw [intervalIntegral.integral_add (hac.intervalIntegrable _ _)
      (hHc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hamiltonianAction_def,
      loopArea_def]
    simp only [(hx _).deriv]
  set I := ∫ t in (0 : ℝ)..1, ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ ^ 2
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hdn : Continuous fun t ↦ P * ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ :=
    continuous_const.mul hdc.norm
  have hdq : Continuous fun t ↦ P * ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ + Q :=
    hdn.add continuous_const
  have hbound : |ω.hamiltonianAction H x| ≤ P * √I + Q := by
    rw [hA]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine (intervalIntegral.integral_mono_on zero_le_one
      ((hac.add hHc).abs.intervalIntegrable _ _)
      (hdq.intervalIntegrable _ _) hpt).trans ?_
    rw [intervalIntegral.integral_add (hdn.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, one_smul]
    gcongr
    simpa using integral_le_sqrt_mul_sqrt_integral_sq zero_le_one
      ((hdc.norm.pow 2).intervalIntegrable 0 1)
  calc _ = |ω.hamiltonianAction H x| ^ 2 := (sq_abs _).symm
    _ ≤ (P * √I + Q) ^ 2 := by gcongr
    _ ≤ 2 * P ^ 2 * √I ^ 2 + 2 * Q ^ 2 := by nlinarith [sq_nonneg (P * √I - Q)]
    _ = 2 * P ^ 2 * I + 2 * Q ^ 2 := by rw [Real.sq_sqrt hI]
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg Q) hI, sq_nonneg P]

/-! ### The energy over discs -/

section Disc

variable {p : PSSPlane} {K : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {u : ℝ × ℝ → V}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Outside the disc `‖w‖ < exp (2πR)`, `R ≥ max T₀ 2`, a perturbation that is `H(t) dt` beyond the
height `T₀` of the end is the perturbation of the PSS plane given by `H`. -/
private theorem eq_perturbation_of_exp_le_norm
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) {R : ℝ} (hR : max T₀ 2 ≤ R) {w : ℂ}
    (hw : Real.exp (2 * Real.pi * R) ≤ ‖w‖) : K w = p.perturbation H w := by
  refine p.eq_perturbation_of_forall_eq_smul_endAngularForm hKH (hR.trans ?_)
  rw [endSign_mul_re_endCoord, le_div_iff₀ Real.two_pi_pos,
    Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hw), mul_comm R]
  exact hw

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
    rw [eq_perturbation_of_exp_le_norm hKH hR (le_of_lt (by simpa [D] using hz)), sub_self]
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
  rw [hloop, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq.1 hmodel, ← integral_add hEP hcP,
    ← integral_add (hint hEc) hcK, ← sub_eq_zero, ← hsum, ← hkey]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [hpt, hpt']
  ring

end Disc

/-- **The derivative of the action along a cylinder is the energy of the slice.** Let `u` be a `C²`
map of the strip with `u(s, 1) = u(s, 0)`. Then the action of the loop `u(s, ·)` is differentiable
in `s`, with derivative the integral over `{s} × [0, 1]` of the Floer energy density of `u` for the
Hamiltonian `H`. This is the differential form of the energy identity, and `u` need not solve the
Floer equation. -/
theorem hasDerivAt_hamiltonianAction_slice (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (hper : ∀ s, u (s, 1) = u (s, 0)) (s : ℝ) :
    HasDerivAt (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t)))
      (∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) s := by
  have hec : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) :=
    continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity isOpen_univ
      (hu.of_le one_le_two).contDiffOn contDiffOn_const
        (contDiff_uncurry_cylindrical hH).contDiffOn)
  have hgc : Continuous fun s ↦ ∫ t in Icc (0 : ℝ) 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) hec 0 1
  -- Near `s` the action is its value at `s - 1` plus the integral of the slice energies.
  have hFTC := (hgc.integral_hasStrictDerivAt (s - 1) s).hasDerivAt.const_add
    (ω.hamiltonianAction H fun t ↦ u (s - 1, t))
  refine hFTC.congr_of_eventuallyEq ((lt_mem_nhds (sub_one_lt s)).mono fun r hr ↦ ?_)
  have h := (ω.integrableOn_and_integral_setIntegral_floerEnergyDensity_eq hH isOpen_univ
    hu.contDiffOn hr.le (subset_univ _) fun s _ ↦ hper s).2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le] at h
  simp only [h, add_sub_cancel]

section Bound

variable {p : PSSPlane} {K : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {B : Set V}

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
  · -- Off the smaller disc `K` is the model perturbation, which has no curvature there.
    rintro z ⟨-, hz⟩
    have hz' : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖ := by
      simpa [D] using hz
    have hev : ∀ᶠ z' in 𝓝 z, K (Complex.equivRealProdCLM.symm z') =
        p.perturbation H (Complex.equivRealProdCLM.symm z') := by
      filter_upwards [(isOpen_lt continuous_const
        Complex.equivRealProdCLM.symm.continuous.norm).mem_nhds hz'] with z' hz'
      exact eq_perturbation_of_exp_le_norm hKH le_rfl (le_of_lt hz')
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq
      (Ks' := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      (hev.mono fun z' h ↦ by simp only [h]) (hev.mono fun z' h ↦ by simp only [h])]
    refine ω.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt hH hHs ?_ _
    rw [endSign_mul_re_endCoord, lt_div_iff₀ Real.two_pi_pos,
      Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hz')]
    refine lt_of_le_of_lt ?_ hz'
    rw [mul_comm]
    gcongr
    exact le_max_right _ _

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
  obtain ⟨C₀, hC₀, hiso⟩ := ω.exists_forall_sq_hamiltonianAction_le hHs hB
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
    (fun s ↦ hg) (fun s hs ↦ ?_) hs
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
