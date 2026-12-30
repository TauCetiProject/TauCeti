/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The curvature and the energy identity of the perturbation on a PSS plane

The energy identity `TauCeti.SymplecticForm.integral_floerEnergyDensity` on a rectangle expresses
the integrated Floer energy density of a map `u` as its symplectic area, plus a boundary term in
`K(u)`, minus the integrated curvature `∫ R_K(z, u(z))` of the perturbation `K`, where
`R_K = ∂_s K_t - ∂_t K_s - {K_s, K_t}`. This file bounds the curvature term: it computes the
curvature of the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a PSS plane, built from a
period-one Hamiltonian `H` on a manifold `M` with a smooth two-form `ω`, such as a closed
symplectic manifold, and bounds its integral over the whole plane. It then proves the energy
identity on the discs of the plane, for a nondegenerate two-form.

In the end coordinates `(s, t)` of the plane the perturbation is the continuation datum
`β(ε s - 1) H(t) dt` (`TauCeti.Floer.PSSPlane.endComponent_I`), so its curvature there is
`ε β'(ε s - 1) H(t)` (`SmoothTwoForm.hamiltonianCurvature_pssPlaneEndComponent`). It vanishes
outside the collar `1 ≤ ε s ≤ 2`
(`SmoothTwoForm.hamiltonianCurvature_pssPlaneEndComponent_eq_zero`). The integrated curvature
may be computed in any chart (`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_image`), and the
end lift `z ↦ exp (2π ε z)` maps a band of height one bijectively onto `ℂ ∖ {0}`; so a continuous
function vanishing along the end lift vanishes
(`TauCeti.Floer.PSSPlane.eq_zero_of_forall_apply_realChart_cylindricalEndLift_eq_zero`), and an
integrable function on the plane, read along the end lift and multiplied by its Jacobian, is
integrable on every band `S × [0, 1]`
(`TauCeti.Floer.PSSPlane.integrableOn_det_mul_comp_realChart_cylindricalEndLift`). Since `β' ≥ 0`
has total integral `1`, if `|H| ≤ B` then

`∫_ℂ |R_K(z, u(z))| dz ≤ B`

for every map `u : ℝ × ℝ → M`, measurable or not
(`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le`). Here the plane is
identified with `ℝ × ℝ` by `Complex.equivRealProdCLM`, and the curvature is computed in the global
coordinate `z = s + i t`, in which the `ds` and `dt` components of `K` are its values on the
tangent vectors `1` and `i`; in these coordinates the components of `K` are `C¹`
(`TauCeti.Floer.PSSPlane.contMDiff_uncurry_perturbation`). A symplectic vector space is the case
of the constant form `TauCeti.SymplecticForm.constSmooth`, through which the vector-space bound
`TauCeti.SymplecticForm.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le` is derived.

The same decomposition of the plane into the pole disc `‖w‖ < exp (2π)`, where `K` vanishes, and
the end integrates the energy identity over the disc `D_R = {‖w‖ ≤ exp (2πR)}`, bounded by the
circle `ε s = R`. On the end the rectangle identity applies in end coordinates; the boundary terms
along the angular sides cancel by periodicity, and the one on the circle `ε s = 1` vanishes with
the cutoff. For a `C¹` map `u` into `M` and `R ≥ 1` this gives

`∫_{D_R} E = ∫_{D_R} u^*ω + ε β(R - 1) ∫₀¹ H(t, u(φ(ε R + i t))) dt - ∫_{D_R} R_K(u)`

(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_pssPlanePerturbation_closedBall`),
where `φ` is the end lift and `u^*ω` is the intrinsic area density `ω(∂_s u, ∂_t u)` on
`T_{u(z)} M`. No integrability is assumed: the area density and `d(K(u))` are continuous, and in
end coordinates, times the Jacobian of the end lift, the curvature is the continuous function
`ε β'(ε s - 1) H(t, u)`. Closedness of `ω` is not used. For a solution of the Floer equation
`(du - X_K)^{0,1} = 0` on `D_R` with almost complex structures tamed by `ω` the energy density is
nonnegative, so the area plus the Hamiltonian boundary term bounds the integrated curvature
(`SmoothTwoForm.IsNondegenerate.integral_hamiltonianCurvature_pssPlanePerturbation_closedBall_le`).
For a symplectic vector space the identity is
`SymplecticForm.integral_floerEnergyDensity_pssPlanePerturbation_closedBall`, through the constant
form `SymplecticForm.constSmooth`. The curvature vanishes on the part `ε s > 2` of the end, where
`K` is `H(t) dt` (`SmoothTwoForm.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt`), so
for `R ≥ 2` its integral over `D_R` is its integral over the plane
(`SmoothTwoForm.setIntegral_hamiltonianCurvature_pssPlanePerturbation_closedBall`), and it is
integrable over every disc
(`SmoothTwoForm.integrableOn_hamiltonianCurvature_pssPlanePerturbation_closedBall`). For a vector
space target the area term is expressed through the action of the boundary loop in
`TauCeti.Geometry.Symplectic.Floer.Plane.Action`, and for a manifold target through the capped
action of the boundary loop, capped by the plane, in
`TauCeti.Geometry.Symplectic.Floer.Plane.CappedAction`.

Both files then exhaust the plane by the discs `{‖w‖ ≤ r}` (`TauCeti.aecover_preimage_closedBall`):
a nonnegative function whose integrals over these discs converge as `r → ∞` is integrable, and has
the limit as its integral over the plane. This turns the identity on discs into the energy of a
whole plane. In `Plane.Action` it gives the integrability and the integral of the energy density
(`TauCeti.SymplecticForm.integrable_and_integral_floerEnergyDensity_eq_endSign_mul_sub`), and
`Plane.CappedAction` uses it for integrals with values in `[0, ∞]`
(`TauCeti.lintegral_ofReal_eq_of_tendsto_setIntegral_closedBall`).

## Main results

* `TauCeti.Floer.PSSPlane.perturbationPullback_realChart_cylindricalEndLift_of_le`: a
  perturbation that is `H(t) dt` on the part `ε s ≥ T₀` of the end pulls back there along the end
  lift in real coordinates to `H(t) dt`. Its `ds` and `dt` components are
  `perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal_of_le` and
  `perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag_of_le`, in the same
  namespace. Its consequences for the Floer equation and the energy on the end are in
  `TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift`.
* `TauCeti.SmoothTwoForm.hamiltonianCurvature_pssPlaneEndComponent`: the curvature in end
  coordinates is `ε β'(ε s - 1) H(t)`.
* `TauCeti.SmoothTwoForm.hamiltonianCurvature_pssPlaneEndComponent_eq_zero`: it vanishes outside
  the collar `1 ≤ ε s ≤ 2`.
* `TauCeti.SmoothTwoForm.det_mul_hamiltonianCurvature_realChart`: the curvature on the plane, read
  along the end lift and multiplied by its Jacobian, is `ε β'(ε s - 1) H(t)`. Its pointwise
  consequences are in `TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Pointwise`.
* `TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le`: the
  integrated curvature of the perturbation along any map is at most a bound for the
  Hamiltonian.
* `TauCeti.SmoothTwoForm.abs_integral_hamiltonianCurvature_pssPlanePerturbation_le`: hence so is
  the absolute value of the integral of the curvature.
* `TauCeti.SmoothTwoForm.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_norm_lt` and
  `TauCeti.SmoothTwoForm.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt`: the
  curvature vanishes on the pole disc and beyond the collar.
* `TauCeti.SmoothTwoForm.setIntegral_hamiltonianCurvature_pssPlanePerturbation_closedBall`: for
  `R ≥ 2` the integral of the curvature over the disc `D_R` is its integral over the plane.
* `TauCeti.SmoothTwoForm.integrable_hamiltonianCurvature_pssPlanePerturbation`: along a continuous
  map the curvature is integrable over the plane.
* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_pssPlanePerturbation_closedBall`: the
  energy identity on the discs of the plane, for a manifold target.
* `SmoothTwoForm.IsNondegenerate.integral_hamiltonianCurvature_pssPlanePerturbation_closedBall_le`:
  for a solution of the Floer equation on the disc, the area plus the Hamiltonian boundary term
  bounds the integrated curvature.
* `TauCeti.SymplecticForm.integral_floerEnergyDensity_pssPlanePerturbation_closedBall`: the energy
  identity for a symplectic vector space target.
* `TauCeti.SymplecticForm.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt`,
  `TauCeti.SymplecticForm.setIntegral_hamiltonianCurvature_pssPlanePerturbation_closedBall` and
  `TauCeti.SymplecticForm.abs_integral_hamiltonianCurvature_pssPlanePerturbation_le`: the
  vector-space cases of the curvature results.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  curvature of Hamiltonian perturbations and the resulting energy bounds.
-/

public section

open Set Real Function MeasureTheory Filter Manifold
open TauCeti.Complex (realChart realChart_apply contDiff_realChart)
open scoped Topology

namespace TauCeti

namespace Floer.PSSPlane

/-! ### The end lift in real coordinates -/

/-- The pullback of the perturbation along the end lift in real coordinates, evaluated on a
tangent vector `v`, is its component `TauCeti.Floer.PSSPlane.endComponent` along `v` in the end
coordinates. -/
theorem perturbationPullback_realChart_cylindricalEndLift {X : Type*} (p : PSSPlane)
    (H : ℝ → X → ℝ) (v : ℝ × ℝ) :
    perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v =
      p.endComponent H (Complex.equivRealProdCLM.symm v) := by
  funext z x
  have hz : Complex.equivRealProdCLM.symm z = ⟨z.1, z.2⟩ := Complex.ext (by simp) (by simp)
  rw [perturbationPullback_realChart _
    (p.hasDerivAt_cylindricalEndLift _).differentiableAt.hasDerivAt, endComponent_def, hz]

/-- The pullback of the perturbation along the end lift in real coordinates has vanishing `ds`
component. -/
theorem perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal {X : Type*}
    (p : PSSPlane) (H : ℝ → X → ℝ) :
    perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineReal =
      fun _ _ ↦ 0 := by
  rw [perturbationPullback_realChart_cylindricalEndLift, equivRealProdCLM_symm_stdComplexLineReal,
    endComponent_one]

/-- The pullback of the perturbation along the end lift in real coordinates has `dt` component
`β(ε s - 1) H(t)`. -/
theorem perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag {X : Type*}
    (p : PSSPlane) {H : ℝ → X → ℝ} (hH : Periodic H 1) :
    perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineImag =
      fun z x ↦ smoothTransition (p.endSign * z.1 - 1) * H z.2 x := by
  rw [perturbationPullback_realChart_cylindricalEndLift, equivRealProdCLM_symm_stdComplexLineImag,
    endComponent_I hH]

/-- **A perturbation that is `H(t) dt` far out on the end, in real coordinates.** Let `K` be
`H(t) dt` on the part `ε s ≥ T₀` of the end, for a period-one `H`. At a point `ζ = (s, t)` with
`ε s ≥ T₀`, the pullback of `K` along the end lift in real coordinates sends a tangent vector
`v = (σ, τ)` of the cylinder to `τ H(t)`. -/
theorem perturbationPullback_realChart_cylindricalEndLift_of_le {X : Type*} (p : PSSPlane)
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1) (v : ℝ × ℝ) (x : X) :
    perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ζ x =
      v.2 * H ζ.2 x := by
  rw [perturbationPullback_realChart _ (p.hasDerivAt_cylindricalEndLift _),
    hKH _ x (p.cylindricalEndLift_ne_zero _) (by simpa using hζ), smul_apply,
    ← deriv_cylindricalEndLift, endAngularForm_cylindricalEndLift,
    congrFun (p.apply_im_endCoord_cylindricalEndLift hH _) x]
  simp [mul_comm]

/-- On the part `ε s ≥ T₀` of the end, where `K = H(t) dt`, the pullback of `K` along the end lift
in real coordinates has vanishing `ds` component. -/
theorem perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal_of_le {X : Type*}
    (p : PSSPlane) {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1) :
    perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal ζ =
      fun _ ↦ 0 := by
  funext x
  rw [perturbationPullback_realChart _ (p.hasDerivAt_cylindricalEndLift _),
    hKH _ x (p.cylindricalEndLift_ne_zero _) (by simpa using hζ), smul_apply,
    ← deriv_cylindricalEndLift, endAngularForm_cylindricalEndLift]
  simp

/-- On the part `ε s ≥ T₀` of the end, where `K = H(t) dt`, the pullback of `K` along the end lift
in real coordinates has `dt` component `H(t)`. -/
theorem perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag_of_le {X : Type*}
    (p : PSSPlane) {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1) :
    perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag ζ =
      H ζ.2 := by
  funext x
  rw [p.perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH hζ]
  simp [stdComplexLineImag_eq]

/-- The end lift preserves orientation in real coordinates: its Jacobian determinant is
positive. -/
theorem det_fderiv_realChart_cylindricalEndLift_pos (p : PSSPlane) (z : ℝ × ℝ) :
    0 < (fderiv ℝ (realChart p.cylindricalEndLift) z).det := by
  rw [TauCeti.Complex.det_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _)]
  simp [Complex.normSq_pos, Real.pi_ne_zero, p.cylindricalEndLift_ne_zero]

/-- **The Jacobian of the end lift.** In real coordinates, the Jacobian determinant of the end lift
`φ` at `ζ` is `4π² |φ(ζ)|²`. -/
theorem det_fderiv_realChart_cylindricalEndLift (p : PSSPlane) (ζ : ℝ × ℝ) :
    (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det =
      (2 * π * ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)‖) ^ 2 := by
  rw [TauCeti.Complex.det_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _),
    TauCeti.Complex.equivRealProdCLM_symm_realChart]
  simp [Complex.normSq_eq_norm_sq, abs_endSign, mul_pow]

/-- The end lift sends a point with longitudinal coordinate `s` to a point of norm
`exp (2π ε s)`. -/
theorem norm_symm_realChart_cylindricalEndLift (p : PSSPlane) (w : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift w)‖ =
      Real.exp (2 * π * (p.endSign * w.1)) := by
  rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply, norm_cylindricalEndLift,
    Complex.equivRealProdCLM_symm_apply_re]

/-- The end lift sends a point to the part `‖w‖ > exp (2πR)` of the plane exactly when its
longitudinal coordinate satisfies `ε s > R`. -/
theorem exp_lt_norm_symm_realChart_cylindricalEndLift_iff (p : PSSPlane) {R : ℝ} {w : ℝ × ℝ} :
    Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift w)‖ ↔
      R < p.endSign * w.1 := by
  rw [norm_symm_realChart_cylindricalEndLift, Real.exp_lt_exp]
  exact mul_lt_mul_iff_right₀ Real.two_pi_pos

/-- Outside the disc `‖w‖ ≤ exp (2πR)` with `R ≥ 2`, a point lies on the part `ε s > 2` of the
end. -/
theorem two_lt_endSign_mul_re_endCoord_of_notMem (p : PSSPlane) {R : ℝ} (hR : 2 ≤ R) {z : ℝ × ℝ}
    (hz : z ∉ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R))) :
    2 < p.endSign * (p.endCoord (Complex.equivRealProdCLM.symm z)).re := by
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have hlog := Real.log_lt_log (Real.exp_pos _) hz
  rw [Real.log_exp] at hlog
  rw [endSign_mul_re_endCoord, lt_div_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- **The end lift leaves every compact set.** Since `|ℓ(s, t)| = exp (2π s)` for the end lift `ℓ`
of the positive plane in real coordinates, for every compact subset `K` of the plane there is a
height beyond which `ℓ` misses `K`. -/
theorem exists_forall_le_fst_realChart_positive_cylindricalEndLift_notMem (K : Set (ℝ × ℝ))
    (hK : IsCompact K) :
    ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → realChart positive.cylindricalEndLift ζ ∉ K := by
  obtain ⟨M, hM⟩ := (hK.image Complex.equivRealProdCLM.symm.continuous).isBounded.exists_norm_le
  refine ⟨|M| + 1, fun ζ hζ hmem ↦ ?_⟩
  have hlt : Real.exp (2 * π * |M|) <
      ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ := by
    rw [norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  have hle := hM _ (mem_image_of_mem _ hmem)
  have hexp : |M| < Real.exp (2 * π * |M|) := by
    nlinarith [Real.add_one_le_exp (2 * π * |M|), abs_nonneg M, Real.two_le_pi]
  linarith [le_abs_self M]

/-- The point at angle `t` on the circle `s` of the end of the positive plane is the point at angle
`ε t` on the circle `ε s` of the end of `p`. -/
theorem realChart_positive_cylindricalEndLift_eq (p : PSSPlane) (s t : ℝ) :
    realChart positive.cylindricalEndLift (s, t) = Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * s) + ↑(p.endSign * t) * Complex.I)) := by
  cases p
  · simp [realChart_apply, Complex.equivRealProdCLM_symm_apply]
  · rw [cylindricalEndLift_negative_endSign_mul]
    simp [realChart_apply, Complex.equivRealProdCLM_symm_apply]

/-- **The end loops of `p`, read on the positive plane.** If the loops
`t ↦ f(φ_p(ε R + i t))` along the end of `p` converge uniformly to `g` as `R → ∞`, then the loops
`t ↦ f(ℓ(s, t))` in the coordinates `ℓ` of the end of the positive plane converge uniformly to
`t ↦ g(ε t)` as `s → ∞`. -/
theorem tendstoUniformly_comp_realChart_positive (p : PSSPlane) {X : Type*} [UniformSpace X]
    {f : ℝ × ℝ → X} {g : ℝ → X}
    (h : TendstoUniformly (fun R (t : ℝ) ↦ f (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) g atTop) :
    TendstoUniformly (fun s t ↦ f (realChart positive.cylindricalEndLift (s, t)))
      (fun t ↦ g (p.endSign * t)) atTop := by
  simpa only [comp_def, ← p.realChart_positive_cylindricalEndLift_eq] using
    h.comp fun t ↦ p.endSign * t

/-- The end lift of the negative plane at `(-s, -t)` is that of the positive plane at `(s, t)`. -/
theorem realChart_negative_cylindricalEndLift_neg (s t : ℝ) :
    realChart negative.cylindricalEndLift (-s, -t) =
      realChart positive.cylindricalEndLift (s, t) := by
  simp [realChart_apply, cylindricalEndLift_negative, ← map_neg]

/-- The end lift in real coordinates has period one in the angular coordinate. -/
@[simp]
theorem realChart_cylindricalEndLift_add_one (p : PSSPlane) (s t : ℝ) :
    realChart p.cylindricalEndLift (s, t + 1) = realChart p.cylindricalEndLift (s, t) := by
  rw [realChart_apply, realChart_apply, Complex.equivRealProdCLM_symm_apply,
    Complex.equivRealProdCLM_symm_apply]
  exact congrArg _ (p.periodic_cylindricalEndLift s t)

/-- The loops of a map composed with the end lift in real coordinates have period one. -/
theorem periodic_comp_realChart_cylindricalEndLift {X : Type*} (p : PSSPlane) (u : ℝ × ℝ → X)
    (s : ℝ) : Periodic (fun t ↦ (u ∘ realChart p.cylindricalEndLift) (s, t)) 1 := fun t ↦ by
  simp only [comp_apply, realChart_cylindricalEndLift_add_one]

/-- **The end coordinates of a point of the end.** A point `w` of the plane with
`|w| > exp (2π T)` is the image under the end lift of a point `ζ` with `ε s > T` and angular
coordinate `t ∈ [0, 1)`. -/
theorem exists_realChart_cylindricalEndLift_eq (p : PSSPlane) {T : ℝ} {z : ℝ × ℝ}
    (hz : Real.exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖) :
    ∃ ζ : ℝ × ℝ, T < p.endSign * ζ.1 ∧ ζ.2 ∈ Ico (0 : ℝ) 1 ∧
      realChart p.cylindricalEndLift ζ = z := by
  have hne : Complex.equivRealProdCLM.symm z ≠ 0 :=
    norm_pos_iff.1 ((Real.exp_pos _).trans hz)
  set c := p.endCoord (Complex.equivRealProdCLM.symm z)
  have hc : realChart p.cylindricalEndLift (c.re, c.im) = z := by
    rw [← Complex.equivRealProdCLM_apply, TauCeti.Complex.realChart_equivRealProdCLM,
      p.cylindricalEndLift_endCoord hne, ContinuousLinearEquiv.apply_symm_apply]
  have hper : Periodic (fun t ↦ realChart p.cylindricalEndLift (c.re, t)) 1 :=
    fun t ↦ p.realChart_cylindricalEndLift_add_one c.re t
  have h := hper.sub_int_mul_eq (x := c.im) ⌊c.im⌋
  rw [mul_one] at h
  have hζ : realChart p.cylindricalEndLift (c.re, Int.fract c.im) = z := h.trans hc
  refine ⟨(c.re, Int.fract c.im), ?_, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hζ⟩
  rw [← hζ] at hz
  exact p.exp_lt_norm_symm_realChart_cylindricalEndLift_iff.1 hz

/-- The end lift maps the half-strip `ε s > R`, `0 ≤ t < 1` onto the part `‖w‖ > exp (2π R)` of
the plane. -/
theorem image_realChart_cylindricalEndLift_prod_Ico (p : PSSPlane) (R : ℝ) :
    realChart p.cylindricalEndLift '' ({s : ℝ | R < p.endSign * s} ×ˢ Ico 0 1) =
      {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖} := by
  ext z
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact p.exp_lt_norm_symm_realChart_cylindricalEndLift_iff.2 hζ.1
  · intro hz
    obtain ⟨ζ, hζ1, hζ2, hζz⟩ := p.exists_realChart_cylindricalEndLift_eq hz
    exact ⟨ζ, ⟨hζ1, hζ2⟩, hζz⟩

/-- The half-cylinder `s > a` of the positive plane lies in the part `‖w‖ > exp (2πa)` of the
plane. -/
theorem exp_lt_norm_realChart_positive {a : ℝ} {z : ℝ × ℝ} (hz : a < z.1) :
    Real.exp (2 * π * a) <
      ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift z)‖ :=
  positive.exp_lt_norm_symm_realChart_cylindricalEndLift_iff.2 (by simpa using hz)

/-- The end lift in real coordinates is injective on every strip `t₀ ≤ t < t₀ + 1` of angular
width one. -/
theorem injOn_realChart_cylindricalEndLift (p : PSSPlane) (t₀ : ℝ) :
    InjOn (realChart p.cylindricalEndLift) (univ ×ˢ Ico t₀ (t₀ + 1)) :=
  TauCeti.Complex.injOn_realChart <| (p.injOn_cylindricalEndLift t₀).mono <| by
    rintro _ ⟨q, hq, rfl⟩
    simpa using hq.2

/-- The end lift in real coordinates is an open map: it is the exponential map after a nonzero
rescaling. -/
theorem isOpenMap_realChart_cylindricalEndLift (p : PSSPlane) :
    IsOpenMap (realChart p.cylindricalEndLift) := by
  have hc : ((2 * π * p.endSign : ℝ) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, p.endSign_ne_zero]
  convert (Complex.equivRealProdCLM.toHomeomorph.isOpenMap.comp (Complex.isOpenMap_exp.comp
    (Homeomorph.mulLeft₀ _ hc).isOpenMap)).comp
      Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap using 1
  funext z
  simp [TauCeti.Complex.realChart_apply, cylindricalEndLift_def]

/-- **The end lift recovers a point from its end coordinates.** At a point `w ≠ 0` of the plane,
the end lift of the positive plane sends the end coordinates `(log ‖w‖ / 2π, arg w / 2π)` of `w`
back to `w`. -/
theorem realChart_positive_endCoord {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    realChart positive.cylindricalEndLift
        ((positive.endCoord (Complex.equivRealProdCLM.symm z)).re,
          (positive.endCoord (Complex.equivRealProdCLM.symm z)).im) = z := by
  rw [← Complex.equivRealProdCLM_apply, TauCeti.Complex.realChart_equivRealProdCLM,
    positive.cylindricalEndLift_endCoord hz, ContinuousLinearEquiv.apply_symm_apply]

/-- **The end coordinates of a point of the end.** The image of `(s, t)` under the end lift of the
positive plane has height `s` and angular coordinate `t` up to an integer. -/
theorem exists_endCoord_realChart_positive (s t : ℝ) :
    ∃ k : ℤ,
      (positive.endCoord (Complex.equivRealProdCLM.symm
          (realChart positive.cylindricalEndLift (s, t)))).re = s ∧
        (positive.endCoord (Complex.equivRealProdCLM.symm
          (realChart positive.cylindricalEndLift (s, t)))).im = t + k := by
  obtain ⟨k, hk⟩ :=
    positive.exists_endCoord_cylindricalEndLift (Complex.equivRealProdCLM.symm (s, t))
  refine ⟨k, ?_, ?_⟩ <;> rw [TauCeti.Complex.equivRealProdCLM_symm_realChart, hk] <;>
    simp [Complex.equivRealProdCLM_symm_apply]

/-- The image of `ζ` under the end lift of a PSS plane has height `ζ.1`. -/
theorem re_endCoord_realChart_cylindricalEndLift (p : PSSPlane) (ζ : ℝ × ℝ) :
    (p.endCoord (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ))).re = ζ.1 := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart, re_endCoord_cylindricalEndLift]
  simp [Complex.equivRealProdCLM_symm_apply]

/-- The end lift of the positive plane has period one in the angular coordinate. -/
theorem realChart_positive_add_one (s t : ℝ) :
    realChart positive.cylindricalEndLift (s, t + 1) =
      realChart positive.cylindricalEndLift (s, t) := by
  simp only [realChart_apply, Complex.equivRealProdCLM_symm_apply]
  exact congrArg _ (positive.periodic_cylindricalEndLift s t)

/-- **Change of variables on part of the end of a PSS plane.** If `g` is the pullback of a density
`f` under the end lift `ψ` of a PSS plane, `g = det (dψ) · f ∘ ψ` on a measurable set `S` of points
with angular coordinate in `[t₀, t₀ + 1)`, then the integral of `g` over `S` is the integral of `f`
over `ψ(S)`: `ψ` is injective on the strip `t₀ ≤ t < t₀ + 1` and preserves orientation. -/
theorem setLIntegral_ofReal_comp_realChart_cylindricalEndLift_eq (p : PSSPlane) {t₀ : ℝ}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hSt : ∀ ζ ∈ S, ζ.2 ∈ Ico t₀ (t₀ + 1))
    {f g : ℝ × ℝ → ℝ}
    (hfg : ∀ ζ ∈ S, g ζ = (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
        f (realChart p.cylindricalEndLift ζ)) :
    ∫⁻ ζ in S, ENNReal.ofReal (g ζ) =
      ∫⁻ z in realChart p.cylindricalEndLift '' S, ENNReal.ofReal (f z) :=
  (lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul hS
    ((p.injOn_realChart_cylindricalEndLift t₀).mono fun ζ hζ ↦
      by simpa only [mem_prod, mem_univ, true_and] using hSt ζ hζ)
    (fun ζ _ ↦ (contDiff_realChart p.contDiff_cylindricalEndLift).differentiable one_ne_zero ζ)
    fun ζ hζ ↦ by
      rw [hfg ζ hζ, abs_of_pos (p.det_fderiv_realChart_cylindricalEndLift_pos ζ)]).symm

/-- **Change of variables on the end of a PSS plane.** If `g` is the pullback of a density `f`
under the end lift `ψ` of a PSS plane, `g = det (dψ) · f ∘ ψ` on a band `P × [0, 1)` over a
measurable set `P` of longitudinal coordinates, then the integral of `g` over `P × [0, 1]` is at
most the integral of `f` over any set `U` containing the image of `P × [0, 1]`. -/
theorem setLIntegral_ofReal_comp_realChart_cylindricalEndLift_le (p : PSSPlane) {P : Set ℝ}
    (hP : MeasurableSet P) {U : Set (ℝ × ℝ)}
    (hU : ∀ ζ ∈ P ×ˢ Icc 0 1, realChart p.cylindricalEndLift ζ ∈ U) {f g : ℝ × ℝ → ℝ}
    (hfg : ∀ ζ ∈ P ×ˢ Ico (0 : ℝ) 1, g ζ = (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
        f (realChart p.cylindricalEndLift ζ)) :
    ∫⁻ ζ in P ×ˢ Icc 0 1, ENNReal.ofReal (g ζ) ≤ ∫⁻ z in U, ENNReal.ofReal (f z) := by
  -- The closed band differs from the half-open one by a null set.
  have hae : (P ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] P ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq EventuallyEqSet.rfl Ico_ae_eq_Icc.symm
  rw [setLIntegral_congr hae, p.setLIntegral_ofReal_comp_realChart_cylindricalEndLift_eq
    (t₀ := 0) (hP.prod measurableSet_Ico) (fun ζ hζ ↦ by simpa using hζ.2) hfg]
  refine lintegral_mono_set ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  exact hU ζ ⟨hζ.1, Ico_subset_Icc_self hζ.2⟩

/-- The band `R ≤ ε s ≤ N` of the end, in the longitudinal coordinate `s`, is a closed interval
`[a, b]` whose endpoints lie on the two boundary slices. -/
theorem exists_Icc_eq_preimage_endSign_mul (p : PSSPlane) {R N : ℝ} (h : R ≤ N) :
    ∃ a b : ℝ, a ≤ b ∧ (∀ s, s ∈ Icc a b ↔ p.endSign * s ∈ Icc R N) ∧
      (p.endSign * a = R ∨ p.endSign * a = N) ∧ (p.endSign * b = R ∨ p.endSign * b = N) := by
  cases p
  · exact ⟨R, N, h, fun s ↦ by simp, by simp, by simp⟩
  · refine ⟨-N, -R, by linarith, fun s ↦ ?_, by simp, by simp⟩
    simp only [endSign_negative, neg_mul, one_mul, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **Sections of compact support vanish far out on the end.** For a section `ξ` of compact
support on a PSS plane there is `N` such that, in end coordinates, `ξ` vanishes near every point
with `ε s > N`. -/
theorem exists_eventuallyEq_zero_comp_realChart_cylindricalEndLift {X : Type*} [Zero X]
    (p : PSSPlane) {ξ : ℝ × ℝ → X} (hξc : HasCompactSupport ξ) :
    ∃ N : ℝ, ∀ ζ : ℝ × ℝ, N < p.endSign * ζ.1 →
      ξ ∘ realChart p.cylindricalEndLift =ᶠ[𝓝 ζ] 0 := by
  obtain ⟨M, hM⟩ := hξc.isCompact.exists_bound_of_continuousOn
    Complex.equivRealProdCLM.symm.continuous.continuousOn
  refine ⟨max M 0, fun ζ hζ ↦ ?_⟩
  filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hζ]
    with ζ' (hζ' : max M 0 < p.endSign * ζ'.1)
  rw [Function.comp_apply, Pi.zero_apply]
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have h₁ := hM _ hmem
  rw [norm_symm_realChart_cylindricalEndLift] at h₁
  -- Otherwise `M ≥ exp (2π ε s) ≥ 1 + 2π ε s > ε s > M`.
  have hpos : 0 < p.endSign * ζ'.1 := (le_max_right M 0).trans_lt hζ'
  linarith [Real.add_one_le_exp (2 * π * (p.endSign * ζ'.1)), le_max_left M 0,
    mul_le_mul_of_nonneg_right Real.two_le_pi hpos.le]

/-- **Sections far out on the end, in end coordinates.** A section `ξ` with compact support in the
part `‖w‖ > exp (2π R)` of a PSS plane is, in end coordinates, supported in a band `[a, b] × ℝ` on
which `ε s ≥ R`: it vanishes on the two boundary slices and near every point off the band. -/
theorem exists_band_of_tsupport_subset {X : Type*} [Zero X] (p : PSSPlane) {R : ℝ}
    {ξ : ℝ × ℝ → X} (hξc : HasCompactSupport ξ)
    (hξR : tsupport ξ ⊆ {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖}) :
    ∃ a b : ℝ, a ≤ b ∧ (∀ s ∈ Icc a b, R ≤ p.endSign * s) ∧
      (∀ t, (ξ ∘ realChart p.cylindricalEndLift) (a, t) = 0) ∧
      (∀ t, (ξ ∘ realChart p.cylindricalEndLift) (b, t) = 0) ∧
      ∀ ζ : ℝ × ℝ, ζ.1 ∉ Icc a b → ξ ∘ realChart p.cylindricalEndLift =ᶠ[𝓝 ζ] 0 := by
  set φ := realChart p.cylindricalEndLift
  obtain ⟨N₀, hN₀⟩ := p.exists_eventuallyEq_zero_comp_realChart_cylindricalEndLift hξc
  set N := max (N₀ + 1) R
  -- In end coordinates, `ξ ∘ φ` vanishes outside the open band `R < ε s < N`.
  have hvan (ζ : ℝ × ℝ) (hζ : ¬ (R < p.endSign * ζ.1 ∧ p.endSign * ζ.1 < N)) :
      (ξ ∘ φ) ζ = 0 := by
    by_contra h
    have hs : φ ζ ∈ tsupport ξ := subset_tsupport _ h
    refine hζ ⟨p.exp_lt_norm_symm_realChart_cylindricalEndLift_iff.1 (hξR hs),
      lt_of_not_ge fun h₃ ↦ h (hN₀ ζ ?_).eq_of_nhds⟩
    linarith [le_max_left (N₀ + 1) R]
  obtain ⟨a, b, hab, hband, ha, hb⟩ := exists_Icc_eq_preimage_endSign_mul p (le_max_right _ R)
  have hendpt {s : ℝ} (hs : p.endSign * s = R ∨ p.endSign * s = N) (t : ℝ) :
      (ξ ∘ φ) (s, t) = 0 :=
    hvan _ fun h ↦ by rcases hs with hs | hs <;> simp only [hs] at h <;> linarith [h.1, h.2]
  refine ⟨a, b, hab, fun s hs ↦ ((hband s).1 hs).1, hendpt ha, hendpt hb, fun ζ hζ ↦ ?_⟩
  filter_upwards [(isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds hζ] with ζ' hζ'
  exact hvan ζ' fun h ↦ hζ' ((hband _).2 ⟨h.1.le, h.2.le⟩)

/-- A function with compact support in the part `‖w‖ > exp (2π R)` of the positive PSS plane
vanishes in end coordinates outside a band `(R, b) × ℝ`. -/
theorem exists_forall_notMem_Ioo_realChart_cylindricalEndLift_eq_zero
    {F : Type*} [Zero F] {f : ℝ × ℝ → F} (hf : HasCompactSupport f) {R : ℝ}
    (hfR : tsupport f ⊆ {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖}) :
    ∃ b, ∀ s t, s ∉ Ioo R b → f (realChart positive.cylindricalEndLift (s, t)) = 0 := by
  obtain ⟨_, b, -, -, -, hb, hout⟩ := positive.exists_band_of_tsupport_subset hf hfR
  refine ⟨b, fun s t hs ↦ ?_⟩
  rcases le_or_gt s R with h | h
  · refine image_eq_zero_of_notMem_tsupport fun h' ↦ (not_lt.2 h) ?_
    have h'' := hfR h'
    rwa [mem_ofPred_eq, positive.exp_lt_norm_symm_realChart_cylindricalEndLift_iff,
      endSign_positive, one_mul] at h''
  · rcases (not_lt.1 fun h' ↦ hs ⟨h, h'⟩).eq_or_lt with rfl | hbs
    · exact hb t
    · exact (hout (s, t) fun h' ↦ hbs.not_ge h'.2).eq_of_nhds

/-- **Data cylindrical on the end, read at a point of the plane.** If from `ε s > r` on a family `f`
on a PSS plane, read in end coordinates, is a family `g(t)` of the angular coordinate, then at every
point `w` of the part `‖w‖ > exp (2π r)` of the plane, `f w` is `g` at the angular coordinate of
`w`. -/
theorem apply_eq_of_forall_realChart_cylindricalEndLift_eq {α : Type*} (p : PSSPlane)
    {f : ℝ × ℝ → α} {g : ℝ → α} {r : ℝ}
    (h : ∀ ζ : ℝ × ℝ, r < p.endSign * ζ.1 → f (realChart p.cylindricalEndLift ζ) = g ζ.2)
    {z : ℝ × ℝ} (hz : Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖) :
    f z = g (p.endCoord (Complex.equivRealProdCLM.symm z)).im := by
  -- `z` is the image under the end lift of its end coordinates.
  have hφ : realChart p.cylindricalEndLift
      (Complex.equivRealProdCLM (p.endCoord (Complex.equivRealProdCLM.symm z))) = z := by
    rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
      p.cylindricalEndLift_endCoord (norm_pos_iff.1 ((Real.exp_pos _).trans hz)),
      ContinuousLinearEquiv.apply_symm_apply]
  have hf := h _ (p.exp_lt_norm_symm_realChart_cylindricalEndLift_iff.1 (by rwa [hφ]))
  rwa [hφ, Complex.equivRealProdCLM_apply] at hf

/-- **Structures cylindrical on the end are smooth there.** If from `ε s > r` on the structures
of a PSS plane read in end coordinates are a `Cⁿ` family `J_e(t)`, then `J` is `Cⁿ` jointly in the
domain point and the target point on the part `‖w‖ > exp (2π r)` of the plane. -/
theorem contDiffAt_of_comp_realChart_cylindricalEndLift_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (p : PSSPlane) {n : WithTop ℕ∞}
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ n fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < p.endSign * ζ.1 → J (realChart p.cylindricalEndLift ζ) = Je ζ.2)
    {z : ℝ × ℝ} (hz : Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖) (y : V) :
    ContDiffAt ℝ n (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
      (z, y) := by
  -- `J_e` has period one, as the end lift has.
  have hJe1 : Periodic Je 1 :=
    periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one p (p.endSign * (r + 1)))
      fun t ↦ hJeq _ (by simp [← mul_assoc])
  have hper : Periodic (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) 1 := fun t ↦ by
    simp only [hJe1 t]
  have h := p.contMDiffAt_comp_im_endCoord hper
    (contMDiff_prod_modelWithCornersSelf_iff.2 hJe.contMDiff)
    (norm_pos_iff.1 ((Real.exp_pos _).trans hz)) y
  refine ((contMDiffAt_prod_modelWithCornersSelf_iff.1 h).contDiffAt.comp (z, y)
    ((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contDiffAt).congr_of_eventuallyEq ?_
  -- On the part `‖w‖ > exp (2π r)`, `J w` is `J_e` at the angular coordinate of `w`.
  have hΩ : IsOpen {w : ℝ × ℝ | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm w‖} :=
    isOpen_lt continuous_const (by fun_prop)
  filter_upwards [(hΩ.preimage continuous_fst).mem_nhds hz] with q hq
  rw [mem_preimage, mem_ofPred_eq] at hq
  simp [p.apply_eq_of_forall_realChart_cylindricalEndLift_eq hJeq hq]

/-- Where the structures `J` on the plane are, beyond the height `r` of the end lift, the family
`J_e(t)` of the end, `J_e` is as regular as `J`. -/
theorem contDiff_uncurry_endStructure_of_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ} {n : WithTop ℕ∞}
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ n (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)) :
    ContDiff ℝ n (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) :=
  contDiff_uncurry_of_comp_eq (U := univ) hJ.contDiffOn
    ((contDiff_realChart positive.contDiff_cylindricalEndLift).comp
      (contDiff_const.prodMk contDiff_id)) (fun _ ↦ trivial)
    fun t ↦ congrArg (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap)
      (hJeq (r + 1, t) (lt_add_one r))

/-- **The energy density of a lift on a band of the end is integrable.** If, in end coordinates,
the lift of a `C¹` section `ξ` vanishes near every point `(s, t)` with `s ∈ P` and `s ∉ [a, b]`,
then the `W^{1,2}` energy density of the lift is integrable over `P × [0, 1]`. -/
theorem integrableOn_comp_realChart_cylindricalEndLift {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (p : PSSPlane) {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) {P : Set ℝ}
    (hP : MeasurableSet P) {a b : ℝ}
    (hout : ∀ ζ : ℝ × ℝ, ζ.1 ∈ P → ζ.1 ∉ Icc a b →
      ξ ∘ realChart p.cylindricalEndLift =ᶠ[𝓝 ζ] 0) :
    IntegrableOn (fun ζ ↦
      ‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
        ‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
        ‖(ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2) (P ×ˢ Icc (0 : ℝ) 1) := by
  set φ := realChart p.cylindricalEndLift
  have hφ : ContDiff ℝ 1 φ := contDiff_realChart p.contDiff_cylindricalEndLift
  have hξφ : ContDiff ℝ 1 (ξ ∘ φ) := hξ.comp hφ
  have := hξφ.continuous_fderiv one_ne_zero
  have hg : Continuous fun ζ ↦ ‖fderiv ℝ (ξ ∘ φ) ζ stdComplexLineReal‖ ^ 2 +
      ‖fderiv ℝ (ξ ∘ φ) ζ stdComplexLineImag‖ ^ 2 + ‖(ξ ∘ φ) ζ‖ ^ 2 := by fun_prop
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc a b ×ˢ Icc 0 1)
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (hP.prod measurableSet_Icc) fun ζ hζ ↦ ?_
  have hev : ξ ∘ φ =ᶠ[𝓝 ζ] 0 := hout ζ hζ.1.1 fun h ↦ hζ.2 ⟨h, hζ.1.2⟩
  simp [hev.fderiv_eq, show ξ (φ ζ) = 0 from hev.eq_of_nhds]

/-- **Changing variables along the end lift.** For a nonnegative integrable function `g` on the
plane, the integral of `det (dφ) · g ∘ φ` over a band `[a, b] × [0, 1]` of the cylinder is at most
the integral of `g`: the end lift `φ` is injective on a strip of angular width one. -/
theorem setIntegral_det_mul_comp_realChart_cylindricalEndLift_le_integral (p : PSSPlane)
    {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z) (hgi : Integrable g) (a b : ℝ) :
    ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
        g (realChart p.cylindricalEndLift ζ) ≤ ∫ z, g z := by
  have hs : MeasurableSet (Ioo a b ×ˢ Ioo (0 : ℝ) 1) := measurableSet_Ioo.prod measurableSet_Ioo
  have hinj : InjOn (realChart p.cylindricalEndLift) (Ioo a b ×ˢ Ioo (0 : ℝ) 1) :=
    (p.injOn_realChart_cylindricalEndLift 0).mono
      (prod_mono (subset_univ _) (by rw [zero_add]; exact Ioo_subset_Ico_self))
  calc _ = ∫ ζ in Ioo a b ×ˢ Ioo (0 : ℝ) 1, (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
        g (realChart p.cylindricalEndLift ζ) := by
        refine setIntegral_congr_set ?_
        rw [Measure.volume_eq_prod]
        exact (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc).symm
    _ ≤ _ := setIntegral_det_mul_comp_le_integral hs hinj
        (fun ζ _ ↦ (contDiff_realChart (n := 1) p.contDiff_cylindricalEndLift).differentiable
          one_ne_zero ζ) (fun ζ _ ↦ (p.det_fderiv_realChart_cylindricalEndLift_pos ζ).le) hg hgi

/-- **Integrability along the end lift.** For an integrable function `g` on the plane,
`det (dφ) · g ∘ φ` is integrable on every band `S × [0, 1]` of the cylinder: the end lift `φ` maps
`S × [0, 1)` injectively into the plane, and the line `t = 1` is a null set. -/
theorem integrableOn_det_mul_comp_realChart_cylindricalEndLift (p : PSSPlane) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g) {S : Set ℝ} (hS : MeasurableSet S) :
    IntegrableOn (fun ζ ↦ (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
      g (realChart p.cylindricalEndLift ζ)) (S ×ˢ Icc 0 1) := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hφ : ContDiff ℝ 1 (realChart p.cylindricalEndLift) :=
    contDiff_realChart p.contDiff_cylindricalEndLift
  have hS' : MeasurableSet (S ×ˢ Ico (0 : ℝ) 1) := hS.prod measurableSet_Ico
  have hinj : InjOn (realChart p.cylindricalEndLift) (S ×ˢ Ico (0 : ℝ) 1) :=
    (p.injOn_realChart_cylindricalEndLift 0).mono
      (prod_mono (subset_univ _) (by rw [zero_add]))
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS'
    (fun ζ _ ↦ ((hφ.differentiable one_ne_zero) ζ).hasFDerivAt.hasFDerivWithinAt) hinj g).1
    hg.integrableOn
  refine (h.congr_fun (fun ζ _ ↦ by
    simp only [smul_eq_mul, abs_of_pos (p.det_fderiv_realChart_cylindricalEndLift_pos ζ)])
    hS').congr_set_ae ?_
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq (Eventually.of_forall fun _ ↦ Iff.rfl) Ico_ae_eq_Icc.symm

/-- **The end lift covers the punctured plane.** A continuous function on the plane that vanishes
along the end lift of a PSS plane vanishes: the end lift covers every point but the pole, and the
pole is in the closure of its complement. -/
theorem eq_zero_of_forall_apply_realChart_cylindricalEndLift_eq_zero (p : PSSPlane) {E : Type*}
    [TopologicalSpace E] [T2Space E] [Zero E] {f : ℝ × ℝ → E} (hf : Continuous f)
    (h : ∀ ζ, f (realChart p.cylindricalEndLift ζ) = 0) : f = 0 := by
  refine Continuous.ext_on (dense_compl_singleton 0) hf continuous_const fun z hz ↦ ?_
  have hw : Complex.equivRealProdCLM.symm z ≠ 0 := by
    simpa using hz
  have hz' : realChart p.cylindricalEndLift
      (Complex.equivRealProdCLM (p.endCoord (Complex.equivRealProdCLM.symm z))) = z := by
    rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply, p.cylindricalEndLift_endCoord hw,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [← hz']
  exact h _

end Floer.PSSPlane

namespace SmoothTwoForm

open Floer Floer.PSSPlane

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {p : PSSPlane} {H : ℝ → M → ℝ}

/-- **The curvature in end coordinates.** In the end coordinates `(s, t)` of a PSS plane, the
curvature of the perturbation `β(ε s - 1) H(t) dt` is `ε β'(ε s - 1) H(t)`. -/
theorem hamiltonianCurvature_pssPlaneEndComponent (ω : SmoothTwoForm I M) (hH : Periodic H 1)
    (z : ℝ × ℝ) {x : M} (hHx : DifferentiableAt ℝ (fun t ↦ H t x) z.2) :
    ω.hamiltonianCurvature (p.endComponent H 1) (p.endComponent H Complex.I) z x =
      p.endSign * deriv smoothTransition (p.endSign * z.1 - 1) * H z.2 x := by
  have hβ : HasDerivAt (fun s ↦ smoothTransition (p.endSign * s - 1))
      (deriv smoothTransition (p.endSign * z.1 - 1) * p.endSign) z.1 :=
    (((hasDerivAt_id z.1).const_mul p.endSign).sub_const 1).smoothTransition.congr_deriv
      (by simp)
  have h := ω.hamiltonianCurvature_continuation hβ.differentiableAt hHx
  beta_reduce at h
  rw [endComponent_one, endComponent_I hH, h, hβ.deriv]
  ring

/-- **The curvature is supported in the collar.** On the parts `ε s < 1` and `ε s > 2` of the end
of a PSS plane, the curvature of the perturbation in end coordinates vanishes. -/
theorem hamiltonianCurvature_pssPlaneEndComponent_eq_zero (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) {z : ℝ × ℝ} (hz : p.endSign * z.1 < 1 ∨ 2 < p.endSign * z.1) (x : M) :
    ω.hamiltonianCurvature (p.endComponent H 1) (p.endComponent H Complex.I) z x = 0 := by
  -- Near `z`, the cutoff `β(ε s - 1)` is constant, equal to `0` or to `1`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ᶠ w in 𝓝 z, smoothTransition (p.endSign * w.1 - 1) = c := by
    have hcont : Continuous fun w : ℝ × ℝ ↦ p.endSign * w.1 :=
      continuous_const.mul continuous_fst
    rcases hz with h | h
    · exact ⟨0, eventually_of_mem (hcont.isOpen_preimage _ isOpen_Iio |>.mem_nhds h) fun w hw ↦
        smoothTransition.zero_of_nonpos (by simp only [mem_preimage, mem_Iio] at hw; linarith)⟩
    · exact ⟨1, eventually_of_mem (hcont.isOpen_preimage _ isOpen_Ioi |>.mem_nhds h) fun w hw ↦
        smoothTransition.one_of_one_le (by simp only [mem_preimage, mem_Ioi] at hw; linarith)⟩
  have ht : p.endComponent H Complex.I =ᶠ[𝓝 z] fun w ↦ (fun t x ↦ c * H t x) w.2 := by
    filter_upwards [hc] with w hw
    rw [endComponent_I hH]
    beta_reduce
    rw [hw]
  rw [endComponent_one, ω.hamiltonianCurvature_congr_of_eventuallyEq (EventuallyEq.refl _ _) ht]
  exact ω.hamiltonianCurvature_cylindrical (fun t x ↦ c * H t x) z x

/-! ### The integrated curvature over the plane -/

/-- The band `ε t ∈ (-1/2, 1/2]` of the cylinder, over one period of the angular coordinate. The
end lift maps it bijectively onto `ℂ ∖ {0}`. -/
private noncomputable def endStrip (p : PSSPlane) : Set (ℝ × ℝ) :=
  univ ×ˢ ((p.endSign * ·) ⁻¹' Ioc (-1 / 2) (1 / 2))

/-- The end lift is injective on the band `endStrip p`, whose angular coordinate ranges over one
period. -/
private theorem injOn_realChart (p : PSSPlane) :
    InjOn (realChart p.cylindricalEndLift) (endStrip p) := by
  intro a ha b hb hab
  rw [realChart_apply, realChart_apply] at hab
  refine Complex.equivRealProdCLM.symm.injective <|
    TauCeti.Complex.injOn_of_exists_eq_add_intCast_mul_I
      (s := Complex.equivRealProdCLM.symm '' endStrip p)
      (fun z _ ↦ p.exists_endCoord_cylindricalEndLift z) ?_ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      (Complex.equivRealProdCLM.injective hab)
  -- The angular coordinates `ε t` of the band lie in an interval of length one.
  rintro _ ⟨a, ⟨-, ha⟩, rfl⟩ _ ⟨b, ⟨-, hb⟩, rfl⟩
  simp only [mem_preimage, mem_Ioc] at ha hb
  simp only [Complex.equivRealProdCLM_symm_apply_im, mem_Ioo]
  cases p <;> simp only [endSign_positive, endSign_negative] at ha hb <;>
    exact ⟨by linarith, by linarith⟩

/-- Every point of the plane other than the pole is the image of a point of the band. -/
private theorem mem_image_realChart {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    z ∈ realChart p.cylindricalEndLift '' endStrip p := by
  have := Real.pi_pos
  refine ⟨Complex.equivRealProdCLM (p.endCoord (Complex.equivRealProdCLM.symm z)),
    ⟨mem_univ _, ?_⟩, ?_⟩
  · have h₁ := Complex.neg_pi_lt_arg (Complex.equivRealProdCLM.symm z)
    have h₂ := Complex.arg_le_pi (Complex.equivRealProdCLM.symm z)
    simp only [mem_preimage, Complex.equivRealProdCLM_apply, mem_Ioc, endSign_mul_im_endCoord]
    rw [lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith
  · rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply, p.cylindricalEndLift_endCoord hz,
      ContinuousLinearEquiv.apply_symm_apply]

/-- **The integrated curvature of the perturbation of a PSS plane.** Let `K` be the perturbation
of a PSS plane given by a period-one `C¹` Hamiltonian `H` on a manifold `M` with a two-form `ω`,
with `|H| ≤ B`, and write its components in the global coordinate `z = s + i t` of `ℂ` as
`K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`. Then for every map `u` into `M`, the integral of
`|R_K(z, u(z))|` over the plane is at most `B`. -/
theorem lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  set φ := realChart p.cylindricalEndLift
  set f : ℝ × ℝ → ENNReal := fun z ↦ ‖ω.hamiltonianCurvature
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)‖ₑ
  set N : Set (ℝ × ℝ) := {Complex.equivRealProdCLM 0}
  have hN : volume N = 0 := by
    rw [Measure.volume_eq_prod]
    exact (Set.toFinite N).measure_zero _
  have hT : MeasurableSet ((p.endSign * ·) ⁻¹' Ioc (-1 / 2 : ℝ) (1 / 2)) :=
    measurableSet_Ioc.preimage (measurable_const.mul measurable_id)
  have hmeas : MeasurableSet (endStrip p) := MeasurableSet.univ.prod hT
  have hψ : ∀ s, 0 ≤ deriv smoothTransition s := fun _ ↦ smoothTransition.monotone.deriv_nonneg
  -- Off the pole, every point is the image of a point of the band.
  have hcover : univ ⊆ φ '' endStrip p ∪ N := by
    intro z _
    by_cases h₀ : Complex.equivRealProdCLM.symm z = 0
    · exact Or.inr ((Complex.equivRealProdCLM.apply_symm_apply z).symm.trans (congrArg _ h₀))
    · exact Or.inl (mem_image_realChart h₀)
  calc ∫⁻ z, f z ≤ ∫⁻ z in φ '' endStrip p ∪ N, f z := by
        rw [← setLIntegral_univ]
        exact lintegral_mono_set hcover
    _ ≤ (∫⁻ z in φ '' endStrip p, f z) + ∫⁻ z in N, f z := lintegral_union_le _ _ _
    _ = ∫⁻ z in endStrip p, ‖ω.hamiltonianCurvature (p.endComponent H 1)
          (p.endComponent H Complex.I) z (u (φ z))‖ₑ := by
        -- The curvature is a two-form, and pulled back along the end lift it is the curvature in
        -- end coordinates.
        rw [setLIntegral_measure_zero _ _ hN, add_zero,
          ω.lintegral_enorm_hamiltonianCurvature_image hmeas (injOn_realChart p)
            (fun z _ ↦ (contDiff_realChart (n := 2) p.contDiff_cylindricalEndLift).contDiffAt)
            (fun z _ ↦ differentiableAt_perturbation_domain hH hHs _ _ 1)
            (fun z _ ↦ differentiableAt_perturbation_domain hH hHs _ _ Complex.I)
            (fun z _ ↦ mdifferentiableAt_perturbation_target hH hHs _ _ 1)
            (fun z _ ↦ mdifferentiableAt_perturbation_target hH hHs _ _ Complex.I),
          perturbationPullback_realChart_cylindricalEndLift,
          perturbationPullback_realChart_cylindricalEndLift,
          equivRealProdCLM_symm_stdComplexLineReal, equivRealProdCLM_symm_stdComplexLineImag]
    _ ≤ ∫⁻ z in endStrip p,
          ENNReal.ofReal (deriv smoothTransition (p.endSign * z.1 - 1)) * ENNReal.ofReal B := by
        refine setLIntegral_mono' hmeas fun z _ ↦ ?_
        -- In end coordinates the curvature is `ε β'(ε s - 1) H(t)`.
        have hHt : DifferentiableAt ℝ (fun t ↦ H t (u (φ z))) z.2 :=
          ((hHs.comp (f := fun t : ℝ ↦ (t, u (φ z))) (contMDiff_id.prodMk contMDiff_const)
            ).contDiff.differentiable one_ne_zero) z.2
        rw [ω.hamiltonianCurvature_pssPlaneEndComponent hH z hHt, Real.eNorm_eq_ofReal_abs]
        simpa [abs_mul, abs_of_nonneg (hψ _), ← ENNReal.ofReal_mul (hψ _)] using
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hB z.2 (u (φ z))) (hψ _))
    _ = ∫⁻ s, ENNReal.ofReal (deriv smoothTransition (p.endSign * s - 1)) *
          ENNReal.ofReal B := by
        have hm : Measurable fun z : ℝ × ℝ ↦
            ENNReal.ofReal (deriv smoothTransition (p.endSign * z.1 - 1)) * ENNReal.ofReal B :=
          (ENNReal.continuous_ofReal.comp
            (((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
              (by fun_prop))).measurable.mul_const _
        have hvol : volume ((p.endSign * ·) ⁻¹' Ioc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
          rw [Real.volume_preimage_mul_left p.endSign_ne_zero, Real.volume_Ioc, abs_inv,
            abs_endSign]
          norm_num
        rw [Measure.volume_eq_prod, endStrip, setLIntegral_prod _ hm.aemeasurable]
        simp only [setLIntegral_const, hvol, mul_one, Measure.restrict_univ]
    _ = ENNReal.ofReal B := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          smoothTransition.lintegral_ofReal_deriv_mul_sub 1 p.endSign_ne_zero, abs_endSign,
          inv_one, ENNReal.ofReal_one, one_mul]

/-- **The integrated curvature of the perturbation of a PSS plane is bounded.** For a period-one
`C¹` Hamiltonian `H` on a manifold with `|H| ≤ B` and every map `u` into it, the integral of
`R_K(z, u(z))` over the plane is at most `B` in absolute value. -/
theorem abs_integral_hamiltonianCurvature_pssPlanePerturbation_le (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) (u : ℝ × ℝ → M) :
    |∫ z, ω.hamiltonianCurvature
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ B := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (u 0))
  rw [← ENNReal.ofReal_le_ofReal_iff hB₀, ← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (ω.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le hH hHs hB u)

/-! ### The energy identity on the discs of the plane -/

/-- The band `ε t ∈ (-1/2, 1/2]` and the closed interval `[-1/2, 1/2]` differ by a null set. -/
private theorem preimage_endSign_mul_ae_eq (p : PSSPlane) :
    ((p.endSign * ·) ⁻¹' Ioc (-1 / 2 : ℝ) (1 / 2) : Set ℝ) =ᵐ[volume] Icc (-1 / 2 : ℝ) (1 / 2) := by
  cases p
  · simpa using (Ioc_ae_eq_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2))
  · have h : ((PSSPlane.negative.endSign * ·) ⁻¹' Ioc (-1 / 2 : ℝ) (1 / 2) : Set ℝ) =
        Ico (-1 / 2) (1 / 2) := by
      ext t
      simp only [endSign_negative, mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [h]
    exact Ico_ae_eq_Icc

/-- The part `1 ≤ ε s ≤ R` of the end, over one period `ε t ∈ (-1/2, 1/2]` of the angular
coordinate. -/
private noncomputable def endPiece (p : PSSPlane) (R : ℝ) : Set (ℝ × ℝ) :=
  ((p.endSign * ·) ⁻¹' Icc 1 R) ×ˢ ((p.endSign * ·) ⁻¹' Ioc (-1 / 2) (1 / 2))

/-- The part `1 ≤ ε s ≤ R` of the end is measurable. -/
private theorem measurableSet_endPiece (p : PSSPlane) (R : ℝ) : MeasurableSet (endPiece p R) :=
  (measurableSet_Icc.preimage (measurable_const.mul measurable_id)).prod
    (measurableSet_Ioc.preimage (measurable_const.mul measurable_id))

/-- The part `1 ≤ ε s ≤ R` of the end lies in the compact rectangle where `ε s ∈ [1, R]` and
`ε t ∈ [-1/2, 1/2]`. -/
private theorem endPiece_subset_isCompact (p : PSSPlane) (R : ℝ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ endPiece p R ⊆ K := by
  have hK (S : Set ℝ) (hS : IsCompact S) : IsCompact ((p.endSign * ·) ⁻¹' S) :=
    (Homeomorph.mulLeft₀ p.endSign p.endSign_ne_zero).isCompact_preimage.2 hS
  exact ⟨_, (hK _ isCompact_Icc).prod (hK _ isCompact_Icc),
    prod_mono subset_rfl (preimage_mono Ioc_subset_Icc_self)⟩

/-- The image of the part `1 ≤ ε s ≤ R` of the end lies in the disc `‖w‖ ≤ exp (2πR)`. -/
private theorem image_endPiece_subset_closedBall (p : PSSPlane) (R : ℝ) :
    realChart p.cylindricalEndLift '' endPiece p R ⊆
      Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)) := by
  rintro _ ⟨w, hw, rfl⟩
  have hw' : p.endSign * w.1 ≤ R := hw.1.2
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right,
    norm_symm_realChart_cylindricalEndLift]
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

/-- The points of the disc `‖w‖ ≤ exp (2πR)` off the image of the part `1 ≤ ε s ≤ R` of the end
lie in the open pole disc `‖w‖ < exp (2π)`. -/
private theorem norm_lt_of_mem_sdiff_image_endPiece {R : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)) \
      realChart p.cylindricalEndLift '' endPiece p R) :
    ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π) := by
  by_contra! h
  have h₀ : Complex.equivRealProdCLM.symm z ≠ 0 := fun h₀ ↦ by
    rw [h₀, norm_zero] at h
    exact (Real.exp_pos _).not_ge h
  obtain ⟨w, hw, rfl⟩ := mem_image_realChart (p := p) h₀
  have hD := hz.1
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right,
    norm_symm_realChart_cylindricalEndLift] at hD h
  rw [Real.exp_le_exp] at hD h
  exact hz.2 ⟨w, ⟨⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, hw.2⟩, rfl⟩

/-- The image of the part `1 ≤ ε s ≤ R` of the end is measurable. -/
private theorem measurableSet_image_endPiece (p : PSSPlane) (R : ℝ) :
    MeasurableSet (realChart p.cylindricalEndLift '' endPiece p R) :=
  measurable_image_of_fderivWithin (measurableSet_endPiece p R)
    (fun w _ ↦ ((contDiff_realChart (n := 1) p.contDiff_cylindricalEndLift).differentiable
      one_ne_zero w).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_realChart p).mono (prod_mono (subset_univ _) subset_rfl))

/-- By periodicity, the integral of `H(t)` along the circle `s = c` of the end may be taken over
`t ∈ [0, 1]` instead of `[-1/2, 1/2]`. -/
private theorem intervalIntegral_realChart {X : Type*} {H : ℝ → X → ℝ} (hH : Periodic H 1)
    (u : ℝ × ℝ → X) (c : ℝ) :
    ∫ t in (-1 / 2 : ℝ)..1 / 2, H t (u (realChart p.cylindricalEndLift (c, t))) =
      ∫ t in (0 : ℝ)..1, H t (u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑c + ↑t * Complex.I)))) := by
  have hper : Periodic (fun t : ℝ ↦ H t (u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑c + ↑t * Complex.I))))) 1 := fun t ↦ by
    simp only [p.periodic_cylindricalEndLift c t, hH t]
  simp only [realChart_apply, Complex.equivRealProdCLM_symm_apply]
  exact hper.intervalIntegral_neg_div_two_eq

/-- **The curvature of a PSS plane in end coordinates.** Let `K` be the perturbation of a PSS plane
given by a period-one `C¹` Hamiltonian `H` on a manifold with a two-form. At the point `φ(s, t)` of
the plane and the target point `x`, the curvature of `K` times the Jacobian of the end lift `φ` at
`(s, t)` is `ε β'(ε s - 1) H(t, x)`, for the sign `ε` of the end and the smooth transition `β`. -/
theorem det_mul_hamiltonianCurvature_realChart (ω : SmoothTwoForm I M) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (w : ℝ × ℝ) (x : M) :
    (fderiv ℝ (realChart p.cylindricalEndLift) w).det * ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (realChart p.cylindricalEndLift w) x =
      p.endSign * deriv smoothTransition (p.endSign * w.1 - 1) * H w.2 x := by
  have hHt : DifferentiableAt ℝ (fun t ↦ H t x) w.2 :=
    hHs.contMDiffAt.differentiableAt_slice_fst (t := w.2) (x := x) one_ne_zero
  rw [← ω.hamiltonianCurvature_perturbationPullback
      (contDiff_realChart (n := 2) p.contDiff_cylindricalEndLift).contDiffAt
      (differentiableAt_perturbation_domain hH hHs _ _ 1)
      (differentiableAt_perturbation_domain hH hHs _ _ Complex.I)
      (mdifferentiableAt_perturbation_target hH hHs _ _ 1)
      (mdifferentiableAt_perturbation_target hH hHs _ _ Complex.I),
    perturbationPullback_realChart_cylindricalEndLift,
    perturbationPullback_realChart_cylindricalEndLift,
    equivRealProdCLM_symm_stdComplexLineReal, equivRealProdCLM_symm_stdComplexLineImag,
    ω.hamiltonianCurvature_pssPlaneEndComponent hH w hHt]

/-- Over the image of the part `1 ≤ ε s ≤ R` of the end, the curvature along a continuous map is
integrable: in end coordinates, times the Jacobian, it is the continuous function
`ε β'(ε s - 1) H(t, u)`. -/
private theorem integrableOn_image_endPiece_hamiltonianCurvature (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    {u : ℝ × ℝ → M} (hu : Continuous u) (R : ℝ) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      (realChart p.cylindricalEndLift '' endPiece p R) := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hφ : ContDiff ℝ 1 (realChart p.cylindricalEndLift) :=
    contDiff_realChart p.contDiff_cylindricalEndLift
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_endPiece p R)
    (fun w _ ↦ (hφ.differentiable one_ne_zero w).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_realChart p).mono (prod_mono (subset_univ _) subset_rfl))]
  obtain ⟨K, hK, hPK⟩ := endPiece_subset_isCompact p R
  have hc : Continuous fun w : ℝ × ℝ ↦ p.endSign * deriv smoothTransition (p.endSign * w.1 - 1) *
      H w.2 (u (realChart p.cylindricalEndLift w)) :=
    (continuous_const.mul (((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
      (by fun_prop))).mul (hHs.continuous.comp (continuous_snd.prodMk (hu.comp hφ.continuous)))
  refine ((hc.continuousOn.integrableOn_compact hK).mono_set hPK).congr_fun (fun w _ ↦ ?_)
    (measurableSet_endPiece p R)
  simp only [smul_eq_mul, abs_of_pos (det_fderiv_realChart_cylindricalEndLift_pos p w),
    det_mul_hamiltonianCurvature_realChart ω hH hHs]

/-- **The curvature vanishes on the pole disc.** At points `‖w‖ < exp (2π)`, near which the
perturbation of a PSS plane vanishes, so does its curvature, for a manifold target. -/
theorem hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_norm_lt (ω : SmoothTwoForm I M)
    {z : ℝ × ℝ} (hz : ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π)) (x : M) :
    ω.hamiltonianCurvature (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z x = 0 := by
  have h := (Complex.equivRealProdCLM.symm.continuous.tendsto z).eventually
    (eventually_perturbation_eq_zero (p := p) (H := H) hz)
  exact ω.hamiltonianCurvature_eq_zero_of_eventuallyEq_zero
    (h.mono fun w hw ↦ funext fun y ↦ by simp [hw])
    (h.mono fun w hw ↦ funext fun y ↦ by simp [hw]) x

/-- **The curvature vanishes far out on the end.** On the part `ε s > 2` of the end of a PSS
plane, where its perturbation is `H(t) dt`, the curvature of the perturbation vanishes, for a
manifold target. -/
theorem hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {z : ℝ × ℝ}
    (hz : 2 < p.endSign * (p.endCoord (Complex.equivRealProdCLM.symm z)).re) (x : M) :
    ω.hamiltonianCurvature (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z x = 0 := by
  have h₀ : Complex.equivRealProdCLM.symm z ≠ 0 := fun h ↦ by
    rw [h, endCoord_zero, Complex.zero_re, mul_zero] at hz
    norm_num at hz
  obtain ⟨w, -, rfl⟩ := mem_image_realChart (p := p) h₀
  have hw : 2 < p.endSign * w.1 := by
    rwa [realChart_apply, ContinuousLinearEquiv.symm_apply_apply, re_endCoord_cylindricalEndLift,
      Complex.equivRealProdCLM_symm_apply_re] at hz
  -- In end coordinates the curvature vanishes, and the end lift is a local diffeomorphism.
  have key := ω.hamiltonianCurvature_perturbationPullback (φ := realChart p.cylindricalEndLift)
    (Ks := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (w := w) (x := x) (contDiff_realChart (n := 2) p.contDiff_cylindricalEndLift).contDiffAt
    (differentiableAt_perturbation_domain hH hHs _ _ 1)
    (differentiableAt_perturbation_domain hH hHs _ _ Complex.I)
    (mdifferentiableAt_perturbation_target hH hHs _ _ 1)
    (mdifferentiableAt_perturbation_target hH hHs _ _ Complex.I)
  rw [perturbationPullback_realChart_cylindricalEndLift,
    perturbationPullback_realChart_cylindricalEndLift, equivRealProdCLM_symm_stdComplexLineReal,
    equivRealProdCLM_symm_stdComplexLineImag,
    ω.hamiltonianCurvature_pssPlaneEndComponent_eq_zero hH (Or.inr hw)] at key
  exact (mul_eq_zero.1 key.symm).resolve_left (det_fderiv_realChart_cylindricalEndLift_pos p w).ne'

/-- **The curvature is supported in the disc `‖w‖ ≤ exp (4π)`.** For `R ≥ 2`, the integral of the
curvature `R_K(u)` of the perturbation of a PSS plane over the disc `‖w‖ ≤ exp (2πR)` is its
integral over the whole plane, for any map `u` into a manifold. -/
theorem setIntegral_hamiltonianCurvature_pssPlanePerturbation_closedBall (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (u : ℝ × ℝ → M) {R : ℝ} (hR : 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
        ω.hamiltonianCurvature
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) =
      ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz ↦
    ω.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt hH hHs
      (p.two_lt_endSign_mul_re_endCoord_of_notMem hR hz) _

variable [FiniteDimensional ℝ E]

/-- **The energy identity on a rectangle in end coordinates, for a manifold target.** For the
datum `β(ε s - 1) H(t) dt` of a PSS plane in its end coordinates and a `C¹` map `f`, the energy
over `[a, b] × [-1/2, 1/2]` is the symplectic area, plus the integrals of `β(ε s - 1) H(t)` over
the side `s = b` minus the side `s = a`, minus the integrated curvature. -/
private theorem IsNondegenerate.integral_floerEnergyDensity_endComponent {ω : SmoothTwoForm I M}
    (hω : ω.IsNondegenerate) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 f) {a b : ℝ} (hab : a ≤ b)
    (hE : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z x ↦ smoothTransition (p.endSign * z.1 - 1) * H z.2 x) f)
      (Icc ((a, -1 / 2) : ℝ × ℝ) (b, 1 / 2)))
    (hR : IntegrableOn (fun w ↦ ω.hamiltonianCurvature (fun _ _ ↦ 0)
      (fun z x ↦ smoothTransition (p.endSign * z.1 - 1) * H z.2 x) w (f w))
      (Icc ((a, -1 / 2) : ℝ × ℝ) (b, 1 / 2))) :
    ∫ w in Icc ((a, -1 / 2) : ℝ × ℝ) (b, 1 / 2), ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun z x ↦ smoothTransition (p.endSign * z.1 - 1) * H z.2 x) f w =
      (∫ w in Icc ((a, -1 / 2) : ℝ × ℝ) (b, 1 / 2),
          (SmoothBundleForm.eval₂ ω (f w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I f w stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I f w stdComplexLineImag) : ℝ)) +
        ((∫ t in (-1 / 2 : ℝ)..1 / 2, smoothTransition (p.endSign * b - 1) * H t (f (b, t))) -
          ∫ t in (-1 / 2 : ℝ)..1 / 2, smoothTransition (p.endSign * a - 1) * H t (f (a, t))) -
        ∫ w in Icc ((a, -1 / 2) : ℝ × ℝ) (b, 1 / 2), ω.hamiltonianCurvature (fun _ _ ↦ 0)
          (fun z x ↦ smoothTransition (p.endSign * z.1 - 1) * H z.2 x) w (f w) := by
  have hβ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (fun q : (ℝ × ℝ) × M ↦ smoothTransition (p.endSign * q.1.1 - 1)) :=
    ((smoothTransition.contDiff.comp (f := fun z : ℝ × ℝ ↦ p.endSign * z.1 - 1)
      (by fun_prop)).contMDiff).comp contMDiff_fst
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (fun q : (ℝ × ℝ) × M ↦ H q.1.2 q.2) :=
    hHs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun (z : ℝ × ℝ) (x : M) ↦ smoothTransition (p.endSign * z.1 - 1) * H z.2 x) :=
    hβ.smul hH'
  rw [hω.integral_floerEnergyDensity isOpen_univ hf.contMDiffOn contMDiffOn_const
    hK.contMDiffOn
    (Prod.mk_le_mk.2 ⟨hab, by norm_num⟩ : ((a, -1 / 2) : ℝ × ℝ) ≤ (b, 1 / 2)) (subset_univ _)
    hE hR]
  simp only [intervalIntegral.integral_zero]
  ring

/-- **The energy identity over a rectangle of the end, for a manifold target.** Over the image in
the plane of a rectangle `[a, b] × {t | ε t ∈ (-1/2, 1/2]}` of the cylinder, over which the energy
density and the curvature are integrable, the Floer energy is the symplectic area, plus the
integrals of the Hamiltonian term `β(ε s - 1) H(t)` over the circle `s = b` minus the circle
`s = a`, minus the integrated curvature. -/
private theorem IsNondegenerate.integral_floerEnergyDensity_image_realChart
    {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ} (hab : a ≤ b)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      (realChart p.cylindricalEndLift '' (Icc a b ×ˢ ((p.endSign * ·) ⁻¹' Ioc (-1 / 2) (1 / 2)))))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      (realChart p.cylindricalEndLift '' (Icc a b ×ˢ ((p.endSign * ·) ⁻¹' Ioc (-1 / 2) (1 / 2))))) :
    ∫ z in realChart p.cylindricalEndLift ''
        (Icc a b ×ˢ ((p.endSign * ·) ⁻¹' Ioc (-1 / 2) (1 / 2))), ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z in realChart p.cylindricalEndLift ''
          (Icc a b ×ˢ ((p.endSign * ·) ⁻¹' Ioc (-1 / 2) (1 / 2))),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∫ t in (-1 / 2 : ℝ)..1 / 2, smoothTransition (p.endSign * b - 1) *
            H t (u (realChart p.cylindricalEndLift (b, t)))) -
          ∫ t in (-1 / 2 : ℝ)..1 / 2, smoothTransition (p.endSign * a - 1) *
            H t (u (realChart p.cylindricalEndLift (a, t)))) -
        ∫ z in realChart p.cylindricalEndLift ''
          (Icc a b ×ˢ ((p.endSign * ·) ⁻¹' Ioc (-1 / 2) (1 / 2))), ω.hamiltonianCurvature
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  set φ := realChart p.cylindricalEndLift
  set s : Set (ℝ × ℝ) := Icc a b ×ˢ ((p.endSign * ·) ⁻¹' Ioc (-1 / 2 : ℝ) (1 / 2))
  have hmeas : MeasurableSet s :=
    measurableSet_Icc.prod (measurableSet_Ioc.preimage (measurable_const.mul measurable_id))
  have hinj : InjOn φ s :=
    (injOn_realChart p).mono (prod_mono (subset_univ _) subset_rfl)
  have hφ : ContDiff ℝ 2 φ := contDiff_realChart p.contDiff_cylindricalEndLift
  have hφd (w : ℝ × ℝ) : DifferentiableAt ℝ φ w := hφ.differentiable (by norm_num) w
  have hdet (w : ℝ × ℝ) : 0 ≤ (fderiv ℝ φ w).det :=
    (det_fderiv_realChart_cylindricalEndLift_pos p w).le
  have hud (w : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w) :=
    (hu (φ w)).mdifferentiableAt one_ne_zero
  have htgt (w : ℝ × ℝ) (v : ℂ) := mdifferentiableAt_perturbation_target (p := p) hH hHs
    (Complex.equivRealProdCLM.symm (φ w)) (u (φ w)) v
  have hds :=
    perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal p H
  have hdt :=
    perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag p hH
  -- The band and the closed rectangle differ by a null set.
  have hae : s =ᵐ[volume] Icc ((a, -1 / 2) : ℝ × ℝ) (b, 1 / 2) := by
    rw [Icc_prod_eq, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl (preimage_endSign_mul_ae_eq p)
  -- Integrability over the image transfers to the pulled-back densities on the rectangle.
  have hint {g g' : ℝ × ℝ → ℝ} (hg : IntegrableOn g (φ '' s))
      (hg' : ∀ w, g' w = (fderiv ℝ φ w).det * g (φ w)) :
      IntegrableOn g' (Icc ((a, -1 / 2) : ℝ × ℝ) (b, 1 / 2)) := by
    refine (((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hmeas
      (fun w _ ↦ (hφd w).hasFDerivAt.hasFDerivWithinAt) hinj g).1 hg).congr_fun
      (fun w _ ↦ ?_) hmeas).congr_set_ae hae.symm
    rw [abs_of_nonneg (hdet w), smul_eq_mul, hg']
  have hE' := hint hE fun w ↦ by
    rw [← ω.floerEnergyDensity_perturbationPullback (hφd w) (hud w) (htgt w 1) (htgt w _), hds, hdt]
  have hR' := hint hR fun w ↦ by
    rw [← ω.hamiltonianCurvature_perturbationPullback hφ.contDiffAt
      (differentiableAt_perturbation_domain hH hHs _ _ 1)
      (differentiableAt_perturbation_domain hH hHs _ _ Complex.I) (htgt w 1) (htgt w _), hds,
      hdt]
  -- Change variables to the end coordinates, in each of the three integrals.
  rw [ω.integral_eval₂_mfderiv_stdComplexLine_image hmeas hinj (fun w _ ↦ hφd w)
      (fun w _ ↦ hdet w) (fun w _ ↦ hud w),
    ω.integral_floerEnergyDensity_image hmeas hinj (fun w _ ↦ hφd w)
      (fun w _ ↦ hdet w) (fun w _ ↦ hud w) (fun w _ ↦ htgt w 1) (fun w _ ↦ htgt w _),
    ω.integral_hamiltonianCurvature_image hmeas hinj (fun w _ ↦ hφ.contDiffAt)
      (fun w _ ↦ hdet w)
      (fun w _ ↦ differentiableAt_perturbation_domain hH hHs _ _ 1)
      (fun w _ ↦ differentiableAt_perturbation_domain hH hHs _ _ Complex.I)
      (fun w _ ↦ htgt w 1) (fun w _ ↦ htgt w _),
    hds, hdt]
  simp only [setIntegral_congr_set hae]
  exact hω.integral_floerEnergyDensity_endComponent hHs (hu.comp (hφ.of_le one_le_two).contMDiff)
    hab hE' hR'

/-- **The energy identity on the annulus of the end, for a manifold target.** Over the image of
the part `1 ≤ ε s ≤ R` of the end, over which the energy density and the curvature are integrable,
the Floer energy is the symplectic area, plus `ε β(R - 1)` times the integral of `H(t)` along the
circle `s = ε R`, minus the integrated curvature. -/
private theorem IsNondegenerate.integral_floerEnergyDensity_image_endPiece
    {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hR : 1 ≤ R)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      (realChart p.cylindricalEndLift '' endPiece p R))
    (hRK : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      (realChart p.cylindricalEndLift '' endPiece p R)) :
    ∫ z in realChart p.cylindricalEndLift '' endPiece p R, ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z in realChart p.cylindricalEndLift '' endPiece p R,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        p.endSign * smoothTransition (R - 1) * (∫ t in (-1 / 2 : ℝ)..1 / 2,
          H t (u (realChart p.cylindricalEndLift (p.endSign * R, t)))) -
        ∫ z in realChart p.cylindricalEndLift '' endPiece p R, ω.hamiltonianCurvature
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  cases p
  · have hpiece : endPiece .positive R =
        Icc 1 R ×ˢ ((PSSPlane.positive.endSign * ·) ⁻¹' Ioc (-1 / 2) (1 / 2)) := by
      ext ⟨s, t⟩
      simp [endPiece]
    rw [hpiece] at hE hRK ⊢
    rw [hω.integral_floerEnergyDensity_image_realChart hH hHs hu hR hE hRK]
    simp only [endSign_positive, one_mul, sub_self, smoothTransition.zero, zero_mul,
      intervalIntegral.integral_zero, sub_zero, intervalIntegral.integral_const_mul]
  · have hpiece : endPiece .negative R =
        Icc (-R) (-1) ×ˢ ((PSSPlane.negative.endSign * ·) ⁻¹' Ioc (-1 / 2) (1 / 2)) := by
      ext ⟨s, t⟩
      simp only [endPiece, endSign_negative, mem_prod, mem_preimage, mem_Icc,
        and_congr_left_iff]
      exact fun _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    rw [hpiece] at hE hRK ⊢
    rw [hω.integral_floerEnergyDensity_image_realChart hH hHs hu (by linarith) hE hRK]
    simp only [endSign_negative, neg_mul, one_mul, neg_neg, sub_self, smoothTransition.zero,
      zero_mul, intervalIntegral.integral_zero, zero_sub, intervalIntegral.integral_const_mul]

omit [FiniteDimensional ℝ E] in
/-- At points of the open pole disc `‖w‖ < exp (2π)`, where the perturbation vanishes nearby, the
Floer energy density is the symplectic area density and the curvature vanishes. -/
private theorem floerEnergyDensity_eq_and_hamiltonianCurvature_eq_zero_of_norm_lt
    (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π)) :
    ω.floerEnergyDensity (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) ∧
    ω.hamiltonianCurvature (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) = 0 := by
  have hK (v : ℂ) : (fun x : M ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x v) = 0 :=
    funext fun x ↦ by simp [perturbation_eq_zero_of_norm_le hz.le x]
  refine ⟨?_, ω.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_norm_lt hz _⟩
  simp [floerEnergyDensity_def, hK 1, hK Complex.I, Pi.zero_def, hamiltonianVectorField_const]

omit [FiniteDimensional ℝ E] in
/-- **The curvature is integrable over the discs of a PSS plane.** For a continuous map `u` into
`M`, the curvature `R_K(u)` of the perturbation of a PSS plane is integrable over each disc
`D_R = {‖w‖ ≤ exp (2πR)}`. -/
theorem integrableOn_hamiltonianCurvature_pssPlanePerturbation_closedBall
    (ω : SmoothTwoForm I M) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : Continuous u) (R : ℝ) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      (Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R))) :=
  -- The curvature is integrable over the end piece and vanishes on the rest of the disc.
  (integrableOn_image_endPiece_hamiltonianCurvature ω hH hHs hu R).of_forall_sdiff_eq_zero
    (Metric.isClosed_closedBall.preimage Complex.equivRealProdCLM.symm.continuous).measurableSet
    fun _ hz ↦ (floerEnergyDensity_eq_and_hamiltonianCurvature_eq_zero_of_norm_lt ω u
      (norm_lt_of_mem_sdiff_image_endPiece hz)).2

omit [FiniteDimensional ℝ E] in
/-- **The curvature is integrable over a PSS plane.** For a continuous map `u` into `M`, the
curvature `R_K(u)` of the perturbation of a PSS plane is integrable over the whole plane: it is
integrable over the disc `‖w‖ ≤ exp (4π)` and vanishes outside it. -/
theorem integrable_hamiltonianCurvature_pssPlanePerturbation (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    {u : ℝ × ℝ → M} (hu : Continuous u) :
    Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) :=
  (ω.integrableOn_hamiltonianCurvature_pssPlanePerturbation_closedBall hH hHs hu 2
    ).integrable_of_forall_notMem_eq_zero fun _ hz ↦
      ω.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt hH hHs
        (p.two_lt_endSign_mul_re_endCoord_of_notMem le_rfl hz) _

/-- **The energy identity on discs of a PSS plane, for a manifold target.** Let `K` be the
perturbation of a PSS plane given by a period-one `C¹` Hamiltonian `H` on a finite-dimensional
manifold with a nondegenerate two-form `ω`, with components `K_s(z) = K(z)(1)` and
`K_t(z) = K(z)(i)` in the global coordinate `z = s + i t` of `ℂ`, and let `u` be a `C¹` map. For
`R ≥ 1`, over the disc `D_R = {‖w‖ ≤ exp (2πR)}`, bounded by the circle `ε s = R` of the end, the
Floer energy of `u` is its symplectic area, plus `ε β(R - 1)` times the integral of `H(t)` along the
boundary circle, minus the integrated curvature:

`∫_{D_R} E = ∫_{D_R} u^*ω + ε β(R - 1) ∫₀¹ H(t, u(φ(ε R + i t))) dt - ∫_{D_R} R_K(u)`.

Here `φ` is the end lift `z ↦ exp (2π ε z)`, `ε` is the sign of the end and
`β = smoothTransition`, so `β(R - 1) = 1` for `R ≥ 2`. No integrability hypotheses are needed, and
closedness of `ω` is not used. -/
theorem IsNondegenerate.integral_floerEnergyDensity_pssPlanePerturbation_closedBall
    {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        p.endSign * smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM
            (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
          ω.hamiltonianCurvature
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- The disc `D` is the image `A` of the part `1 ≤ ε s ≤ R` of the end, together with points of
  -- the pole disc, where the perturbation vanishes.
  set D := Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall (0 : ℂ) (Real.exp (2 * π * R))
  set A := realChart p.cylindricalEndLift '' endPiece p R
  have hDc : IsCompact D :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hAD : A ⊆ D := image_endPiece_subset_closedBall p R
  have hDAm : MeasurableSet (D \ A) :=
    hDc.isClosed.measurableSet.diff (measurableSet_image_endPiece p R)
  have hpole {z : ℝ × ℝ} (hz : z ∈ D \ A) :=
    floerEnergyDensity_eq_and_hamiltonianCurvature_eq_zero_of_norm_lt (p := p) (H := H) ω u
      (norm_lt_of_mem_sdiff_image_endPiece hz)
  have hRD := integrableOn_hamiltonianCurvature_pssPlanePerturbation_closedBall (p := p) ω hH hHs
    hu.continuous R
  -- The area density is continuous, hence integrable over the compact disc, and by the pointwise
  -- identity `E = u^* ω + d(K(u)) - R_K(u)` so is the energy density.
  have harea := ω.integrableOn_eval₂_mfderiv isOpen_univ hu.contMDiffOn hDc (subset_univ D)
    stdComplexLineReal stdComplexLineImag
  have hED := hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn
    (fun x _ ↦ (contMDiff_uncurry_perturbation hH hHs 1 x).contMDiffWithinAt)
    (fun x _ ↦ (contMDiff_uncurry_perturbation hH hHs Complex.I x).contMDiffWithinAt) hDc
    (subset_univ D) hRD
  have hsplit (f : ℝ × ℝ → ℝ) (hf : IntegrableOn f D) :
      ∫ z in D, f z = (∫ z in A, f z) + ∫ z in D \ A, f z := by
    conv_lhs => rw [← union_sdiff_cancel hAD]
    exact setIntegral_union disjoint_sdiff_right hDAm (hf.mono_set hAD) (hf.mono_set sdiff_subset)
  rw [hsplit _ hED, hsplit _ harea, hsplit _ hRD,
    setIntegral_congr_fun hDAm fun z hz ↦ (hpole hz).1,
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ (hpole hz).2,
    hω.integral_floerEnergyDensity_image_endPiece hH hHs hu hR (hED.mono_set hAD)
      (hRD.mono_set hAD), intervalIntegral_realChart hH]
  ring

/-- **The topological energy of a solution bounds its integrated curvature.** If `u` solves the
Floer equation `(du - X_K)^{0,1} = 0` for the perturbation of a PSS plane on the disc
`D_R = {‖w‖ ≤ exp (2πR)}`, `R ≥ 1`, with almost complex structures `J z` tamed by the two-form,
then the integral of `R_K(u)` over `D_R` is at most the symplectic area of `u` over `D_R` plus
`ε β(R - 1)` times the integral of `H(t)` along the boundary circle. -/
theorem IsNondegenerate.integral_hamiltonianCurvature_pssPlanePerturbation_closedBall_le
    {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hR : 1 ≤ R)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
        ω.hamiltonianCurvature
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) ≤
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        p.endSign * smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM
            (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) := by
  have h := hω.integral_floerEnergyDensity_pssPlanePerturbation_closedBall (p := p) hH hHs hu hR
  have hE₀ := setIntegral_nonneg (μ := volume)
    ((Metric.isClosed_closedBall.preimage Complex.equivRealProdCLM.symm.continuous).measurableSet)
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  linarith

end SmoothTwoForm

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : PSSPlane} {H : ℝ → V → ℝ}

/-- **The integrated curvature of the perturbation of a PSS plane.** For a period-one `C¹`
Hamiltonian `H` on a symplectic vector space with `|H| ≤ B`, and every map `u` into it, the
integral of `|R_K(z, u(z))|` over the plane is at most `B`. This is the vector-space case of
`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le`. -/
theorem lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB u

/-- **The integrated curvature of the perturbation of a PSS plane is bounded.** For a period-one
`C¹` Hamiltonian `H` on a symplectic vector space with `|H| ≤ B` and every map `u` into it, the
integral of `R_K(z, u(z))` over the plane is at most `B` in absolute value. This is the
vector-space case of
`TauCeti.SmoothTwoForm.abs_integral_hamiltonianCurvature_pssPlanePerturbation_le`. -/
theorem abs_integral_hamiltonianCurvature_pssPlanePerturbation_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    (u : ℝ × ℝ → V) :
    |∫ z, ω.hamiltonianCurvature
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ B := by
  simpa using ω.constSmooth.abs_integral_hamiltonianCurvature_pssPlanePerturbation_le hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB u

/-- **The energy identity on discs of a PSS plane.** Let `K` be the perturbation of a PSS plane
given by a period-one `C¹` Hamiltonian `H`, with components `K_s(z) = K(z)(1)` and
`K_t(z) = K(z)(i)` in the global coordinate `z = s + i t` of `ℂ`, and let `u` be a `C¹` map. For
`R ≥ 1`, over the disc `D_R = {‖w‖ ≤ exp (2πR)}`, bounded by the circle `ε s = R` of the end, the
Floer energy of `u` is its symplectic area, plus `ε β(R - 1)` times the integral of `H(t)` along the
boundary circle, minus the integrated curvature:

`∫_{D_R} E = ∫_{D_R} u^*ω + ε β(R - 1) ∫₀¹ H(t, u(φ(ε R + i t))) dt - ∫_{D_R} R_K(u)`.

Here `φ` is the end lift `z ↦ exp (2π ε z)`, `ε` is the sign of the end and
`β = smoothTransition`, so `β(R - 1) = 1` for `R ≥ 2`. This is the vector-space case of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_pssPlanePerturbation_closedBall`.
-/
theorem integral_floerEnergyDensity_pssPlanePerturbation_closedBall (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    {R : ℝ} (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        p.endSign * smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM
            (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
          ω.hamiltonianCurvature
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  simpa only [floerEnergyDensity_constSmooth, hamiltonianCurvature_constSmooth,
    eval₂_constSmooth_mfderiv_stdComplexLine] using
    (isNondegenerate_constSmooth ω).integral_floerEnergyDensity_pssPlanePerturbation_closedBall
      (p := p) hH (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hu.contMDiff hR

/-- **The curvature vanishes far out on the end.** On the part `ε s > 2` of the end of a PSS
plane, where its perturbation is `H(t) dt`, the curvature of the perturbation vanishes. This is the
vector-space case of
`TauCeti.SmoothTwoForm.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt`. -/
theorem hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {z : ℝ × ℝ}
    (hz : 2 < p.endSign * (p.endCoord (Complex.equivRealProdCLM.symm z)).re) (x : V) :
    ω.hamiltonianCurvature (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z x = 0 := by
  rw [← hamiltonianCurvature_constSmooth]
  exact ω.constSmooth.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hz x

/-- **The curvature is supported in the disc `‖w‖ ≤ exp (4π)`.** For `R ≥ 2`, the integral of the
curvature `R_K(u)` of the perturbation of a PSS plane over the disc `‖w‖ ≤ exp (2πR)` is its
integral over the whole plane. This is the vector-space case of
`TauCeti.SmoothTwoForm.setIntegral_hamiltonianCurvature_pssPlanePerturbation_closedBall`. -/
theorem setIntegral_hamiltonianCurvature_pssPlanePerturbation_closedBall (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) (u : ℝ × ℝ → V) {R : ℝ} (hR : 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
        ω.hamiltonianCurvature
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) =
      ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  simpa only [hamiltonianCurvature_constSmooth] using
    ω.constSmooth.setIntegral_hamiltonianCurvature_pssPlanePerturbation_closedBall (p := p) hH
      (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) u hR

end SymplecticForm

end TauCeti
