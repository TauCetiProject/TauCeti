/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Manifold.ContMDiff.Prod

/-!
# The sign and the vanishing of the curvature on a PSS plane

For the perturbation `K` of a PSS plane given by a period-one Hamiltonian `H`, the curvature `R_K`,
read in the end coordinates `(s, t)` and multiplied by the Jacobian of the end lift, is
`ε β'(ε s - 1) H(t)`, for the sign `ε` of the end and the increasing cutoff `β`
(`TauCeti.SmoothTwoForm.det_mul_hamiltonianCurvature_realChart`). This file derives statements about
its values at the points of the plane.

## Main results

* `TauCeti.SmoothTwoForm.hamiltonianCurvature_pssPlanePerturbation_nonneg`: the curvature is
  nonnegative at the target points where `ε H(t)` is nonnegative for all `t`.
* `TauCeti.SmoothTwoForm.hamiltonianCurvature_eq_zero_of_exp_lt_norm`: the curvature of a
  perturbation which is only assumed to be `H(t) dt` far out on the end vanishes there.

The cases of a symplectic vector space are
`TauCeti.SymplecticForm.hamiltonianCurvature_pssPlanePerturbation_nonneg` and
`TauCeti.SymplecticForm.hamiltonianCurvature_eq_zero_of_exp_lt_norm`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  curvature of Hamiltonian perturbations.
-/

public section

open Set Real Function Filter Manifold
open TauCeti.Complex (realChart)
open scoped Topology

namespace TauCeti

namespace SmoothTwoForm

open Floer Floer.PSSPlane

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {p : PSSPlane} {H : ℝ → M → ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}

/-- **The curvature of a PSS plane is nonnegative where `ε H` is nonnegative for all times.** Let
`K` be the perturbation of a PSS plane given by a period-one `C¹` Hamiltonian `H` on a manifold with
a two-form, and let `ε` be the sign of its end: `1` for the positive and `-1` for the negative
plane. If `0 ≤ ε H(t, x)` for all `t`, then the curvature of `K` at the target point `x` is
nonnegative everywhere on the plane: in end coordinates it is `ε β'(ε s - 1) H(t, x)`, for the
increasing cutoff `β`. -/
theorem hamiltonianCurvature_pssPlanePerturbation_nonneg (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {x : M}
    (hx : ∀ t, 0 ≤ p.endSign * H t x) (z : ℝ × ℝ) :
    0 ≤ ω.hamiltonianCurvature (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z x := by
  rcases lt_or_ge ‖Complex.equivRealProdCLM.symm z‖ (Real.exp (2 * π)) with hz | hz
  · exact (ω.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_norm_lt hz x).ge
  · -- Elsewhere, multiply by the Jacobian of the end lift.
    obtain ⟨w, -, -, rfl⟩ := p.exists_realChart_cylindricalEndLift_eq (T := 0) (z := z)
      (lt_of_lt_of_le (Real.exp_lt_exp.2 (by simp [Real.pi_pos])) hz)
    rw [← mul_nonneg_iff_of_pos_left (p.det_fderiv_realChart_cylindricalEndLift_pos w),
      ω.det_mul_hamiltonianCurvature_realChart hH hHs, mul_right_comm]
    exact mul_nonneg (hx _) smoothTransition.monotone.deriv_nonneg

/-- **The curvature vanishes on the end.** Let `K` be a perturbation on the plane that is `H(t) dt`
beyond the height `T₀` of the end, for a one-periodic Hamiltonian `H` of class `C¹` on a manifold
with a two-form. Then the curvature of `K` vanishes at the points of the plane of height more than
`max T₀ 2`. -/
theorem hamiltonianCurvature_eq_zero_of_exp_lt_norm (ω : SmoothTwoForm I M)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {z : ℝ × ℝ}
    (hz : Real.exp (2 * π * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) (x : M) :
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
  exact ω.hamiltonianCurvature_pssPlanePerturbation_eq_zero_of_two_lt hH hHs
    (p.two_lt_endSign_mul_re_endCoord_of_notMem (le_max_right T₀ 2) (by simpa using hz)) x

end SmoothTwoForm

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : PSSPlane} {H : ℝ → V → ℝ} {K : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ}

/-- **The curvature of a PSS plane is nonnegative where `ε H` is nonnegative for all times.** Let
`K` be the perturbation of a PSS plane given by a period-one `C¹` Hamiltonian `H` on a symplectic
vector space, and let `ε` be the sign of its end: `1` for the positive and `-1` for the negative
plane. If `0 ≤ ε H(t, x)` for all `t`, then the curvature of `K` at the target point `x` is
nonnegative everywhere on the plane. This is the vector-space case of
`TauCeti.SmoothTwoForm.hamiltonianCurvature_pssPlanePerturbation_nonneg`. -/
theorem hamiltonianCurvature_pssPlanePerturbation_nonneg (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {x : V}
    (hx : ∀ t, 0 ≤ p.endSign * H t x) (z : ℝ × ℝ) :
    0 ≤ ω.hamiltonianCurvature (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z x := by
  rw [← hamiltonianCurvature_constSmooth]
  exact ω.constSmooth.hamiltonianCurvature_pssPlanePerturbation_nonneg hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hx z

/-- **The curvature vanishes on the end.** Let `K` be a perturbation on the plane that is `H(t) dt`
beyond the height `T₀` of the end, for a one-periodic Hamiltonian `H` of class `C¹` on a symplectic
vector space. Then the curvature of `K` vanishes at the points of the plane of height more than
`max T₀ 2`. This is the vector-space case of
`TauCeti.SmoothTwoForm.hamiltonianCurvature_eq_zero_of_exp_lt_norm`. -/
theorem hamiltonianCurvature_eq_zero_of_exp_lt_norm (ω : SymplecticForm V)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w) (hH : Periodic H 1)
    (hHs : ContDiff ℝ 1 (uncurry H)) {z : ℝ × ℝ}
    (hz : Real.exp (2 * π * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) (x : V) :
    ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z x = 0 := by
  rw [← hamiltonianCurvature_constSmooth]
  exact ω.constSmooth.hamiltonianCurvature_eq_zero_of_exp_lt_norm hKH hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hz x

end SymplecticForm

end TauCeti
