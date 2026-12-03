/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Flow
public import TauCeti.Geometry.Contact.Sphere
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Geometry.Symplectic.Complex.Module.Basic

/-!
# The Reeb flow of the standard contact sphere is the Hopf flow

Give `ℂ^ι` its standard symplectic form `Ω = 2 Σⱼ dxⱼ ∧ dyⱼ`, that is
`Ω(v, w) = 2 Im ⟪v, w⟫_ℂ`. The restriction `α = λ|S` of its radial primitive
`λ_z(v) = Ω(z, v) / 2` to the unit sphere `S ⊂ ℂ^ι` is the standard contact form
`Σⱼ (xⱼ dyⱼ - yⱼ dxⱼ)` (`TauCeti.SymplecticForm.sphereContactForm`). Since
`Ω(u, (i / 2) v) = ⟪u, v⟫`, its Reeb vector field is `z ↦ i z`
(`TauCeti.SymplecticForm.mvfderiv_reebVectorField_sphereContactForm_eq_I_smul`): the generator of
the circle action `z ↦ e^{it} z` whose orbits are the fibres of the Hopf fibration.

This file shows that the Reeb flow of `α` is this circle action. The integral curves of the Reeb
vector field are exactly the curves `t ↦ e^{it} z`
(`TauCeti.SymplecticForm.isMIntegralCurve_reebVectorField_sphereContactForm_iff_eq_circleExp_smul`),
so the Reeb flow is the Hopf flow, `φ_t(z) = e^{it} z`
(`TauCeti.SymplecticForm.reebFlow_sphereContactForm_apply`), and every Reeb orbit is closed with
the periods `2π k`, `k ∈ ℤ`, and no others
(`TauCeti.SymplecticForm.periodic_reebFlow_sphereContactForm_iff`). These are the instances
`c = 2` of the description of the Reeb orbits of the unit sphere for a scale `c` with
`Ω(v, J w) = c ⟪v, w⟫`
(`TauCeti.SymplecticForm.isMIntegralCurve_reebVectorField_sphereContactForm_iff`,
`TauCeti.SymplecticForm.periodic_iff_of_isMIntegralCurve_reebVectorField_sphereContactForm`), with
`J` the multiplication by `i`. For the Kähler form `Im ⟪v, w⟫_ℂ`, half of `Ω`, the Reeb field
doubles and the periods halve.

## Main results

* `TauCeti.SymplecticForm.mvfderiv_reebVectorField_sphereContactForm_eq_I_smul`: the Reeb vector
  field of the standard contact sphere is `z ↦ i z`.
* `TauCeti.SymplecticForm.isMIntegralCurve_reebVectorField_sphereContactForm_iff_eq_circleExp_smul`:
  its integral curves are the Hopf circles `t ↦ e^{it} z`.
* `TauCeti.SymplecticForm.reebFlow_sphereContactForm_apply`: its Reeb flow is the Hopf flow.
* `TauCeti.SymplecticForm.periodic_reebFlow_sphereContactForm_iff`: every Reeb orbit is closed,
  with the periods `2π k` and no others.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Example 2.1.7 (the standard contact structure on `S^(2n+1)`) and Section 1.1 (Reeb vector
  fields).
-/

public section

open Function Metric Module Real
open scoped Manifold InnerProductSpace RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {ι : Type*} [Fintype ι] {d : ℕ} [Fact (finrank ℝ (EuclideanSpace ℂ ι) = d + 1)]
  {Ω : SymplecticForm (EuclideanSpace ℂ ι)}

/-- For `Ω = 2 Im ⟪·, ·⟫_ℂ`, multiplication by `i` is a complex structure whose metric
`Ω(·, i ·)` is twice the real inner product. -/
private theorem apply_ofComplexModule_eq_two_mul_inner (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im)
    (v w : EuclideanSpace ℂ ι) :
    Ω v (AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ ι) w) = 2 * ⟪v, w⟫ := by
  rw [AlmostComplexStructure.ofComplexModule_apply, hΩ, inner_smul_right, Complex.I_mul_im,
    EuclideanSpace.real_inner_eq_re_inner]

/-- **The Reeb vector field of the standard contact sphere is `z ↦ i z`.** For
`Ω(v, w) = 2 Im ⟪v, w⟫_ℂ`, the Reeb vector field of the contact form `λ|S` of the unit sphere of
`ℂ^ι` reads in `ℂ^ι` as `z ↦ i z`, the generator of the Hopf circle action `z ↦ e^{it} z`. -/
theorem mvfderiv_reebVectorField_sphereContactForm_eq_I_smul
    (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im) (z : sphere (0 : EuclideanSpace ℂ ι) 1) :
    mvfderiv (𝓡 d) ((↑) : sphere (0 : EuclideanSpace ℂ ι) 1 → EuclideanSpace ℂ ι) z
      ((Ω.sphereContactForm d).reebVectorField z) = Complex.I • (z : EuclideanSpace ℂ ι) := by
  have hK (u v : EuclideanSpace ℂ ι) :
      Ω u ((2⁻¹ : ℝ) • AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ ι) v) = ⟪u, v⟫ := by
    have h : Ω u ((2⁻¹ : ℝ) • AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ ι) v) =
        2⁻¹ * Ω u (AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ ι) v) :=
      map_smul (Ω.toBilinForm u) _ _
    rw [h, apply_ofComplexModule_eq_two_mul_inner hΩ, inv_mul_cancel_left₀ two_ne_zero]
  rw [Ω.mvfderiv_reebVectorField_sphereContactForm hK z, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul, AlmostComplexStructure.ofComplexModule_apply]

/-- **The Reeb orbits of the standard contact sphere are the Hopf circles.** For
`Ω(v, w) = 2 Im ⟪v, w⟫_ℂ`, a curve `γ` on the unit sphere of `ℂ^ι` is an integral curve of the
Reeb vector field of the contact form `λ|S` exactly when `γ(t) = e^{it} γ(0)` for all `t`. -/
theorem isMIntegralCurve_reebVectorField_sphereContactForm_iff_eq_circleExp_smul
    (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im) {γ : ℝ → sphere (0 : EuclideanSpace ℂ ι) 1} :
    IsMIntegralCurve γ (Ω.sphereContactForm d).reebVectorField ↔
      ∀ t, γ t = Circle.exp t • γ 0 := by
  rw [isMIntegralCurve_reebVectorField_sphereContactForm_iff
    (apply_ofComplexModule_eq_two_mul_inner hΩ)]
  refine forall_congr' fun t ↦ ?_
  -- `e^{it} z = cos t • z + sin t • (i z)`.
  have h : ((Circle.exp t • γ 0 : sphere (0 : EuclideanSpace ℂ ι) 1) : EuclideanSpace ℂ ι) =
      Real.cos t • (γ 0 : EuclideanSpace ℂ ι) +
        Real.sin t • (Complex.I • (γ 0 : EuclideanSpace ℂ ι)) := by
    simp [Circle.smul_def, Complex.exp_mul_I, add_smul, mul_smul, ← Complex.coe_smul]
  rw [Subtype.ext_iff, h, AlmostComplexStructure.ofComplexModule_apply, div_self two_ne_zero,
    one_mul]

/-- **The Reeb flow of the standard contact sphere is the Hopf flow.** For
`Ω(v, w) = 2 Im ⟪v, w⟫_ℂ`, the time-`t` map of the Reeb flow of the contact form `λ|S` of the unit
sphere of `ℂ^ι` is the rotation `z ↦ e^{it} z`. -/
theorem reebFlow_sphereContactForm_apply (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im)
    (hα : (Ω.sphereContactForm d).IsContactForm)
    (hc : IsCompleteVectorField (Ω.sphereContactForm d).reebVectorField) (t : ℝ)
    (z : sphere (0 : EuclideanSpace ℂ ι) 1) :
    hα.reebFlow hc t z = Circle.exp t • z := by
  have h0 : Circle.exp 0 • z = z := Subtype.ext (by simp)
  have hγ : IsMIntegralCurve (fun t ↦ Circle.exp t • z) (Ω.sphereContactForm d).reebVectorField :=
    (isMIntegralCurve_reebVectorField_sphereContactForm_iff_eq_circleExp_smul hΩ).2 fun t ↦ by
      rw [h0]
  have h := hα.reebFlow_eq_of_isMIntegralCurve hc hγ t
  rwa [h0] at h

/-- **The Reeb orbits of the standard contact sphere have period `2π`.** For
`Ω(v, w) = 2 Im ⟪v, w⟫_ℂ`, every orbit of the Reeb flow of the contact form `λ|S` of the unit
sphere of `ℂ^ι` has period `T` exactly when `T` is an integer multiple of `2π`. -/
theorem periodic_reebFlow_sphereContactForm_iff (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im)
    (hα : (Ω.sphereContactForm d).IsContactForm)
    (hc : IsCompleteVectorField (Ω.sphereContactForm d).reebVectorField)
    (z : sphere (0 : EuclideanSpace ℂ ι) 1) (T : ℝ) :
    Periodic (fun t ↦ hα.reebFlow hc t z) T ↔ ∃ k : ℤ, T = k * (2 * π) :=
  periodic_iff_of_isMIntegralCurve_reebVectorField_sphereContactForm
    (apply_ofComplexModule_eq_two_mul_inner hΩ) (hα.isMIntegralCurve_reebFlow hc z) T

end TauCeti.SymplecticForm
