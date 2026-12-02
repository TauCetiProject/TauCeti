/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.AddCircle
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Intersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Morse.AddCircle

/-!
# Examples: graphs of one-forms meeting the zero section

On a compact boundaryless manifold with at least two points, the graph of the differential of a
smooth function meets the zero section of the cotangent bundle at least twice
(`TauCeti.CotangentBundle.two_le_encard_range_section_mextDerivₗ_inter_range_zeroSection`). These
examples show that the count two is attained and that neither compactness nor exactness of the
one-form can be dropped. Unqualified names below are in `TauCeti.Examples.CotangentZeroSection`.

* **Two is sharp.** On the circle `ℝ / 2πℤ`, the critical points of the cosine (`circleCos`) are
  `θ = 0` and `θ = π` (`criticalPoints_circleCos`), so the graph of `d cos θ = -sin θ dθ` meets the
  zero section exactly over these two points
  (`encard_range_section_mextDerivₗ_circleCos_inter_range_zeroSection`).
* **Compactness is needed.** On the noncompact line `ℝ`, the graph of `dx`, the differential of the
  coordinate `x`, misses the zero section, since `x` has no critical point
  (`range_section_mextDerivₗ_id_inter_range_zeroSection`).
* **Exactness is needed.** On a circle `ℝ / pℤ`, the graph of the time form `dθ` is a Lagrangian
  section, since `dθ` is closed, but not an exact one, since `dθ` is not exact
  (`AddCircle.timeForm_notMem_exactForms`); it misses the zero section, since `dθ` vanishes
  nowhere (`range_section_timeForm_inter_range_zeroSection`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 3.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 9.1.
-/

public section

noncomputable section

open Bundle Set Real TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentZeroSection

/-! ### The graph of `d cos θ` on the circle `ℝ / 2πℤ` -/

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The cosine `θ ↦ cos θ` on the circle `ℝ / 2πℤ`, as a smooth function. -/
def circleCos : C^∞⟮𝓘(ℝ), AddCircle (2 * π); ℝ⟯ :=
  ⟨cos_periodic.lift, cos_periodic.contMDiff_lift contDiff_cos⟩

/-- The cosine on the circle takes the value `cos θ` at the class of `θ`. -/
@[simp]
theorem circleCos_coe (θ : ℝ) : circleCos (θ : AddCircle (2 * π)) = cos θ :=
  cos_periodic.lift_coe θ

/-- The cosine on the circle is the lift of the `2π`-periodic function `cos`. -/
theorem coe_circleCos : ⇑circleCos = cos_periodic.lift :=
  ContMDiffMap.coeFn_mk _ _

/-- **The critical points of the cosine on the circle** are the classes of `0` and `π`. -/
theorem criticalPoints_circleCos :
    criticalPoints 𝓘(ℝ) circleCos = {0, (π : AddCircle (2 * π))} := by
  ext x
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [coe_circleCos, cos_periodic.coe_mem_criticalPoints_lift_iff, Real.deriv_cos, neg_eq_zero,
    ← Real.Angle.sin_coe, Real.Angle.sin_eq_zero_iff]
  -- `Real.Angle` is by definition `AddCircle (2 * π)`, with the same coercion from `ℝ`.
  exact Iff.rfl

/-- **The graph of `d cos θ` meets the zero section over `0` and `π`.** On the circle `ℝ / 2πℤ`,
the graph of the differential of the cosine meets the zero section of the cotangent bundle exactly
in the zero covectors over the classes of `0` and `π`. -/
theorem range_section_mextDerivₗ_circleCos_inter_range_zeroSection :
    range (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (mextDerivₗ 𝓘(ℝ) 0 (SmoothForm.ofFunction circleCos)) x)) ∩
        range (zeroSection (ℝ →L[ℝ] ℝ)
          (fun x : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ)) =
      zeroSection (ℝ →L[ℝ] ℝ) (fun x : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ) ''
        {0, (π : AddCircle (2 * π))} := by
  rw [range_section_mextDerivₗ_inter_range_zeroSection, SmoothForm.ofFunction_apply_zero,
    criticalPoints_circleCos]

/-- **The lower bound two is sharp.** On the circle `ℝ / 2πℤ`, the graph of `d cos θ` meets the
zero section of the cotangent bundle in exactly two points. -/
theorem encard_range_section_mextDerivₗ_circleCos_inter_range_zeroSection :
    (range (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (mextDerivₗ 𝓘(ℝ) 0 (SmoothForm.ofFunction circleCos)) x)) ∩
        range (zeroSection (ℝ →L[ℝ] ℝ)
          (fun x : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ))).encard = 2 := by
  rw [range_section_mextDerivₗ_circleCos_inter_range_zeroSection,
    (zeroSection_injective _ _).encard_image]
  -- `Real.Angle` is by definition `AddCircle (2 * π)`, with the same coercion from `ℝ`.
  exact encard_pair Real.Angle.pi_ne_zero.symm

/-! ### The graph of `dx` on the line -/

/-- **Compactness is needed.** On the noncompact line `ℝ`, the graph of the differential `dx` of
the coordinate `x` does not meet the zero section of the cotangent bundle: `x` has no critical
point. -/
theorem range_section_mextDerivₗ_id_inter_range_zeroSection :
    range (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv
            (mextDerivₗ 𝓘(ℝ) 0 (SmoothForm.ofFunction (⟨id, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯))) x)) ∩
        range (zeroSection (ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ)) = ∅ := by
  rw [range_section_mextDerivₗ_inter_range_zeroSection, image_eq_empty,
    eq_empty_iff_forall_notMem]
  intro x hx
  -- The function underlying the `0`-form is the coordinate `x`, with derivative `1`.
  have hf : (fun y ↦ (SmoothForm.ofFunction (⟨id, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)).val y 0) =
      id :=
    (SmoothForm.ofFunction_apply_zero _).trans (ContMDiffMap.coeFn_mk _ _)
  rw [hf, mem_criticalPoints_iff_deriv_eq_zero, deriv_id] at hx
  exact one_ne_zero hx

/-! ### The graph of `dθ` on a circle -/

variable (p : ℝ) [Fact (0 < p)]

/-- **The graph of `dθ` is Lagrangian.** On the circle `ℝ / pℤ`, the section of the cotangent
bundle defined by the time form `dθ` is a Lagrangian map for the canonical symplectic form, since
`dθ` is closed. -/
theorem isLagrangianMap_section_timeForm :
    (isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := AddCircle p)).isNondegenerate.IsLagrangianMap
      𝓘(ℝ) (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (AddCircle.timeForm p) x)) :=
  (isLagrangianMap_section_iff _).2 (AddCircle.isClosed_timeForm p)

/-- **The graph of `dθ` is not exact.** On the circle `ℝ / pℤ`, the section of the cotangent
bundle defined by the time form `dθ` is not an exact Lagrangian map for the primitive `λ` of
`ω = -dλ`, whatever primitive on the circle is chosen, since `dθ` is not exact. -/
theorem not_exists_isExactLagrangianMap_section_timeForm :
    ¬∃ h : AddCircle p → ℝ,
      (isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := AddCircle p)).isNondegenerate
        |>.IsExactLagrangianMap 𝓘(ℝ) (liouvilleForm _ _)
        (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (AddCircle.timeForm p) x)) h := by
  rw [exists_isExactLagrangianMap_section_iff]
  exact AddCircle.timeForm_notMem_exactForms

/-- **Exactness is needed.** On the circle `ℝ / pℤ`, the graph of the closed, non-exact time form
`dθ` does not meet the zero section of the cotangent bundle, since `dθ` vanishes nowhere. -/
theorem range_section_timeForm_inter_range_zeroSection :
    range (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (AddCircle.timeForm p) x)) ∩
        range (zeroSection (ℝ →L[ℝ] ℝ) (fun x : AddCircle p ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ)) =
      ∅ := by
  rw [range_mk_inter_range_zeroSection, image_eq_empty, eq_empty_iff_forall_notMem]
  exact fun x hx ↦ SmoothForm.degreeOneEquiv_ne_zero (AddCircle.timeForm_apply_ne_zero p x) hx

end TauCeti.Examples.CotangentZeroSection
