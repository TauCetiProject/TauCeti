/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quaternion.AffineFace
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.UnitCube

/-!
# Affine face integrals as integrals of top forms

The parametrized face integrals of the quaternionic surface element `Dq`, which make up
`ContinuousLinearMap.rawAffineBoundary`, are oriented manifold integrals. Each face of the affine
`4`-cube `u ↦ p + L u` is parametrized by the closed unit cube `[0, 1]³`, modelled on itself by
`TauCeti.modelWithCornersUnitCube 3` with its global identity chart, through the affine face chart
`φ u = p + L (Fin.insertNth j c u)`. For a real coefficient `β x : ℍ →L[ℝ] ℝ`, the real `3`-form
`x ↦ β x ∘ Dq` on `Fin 4 → ℝ` pulls back along this chart to a top form on the cube, and
(`ContinuousLinearMap.integral_affineFace_eq_integralTopForm`)

`∫ u in [0,1]³, β (φ u) (affineFaceNormal L j) = (-1) ^ j ∫_{[0,1]³} φ^* (β ∘ Dq)`,

the right side being `TauCeti.integralTopForm` against the standard orientation of the cube. The
sign `(-1) ^ j` on the front face `c = 1`, and its negative on the back face `c = 0`, is the
outward-first orientation of that facet of the parameter `4`-cube relative to the parameter
orientation of `[0, 1]³`. No regularity of `β` is needed: when the face integrand is not
integrable, both sides are `0`.

A Banach-valued coefficient `B x : ℍ →L[ℝ] E` is compared coefficientwise, through any continuous
linear functional `ℓ : E →L[ℝ] ℝ` (for `E = ℍ`, the four coordinates `re`, `imI`, `imJ`, `imK`),
whenever the face integrands are integrable
(`ContinuousLinearMap.apply_integral_affineFace_eq_integralTopForm`), and summing over the eight
faces expresses `ℓ (rawAffineBoundary L p B)` through top-form integrals
(`ContinuousLinearMap.apply_rawAffineBoundary_eq_sum_integralTopForm`).

## References

* I. Frenkel and M. Libine, *Quaternionic analysis, representation theory and physics*,
  Adv. Math. 218 (2008), arXiv:0711.2699v5, §2.2, equation (18), for the surface element and the
  outward-first convention.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 16 (integration of top forms).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti TauCeti.Quaternion
open scoped Manifold Quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ContinuousLinearMap

/-- **Face integrals of the surface element are top-form integrals.** For a real coefficient
`β`, the parametrized integral of `β x (affineFaceNormal L j)` over the face `u j = c` of the affine
`4`-cube `u ↦ p + L u` is `(-1) ^ j` times the oriented integral over the unit cube `[0, 1]³` of
the pullback of the real `3`-form `x ↦ β x ∘ Dq` along the face chart
`u ↦ p + L (Fin.insertNth j c u)`. No regularity of `β` is assumed. -/
theorem integral_affineFace_eq_integralTopForm (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ))
    (p : Fin 4 → ℝ) (β : (Fin 4 → ℝ) → ℍ →L[ℝ] ℝ) (j : Fin 4) (c : ℝ) :
    ∫ u in Icc (0 : Fin 3 → ℝ) 1, β (p + L (j.insertNth c u)) (affineFaceNormal L j) =
      (-1) ^ (j : ℕ) * integralTopForm (Manifold.Orientation.unitCube 3)
        (mpullback (modelWithCornersUnitCube 3) 𝓘(ℝ, Fin 4 → ℝ)
          (fun u : Icc (0 : Fin 3 → ℝ) 1 ↦ p + L (j.insertNth c u))
          fun x ↦ (β x).compContinuousAlternatingMap Dq) := by
  -- The face chart is affine, with linear part `u ↦ L (Fin.insertNth j 0 u)`.
  let T : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    L.comp (ContinuousLinearMap.pi (j.insertNth 0 fun r ↦ ContinuousLinearMap.proj r))
  have hT (u : Fin 3 → ℝ) : T u = L (j.insertNth 0 u) := by
    refine congrArg L (funext fun i ↦ ?_)
    refine j.succAboveCases ?_ (fun k ↦ ?_) i <;> simp
  have hface (u : Fin 3 → ℝ) : p + L (j.insertNth c u) = (p + L (Pi.single j c)) + T u := by
    rw [hT, add_assoc, ← map_add, ← Fin.insertNth_zero_right, ← Fin.insertNth_add, add_zero,
      zero_add]
  have hsingle (r : Fin 3) : T (Pi.single r 1) = L (Pi.single (j.succAbove r) 1) := by
    rw [hT]
    congr 1
    ext i
    refine j.succAboveCases ?_ (fun k ↦ ?_) i
    · simp [(j.succAbove_ne r).symm]
    · simp [Pi.single_apply, j.succAbove_right_inj]
  simp_rw [hface]
  rw [integralTopForm_mpullback_unitCube_affine, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
  simp only [affineFaceNormal_eq, map_smul, smul_eq_mul, hsingle,
    NormedSpace.fromTangentSpace_symm_apply]
  -- The pulled-back form evaluates `β x ∘ Dq` on tangent vectors of the model space `Fin 4 → ℝ`,
  -- which are its vectors by definition; `compContinuousAlternatingMap_coe` cannot be rewritten
  -- across that identification, so the composition is unfolded definitionally.
  rfl

/-- **Coefficientwise, the face integrals of a Banach-valued coefficient are top-form integrals.**
For a coefficient `B x : ℍ →L[ℝ] E` whose integrand on the face `u j = c` of the affine `4`-cube
`u ↦ p + L u` is integrable, every continuous linear functional `ℓ` (for `E = ℍ`, the four
coordinates `re`, `imI`, `imJ`, `imK`) sends the parametrized face integral to `(-1) ^ j` times
the oriented integral over `[0, 1]³` of the pullback of the real `3`-form `x ↦ ℓ ∘ B x ∘ Dq`
along the face chart. -/
theorem apply_integral_affineFace_eq_integralTopForm [CompleteSpace E]
    (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (p : Fin 4 → ℝ) {B : (Fin 4 → ℝ) → ℍ →L[ℝ] E}
    {j : Fin 4} {c : ℝ}
    (hB : IntegrableOn (fun u ↦ B (p + L (j.insertNth c u)) (affineFaceNormal L j))
      (Icc (0 : Fin 3 → ℝ) 1))
    (ℓ : E →L[ℝ] ℝ) :
    ℓ (∫ u in Icc (0 : Fin 3 → ℝ) 1, B (p + L (j.insertNth c u)) (affineFaceNormal L j)) =
      (-1) ^ (j : ℕ) * integralTopForm (Manifold.Orientation.unitCube 3)
        (mpullback (modelWithCornersUnitCube 3) 𝓘(ℝ, Fin 4 → ℝ)
          (fun u : Icc (0 : Fin 3 → ℝ) 1 ↦ p + L (j.insertNth c u))
          fun x ↦ (ℓ.comp (B x)).compContinuousAlternatingMap Dq) := by
  rw [← ℓ.integral_comp_comm hB]
  exact integral_affineFace_eq_integralTopForm L p (fun x ↦ ℓ.comp (B x)) j c

/-- **The affine boundary functional through top-form integrals.** For a coefficient
`B x : ℍ →L[ℝ] E` with integrable integrands on the eight faces of the affine `4`-cube
`u ↦ p + L u`, every continuous linear functional `ℓ` sends `rawAffineBoundary L p B` to the sum
over the four directions `j` of `(-1) ^ j` times the difference of the oriented integrals over
`[0, 1]³` of the pullbacks of `x ↦ ℓ ∘ B x ∘ Dq` along the front and back face charts. -/
theorem apply_rawAffineBoundary_eq_sum_integralTopForm [CompleteSpace E]
    (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (p : Fin 4 → ℝ) {B : (Fin 4 → ℝ) → ℍ →L[ℝ] E}
    (hB₁ : ∀ j : Fin 4, IntegrableOn
      (fun u ↦ B (p + L (j.insertNth 1 u)) (affineFaceNormal L j)) (Icc (0 : Fin 3 → ℝ) 1))
    (hB₀ : ∀ j : Fin 4, IntegrableOn
      (fun u ↦ B (p + L (j.insertNth 0 u)) (affineFaceNormal L j)) (Icc (0 : Fin 3 → ℝ) 1))
    (ℓ : E →L[ℝ] ℝ) :
    ℓ (rawAffineBoundary L p B) = ∑ j : Fin 4, (-1) ^ (j : ℕ) *
      (integralTopForm (Manifold.Orientation.unitCube 3)
          (mpullback (modelWithCornersUnitCube 3) 𝓘(ℝ, Fin 4 → ℝ)
            (fun u : Icc (0 : Fin 3 → ℝ) 1 ↦ p + L (j.insertNth 1 u))
            fun x ↦ (ℓ.comp (B x)).compContinuousAlternatingMap Dq) -
        integralTopForm (Manifold.Orientation.unitCube 3)
          (mpullback (modelWithCornersUnitCube 3) 𝓘(ℝ, Fin 4 → ℝ)
            (fun u : Icc (0 : Fin 3 → ℝ) 1 ↦ p + L (j.insertNth 0 u))
            fun x ↦ (ℓ.comp (B x)).compContinuousAlternatingMap Dq)) := by
  rw [rawAffineBoundary_eq, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sub, apply_integral_affineFace_eq_integralTopForm L p (hB₁ j),
    apply_integral_affineFace_eq_integralTopForm L p (hB₀ j), mul_sub]

end ContinuousLinearMap
