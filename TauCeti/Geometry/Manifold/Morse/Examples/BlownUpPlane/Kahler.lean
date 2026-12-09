/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# The Kähler form of the blown-up plane

The plane blown up at `[0 : 1 : 0]` is the incidence surface

`B = {([z₀ : z₁ : z₂], [w₀ : w₁]) | z₀ w₁ = z₂ w₀} ⊆ ℂP² × ℂP¹`

(`TauCeti.projectiveBlownUpPlane`), a compact complex surface embedded in `ℂP² × ℂP¹`. For a real
parameter `ε`, the product `ℂP² × ℂP¹` carries the closed two-form

`Ω_ε = 2π (pr₁^* ω_FS + ε pr₂^* ω_FS)`

(`TauCeti.projectiveBlownUpPlaneAmbientForm ε`), built from the Fubini–Study forms `ω_FS` of the
two factors, normalized to have area one on a projective line
(`TauCeti.ComplexProjectiveSpace.projectivizationFubiniStudyForm`). This file shows that for
`0 < ε` its restriction to `B` (`TauCeti.projectiveBlownUpPlaneKahlerForm ε`) is a Kähler form for
the complex structure of `B` (`TauCeti.isKahler_projectiveBlownUpPlaneKahlerForm`), and in
particular a symplectic form (`TauCeti.isSymplectic_projectiveBlownUpPlaneKahlerForm`).

The proof is the positivity of the product form on the complex submanifold `B`. For `0 < ε`, the
form `Ω_ε` is a positive combination of Kähler forms on the factors, so it is closed and
compatible with the product complex structure of `ℂP² × ℂP¹`
(`TauCeti.compatible_projectiveBlownUpPlaneAmbientForm`). The inclusion of `B` is holomorphic
with injective real derivative, since `B` is an embedded complex submanifold, so the restriction
of `Ω_ε` is closed and compatible with the complex structure of `B`
(`TauCeti.SmoothTwoForm.Compatible.mpullback`).

The hypothesis `0 < ε` cannot be dropped. For `ε = 0` the restricted form vanishes on the tangent
lines of the exceptional sphere `E = {[0 : 1 : 0]} × ℂP¹`, which the projection to `ℂP²`
collapses to a point; for `ε < 0` it is negative on them.

The factor `2π` and the weight `ε` are the normalization under which the circle-invariant height
`TauCeti.projectiveBlownUpPlaneHeight ε` of
`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Morse` is the moment map of the circle
action
`t • ([z₀ : z₁ : z₂], [w₀ : w₁]) = ([e^{it} z₀ : z₁ : e^{-it} z₂], [e^{it} w₀ : e^{-it} w₁])`
(`TauCeti.projectiveBlownUpPlaneCircleDiffeomorph`); that is proved in
`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.MomentMap`, and the statements here concern
only the Kähler property of the form.

## Main declarations

* `TauCeti.projectiveBlownUpPlaneAmbientForm`: the form `Ω_ε` on `ℂP² × ℂP¹`.
* `TauCeti.compatible_projectiveBlownUpPlaneAmbientForm`: for `0 < ε` it is compatible with the
  product complex structure.
* `TauCeti.isPseudoholomorphic_subtypeVal_projectiveBlownUpPlane`: the inclusion of `B` is
  pseudoholomorphic for the product complex structure.
* `TauCeti.projectiveBlownUpPlaneKahlerForm`: the restriction of `Ω_ε` to the blown-up plane.
* `TauCeti.isKahler_projectiveBlownUpPlaneKahlerForm`: for `0 < ε` the restriction is Kähler.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 7.1 (the Kähler forms of complex blow-ups).
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1 (complex submanifolds of Kähler manifolds are Kähler).
-/

public section

open Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open ComplexProjectiveSpace SmoothAlmostComplexStructure

variable {ε : ℝ}

/-- The form `Ω_ε = 2π (pr₁^* ω_FS + ε pr₂^* ω_FS)` on `ℂP² × ℂP¹`, built from the Fubini–Study
forms of the two factors, which have area one on a projective line. -/
def projectiveBlownUpPlaneAmbientForm (ε : ℝ) :
    SmoothTwoForm (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ))
      (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :=
  (2 * Real.pi) • (projectivizationFubiniStudyForm 2).prod (ε • projectivizationFubiniStudyForm 1)

/-- The form `Ω_ε` is `2π` times the product of `ω_FS` and `ε ω_FS`. -/
theorem projectiveBlownUpPlaneAmbientForm_def (ε : ℝ) :
    projectiveBlownUpPlaneAmbientForm ε =
      (2 * Real.pi) •
        (projectivizationFubiniStudyForm 2).prod (ε • projectivizationFubiniStudyForm 1) :=
  (rfl)

/-- The form `Ω_ε` evaluates on two tangent vectors of `ℂP² × ℂP¹` as `2π` times the sum of the
Fubini–Study form on their `ℂP²` components and `ε` times the Fubini–Study form on their `ℂP¹`
components. -/
theorem eval₂_projectiveBlownUpPlaneAmbientForm (p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ))
    (v w : TangentSpace (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) p) :
    (projectiveBlownUpPlaneAmbientForm ε).eval₂ p v w =
      2 * Real.pi *
        ((projectivizationFubiniStudyForm 2).eval₂ p.1 (Manifold.tangentSpaceProdEquiv p v).1
            (Manifold.tangentSpaceProdEquiv p w).1 +
          ε * (projectivizationFubiniStudyForm 1).eval₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2
            (Manifold.tangentSpaceProdEquiv p w).2) := by
  rw [projectiveBlownUpPlaneAmbientForm, SmoothForm.eval₂_smul, SmoothTwoForm.eval₂_prod,
    SmoothForm.eval₂_smul, smul_eq_mul, smul_eq_mul]

/-- The form `Ω_ε` on `ℂP² × ℂP¹` is closed. -/
theorem isClosed_projectiveBlownUpPlaneAmbientForm (ε : ℝ) :
    (projectiveBlownUpPlaneAmbientForm ε).IsClosed :=
  (SmoothTwoForm.isClosed_prod (isKahler_projectivizationFubiniStudyForm 2).isClosed
    ((isKahler_projectivizationFubiniStudyForm 1).isClosed.smul ε)).smul _

/-- **The form `Ω_ε` is compatible with the complex structure of `ℂP² × ℂP¹`** for `0 < ε`: it is
a positive combination of the Kähler forms of the two factors. -/
theorem compatible_projectiveBlownUpPlaneAmbientForm (hε : 0 < ε) :
    (projectiveBlownUpPlaneAmbientForm ε).Compatible
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)))) :=
  (compatible_prod (isKahler_projectivizationFubiniStudyForm 2).compatible
    ((isKahler_projectivizationFubiniStudyForm 1).compatible.smul hε)).smul
      (mul_pos two_pos Real.pi_pos)

/-- **The Kähler form of the blown-up plane**: the restriction of the form
`Ω_ε = 2π (pr₁^* ω_FS + ε pr₂^* ω_FS)` of `ℂP² × ℂP¹` to the blown-up plane
`B ⊆ ℂP² × ℂP¹`, along its inclusion. -/
def projectiveBlownUpPlaneKahlerForm (ε : ℝ) :
    SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) projectiveBlownUpPlane :=
  SmoothForm.mpullback Subtype.val
    (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
    (projectiveBlownUpPlaneAmbientForm ε)

/-- The Kähler form of the blown-up plane is the pullback of `Ω_ε` along the inclusion. -/
theorem projectiveBlownUpPlaneKahlerForm_def (ε : ℝ) :
    projectiveBlownUpPlaneKahlerForm ε =
      SmoothForm.mpullback Subtype.val
        (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
        (projectiveBlownUpPlaneAmbientForm ε) :=
  (rfl)

/-- The Kähler form of the blown-up plane evaluates as `Ω_ε` on the images of tangent vectors in
`ℂP² × ℂP¹`. -/
theorem eval₂_projectiveBlownUpPlaneKahlerForm (x : projectiveBlownUpPlane)
    (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    (projectiveBlownUpPlaneKahlerForm ε).eval₂ x v w =
      (projectiveBlownUpPlaneAmbientForm ε).eval₂ x
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) Subtype.val x v)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) Subtype.val x w) :=
  SmoothForm.eval₂_mpullback _ _ _ x v w

/-- The inclusion of the blown-up plane into `ℂP² × ℂP¹` is pseudoholomorphic for the complex
structure of `B` and the product complex structure: its two components are holomorphic. -/
theorem isPseudoholomorphic_subtypeVal_projectiveBlownUpPlane :
    IsPseudoholomorphic (ofComplexManifold (ℂ × ℂ) projectiveBlownUpPlane)
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))))
      (Subtype.val : projectiveBlownUpPlane → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) := by
  have hval := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane ∞).contMDiff
  exact isPseudoholomorphic_prod_iff.2
    ⟨isPseudoholomorphic_ofComplexManifold_iff.2 ((contMDiff_fst.comp hval).mdifferentiable
      (by simp)), isPseudoholomorphic_ofComplexManifold_iff.2
      ((contMDiff_snd.comp hval).mdifferentiable (by simp))⟩

/-- **The blown-up plane is Kähler.** For `0 < ε`, the restriction to the blown-up plane
`B ⊆ ℂP² × ℂP¹` of the form `Ω_ε = 2π (pr₁^* ω_FS + ε pr₂^* ω_FS)` is a Kähler form for the
complex structure of `B`: it is closed, and positive on the complex lines of `B` because `Ω_ε` is
positive on the complex lines of `ℂP² × ℂP¹`. -/
theorem isKahler_projectiveBlownUpPlaneKahlerForm (hε : 0 < ε) :
    (projectiveBlownUpPlaneKahlerForm ε).IsKahler
      (ofComplexManifold (ℂ × ℂ) projectiveBlownUpPlane) :=
  SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨(isClosed_projectiveBlownUpPlaneAmbientForm ε).mpullback _ _,
      (compatible_projectiveBlownUpPlaneAmbientForm hε).mpullback _
        isPseudoholomorphic_subtypeVal_projectiveBlownUpPlane
        ((isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).isImmersion.mfderiv_injective
          (by simp))⟩

/-- **The blown-up plane is symplectic.** For `0 < ε`, the restriction of
`Ω_ε = 2π (pr₁^* ω_FS + ε pr₂^* ω_FS)` to the blown-up plane is a symplectic form. -/
theorem isSymplectic_projectiveBlownUpPlaneKahlerForm (hε : 0 < ε) :
    (projectiveBlownUpPlaneKahlerForm ε).IsSymplectic :=
  (isKahler_projectiveBlownUpPlaneKahlerForm hε).isSymplectic

end TauCeti
