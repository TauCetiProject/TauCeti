/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Kahler
public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Morse
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.DiagonalCircle
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# The height of the blown-up plane is minus the moment map of its circle action

The plane blown up at `[0 : 1 : 0]` is the incidence surface

`B = {([z₀ : z₁ : z₂], [w₀ : w₁]) | z₀ w₁ = z₂ w₀} ⊆ ℂP² × ℂP¹`

(`TauCeti.projectiveBlownUpPlane`), with the Kähler form `Ω_ε`, the restriction of
`2π (pr₁^* ω_FS + ε pr₂^* ω_FS)` (`TauCeti.projectiveBlownUpPlaneKahlerForm ε`). The circle acts on
it by

`t • ([z₀ : z₁ : z₂], [w₀ : w₁]) = ([e^{it} z₀ : z₁ : e^{-it} z₂], [e^{it} w₀ : e^{-it} w₁])`

(`TauCeti.projectiveBlownUpPlaneCircleDiffeomorph`). This file shows, for every real `ε`, that
this action preserves `Ω_ε` and that, with the convention `ι_{X_f} Ω = -df`, the negative of the
circle-invariant height

`f = -(|z₀|² - |z₂|²) / (|z₀|² + |z₁|² + |z₂|²) - ε (|w₀|² - |w₁|²) / (|w₀|² + |w₁|²)`

(`TauCeti.projectiveBlownUpPlaneHeight ε`) is its moment map: the velocity `X` of the action at
`t = 0` (`TauCeti.projectiveBlownUpPlaneCircleVectorField`) satisfies `ι_X Ω_ε = df`, so `X` is the
Hamiltonian vector field of `-f`. The factor
`2π` and the parametrization `t ↦ e^{it}` of the circle are exactly the normalization under which
this holds with no further constant.

On `ℂP² × ℂP¹` the action is the product of the diagonal circle actions with weights `(1, 0, -1)`
and `(1, -1)` (`TauCeti.projectiveBlownUpPlaneCircleAction_eq_prodMap_projectiveDiagonalAction`),
whose velocities are the Hamiltonian vector fields, for `2π ω_FS`, of the negatives of the two
terms of the height
(`TauCeti.ComplexProjectiveSpace.isHamiltonianVectorField_projectiveDiagonalVectorField`). The
product field is therefore the Hamiltonian vector field of minus the ambient height for the ambient
form
`2π (pr₁^* ω_FS + ε pr₂^* ω_FS)`. Since `B` is invariant, the inclusion of `B` carries the
velocity of the action on `B` to that product field
(`TauCeti.mfderiv_subtypeVal_projectiveBlownUpPlaneCircleVectorField`), and both statements
restrict to `B`.

## Main declarations

* `TauCeti.mpullback_projectiveBlownUpPlaneCircleDiffeomorph_projectiveBlownUpPlaneKahlerForm`:
  the circle action preserves `Ω_ε`.
* `TauCeti.projectiveBlownUpPlaneCircleVectorField`: the velocity of the circle action.
* `TauCeti.isHamiltonianVectorField_projectiveBlownUpPlaneCircleVectorField`: it is the
  Hamiltonian vector field of minus the height, `ι_X Ω_ε = df`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 7.1 (blowing up, and the Kähler forms of blow-ups) and
  Example 5.2.8 (circle actions on projective spaces).
-/

public section

noncomputable section

open Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

open ComplexProjectiveSpace

variable {ε : ℝ}

/-! ### The action on `ℂP² × ℂP¹` as a product of diagonal circle actions -/

/-- The circle action on `ℂP² × ℂP¹` is the product of the diagonal circle actions with weights
`(1, 0, -1)` on `ℂP²` and `(1, -1)` on `ℂP¹`. -/
theorem projectiveBlownUpPlaneCircleAction_eq_prodMap_projectiveDiagonalAction (t : ℝ) :
    projectiveBlownUpPlaneCircleAction t =
      Prod.map (projectiveDiagonalAction ![1, 0, -1] t) (projectiveDiagonalAction ![1, -1] t) := by
  funext ⟨x₁, x₂⟩
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  rw [projectiveBlownUpPlaneCircleAction_mk, Prod.map_apply, projectiveDiagonalAction_mk,
    projectiveDiagonalAction_mk]
  congr 2 <;> funext i <;> fin_cases i <;> simp

/-- The circle action on `ℂP² × ℂP¹` is smooth for the underlying real manifold structure. -/
theorem contMDiff_projectiveBlownUpPlaneCircleAction_real (t : ℝ) :
    ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) ∞
      (projectiveBlownUpPlaneCircleAction t) := by
  simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
    (contMDiff_projectiveBlownUpPlaneCircleAction t ∞).restrictScalars ℝ

/-- **The circle action preserves the ambient form** `2π (pr₁^* ω_FS + ε pr₂^* ω_FS)` of
`ℂP² × ℂP¹`. -/
@[simp]
theorem mpullback_projectiveBlownUpPlaneCircleAction_projectiveBlownUpPlaneAmbientForm (t ε : ℝ) :
    SmoothForm.mpullback (projectiveBlownUpPlaneCircleAction t)
        (contMDiff_projectiveBlownUpPlaneCircleAction_real t)
        (projectiveBlownUpPlaneAmbientForm ε) =
      projectiveBlownUpPlaneAmbientForm ε := by
  have h := SmoothTwoForm.mpullback_prodMap_prod (contMDiff_projectiveDiagonalAction ![1, 0, -1] t)
    (contMDiff_projectiveDiagonalAction ![1, -1] t) (projectivizationFubiniStudyForm 2)
    (ε • projectivizationFubiniStudyForm 1)
  simp only [SmoothForm.mpullback_smul,
    mpullback_projectiveDiagonalAction_projectivizationFubiniStudyForm] at h
  simp only [projectiveBlownUpPlaneAmbientForm_def, SmoothForm.mpullback_smul,
    projectiveBlownUpPlaneCircleAction_eq_prodMap_projectiveDiagonalAction, h]

/-- **The circle action preserves the Kähler form of the blown-up plane**: each rotation is a
symplectomorphism of `(B, Ω_ε)`. -/
@[simp]
theorem mpullback_projectiveBlownUpPlaneCircleDiffeomorph_projectiveBlownUpPlaneKahlerForm
    (t ε : ℝ) :
    SmoothForm.mpullback (projectiveBlownUpPlaneCircleDiffeomorph t)
        (projectiveBlownUpPlaneCircleDiffeomorph t).contMDiff (projectiveBlownUpPlaneKahlerForm ε) =
      projectiveBlownUpPlaneKahlerForm ε := by
  have hval := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
  rw [projectiveBlownUpPlaneKahlerForm_def, SmoothForm.mpullback_mpullback_of_comp_eq _ hval hval
    (contMDiff_projectiveBlownUpPlaneCircleAction_real t)
      (funext (coe_projectiveBlownUpPlaneCircleDiffeomorph_apply t)),
    mpullback_projectiveBlownUpPlaneCircleAction_projectiveBlownUpPlaneAmbientForm]

/-! ### The velocity of the action and the moment map -/

/-- The **velocity of the circle action** on the blown-up plane: at `x`, the velocity at `t = 0`
of the orbit `t ↦ t • x`. -/
def projectiveBlownUpPlaneCircleVectorField (x : projectiveBlownUpPlane) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ) x :=
  Manifold.curveVelocity 𝓘(ℝ, ℂ × ℂ) (fun t ↦ projectiveBlownUpPlaneCircleDiffeomorph t x) 0

theorem projectiveBlownUpPlaneCircleVectorField_def (x : projectiveBlownUpPlane) :
    projectiveBlownUpPlaneCircleVectorField x =
      Manifold.curveVelocity 𝓘(ℝ, ℂ × ℂ) (fun t ↦ projectiveBlownUpPlaneCircleDiffeomorph t x) 0 :=
  (rfl)

/-- In `ℂP² × ℂP¹`, the orbit of a point of the blown-up plane is the pair of its orbits under the
diagonal circle actions with weights `(1, 0, -1)` and `(1, -1)`. -/
private theorem subtypeVal_comp_projectiveBlownUpPlaneCircleDiffeomorph_apply
    (x : projectiveBlownUpPlane) :
    Subtype.val ∘ (fun t ↦ projectiveBlownUpPlaneCircleDiffeomorph t x) =
      fun t ↦ (projectiveDiagonalAction ![1, 0, -1] t (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1,
        projectiveDiagonalAction ![1, -1] t (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).2) :=
  funext fun t ↦ by
    rw [Function.comp_apply, coe_projectiveBlownUpPlaneCircleDiffeomorph_apply,
      projectiveBlownUpPlaneCircleAction_eq_prodMap_projectiveDiagonalAction, Prod.map_apply]

/-- The orbits of the circle action on the blown-up plane are smooth curves. -/
theorem contMDiff_projectiveBlownUpPlaneCircleDiffeomorph_apply (x : projectiveBlownUpPlane) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ fun t ↦ projectiveBlownUpPlaneCircleDiffeomorph t x := by
  refine (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff_iff_comp.2 ?_
  rw [subtypeVal_comp_projectiveBlownUpPlaneCircleDiffeomorph_apply]
  exact (contMDiff_projectiveDiagonalAction_apply _ _).prodMk
    (contMDiff_projectiveDiagonalAction_apply _ _)

/-- **The velocity of the action on `B` is the restriction of the ambient one**: the inclusion of
the blown-up plane carries it to the pair of the velocities of the diagonal circle actions with
weights `(1, 0, -1)` on `ℂP²` and `(1, -1)` on `ℂP¹`. -/
theorem mfderiv_subtypeVal_projectiveBlownUpPlaneCircleVectorField (x : projectiveBlownUpPlane) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) Subtype.val x
        (projectiveBlownUpPlaneCircleVectorField x) =
      Manifold.prodVectorField (projectiveDiagonalVectorField ![1, 0, -1])
        (projectiveDiagonalVectorField ![1, -1]) x := by
  have hval := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
  have h₁ := Manifold.curveVelocity_map (f := Subtype.val) ((hval _).mdifferentiableAt (by simp))
    ((contMDiff_projectiveBlownUpPlaneCircleDiffeomorph_apply x 0).mdifferentiableAt (by simp))
  have hx : projectiveBlownUpPlaneCircleDiffeomorph 0 x = x :=
    Subtype.ext (by simp [coe_projectiveBlownUpPlaneCircleDiffeomorph_apply])
  rw [hx] at h₁
  have hγ₂ := (contMDiff_projectiveDiagonalAction_apply ![1, 0, -1]
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1 0).mdifferentiableAt (by simp)
  have hγ₁ := (contMDiff_projectiveDiagonalAction_apply ![1, -1]
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).2 0).mdifferentiableAt (by simp)
  have h₂ := Manifold.tangentSpaceProdEquiv_curveVelocityWithin_prod (s := Set.univ) (t := 0)
    hγ₂.mdifferentiableWithinAt hγ₁.mdifferentiableWithinAt
  simp only [Manifold.curveVelocityWithin_univ] at h₂
  rw [← projectiveDiagonalVectorField_def, ← projectiveDiagonalVectorField_def] at h₂
  rw [projectiveBlownUpPlaneCircleVectorField_def, ← h₁,
    subtypeVal_comp_projectiveBlownUpPlaneCircleDiffeomorph_apply]
  -- Both sides are pairs; `tangentSpaceProdEquiv` is the identity on them.
  exact (Manifold.tangentSpaceProdEquiv _).injective
    (h₂.trans (((Manifold.tangentSpaceProdEquiv_prodVectorField _ _ _).symm.trans
      (Manifold.tangentSpaceProdEquiv_apply _ _)).trans
        (Manifold.tangentSpaceProdEquiv_apply _ _).symm))

/-- Changing the sign of the weights changes the sign of the moment function. -/
private theorem projectiveMomentFunction_neg_apply {m : ℕ} (w : Fin (m + 1) → ℝ)
    (p : ℙ ℂ (Fin (m + 1) → ℂ)) :
    projectiveMomentFunction ℂ (-w) p = -projectiveMomentFunction ℂ w p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [projectiveMomentFunction_mk, projectiveMomentFunction_mk, ← neg_div,
      ← Finset.sum_neg_distrib]
    simp only [Pi.neg_apply, neg_mul]

/-- Minus the ambient height, `(|z₀|² - |z₂|²) / ∑ⱼ |zⱼ|² + ε (|w₀|² - |w₁|²) / ∑ⱼ |wⱼ|²` on
`ℂP² × ℂP¹`, has the pair of the velocities of the diagonal circle actions as Hamiltonian vector
field, for the ambient form `2π (pr₁^* ω_FS + ε pr₂^* ω_FS)`. -/
private theorem isHamiltonianVectorField_projectiveBlownUpPlaneAmbientForm (ε : ℝ) :
    (projectiveBlownUpPlaneAmbientForm ε).IsHamiltonianVectorField
      (fun p ↦ projectiveMomentFunction ℂ ![1, 0, -1] p.1 +
        ε * projectiveMomentFunction ℂ ![1, -1] p.2)
      (Manifold.prodVectorField (projectiveDiagonalVectorField ![1, 0, -1])
        (projectiveDiagonalVectorField ![1, -1])) := by
  have h₂ := isHamiltonianVectorField_projectiveDiagonalVectorField (n := 2) ![1, 0, -1]
  have h₁ := isHamiltonianVectorField_projectiveDiagonalVectorField (n := 1) ![1, -1]
  have hform : projectiveBlownUpPlaneAmbientForm ε =
      ((2 * Real.pi) • projectivizationFubiniStudyForm 2).prod
        (ε • ((2 * Real.pi) • projectivizationFubiniStudyForm 1)) := by
    simp only [projectiveBlownUpPlaneAmbientForm_def, SmoothTwoForm.prod_def, smul_add,
      SmoothForm.mpullback_smul, smul_comm ε]
  rw [hform]
  have hM₂ : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ) ∞ (projectiveMomentFunction ℂ ![1, 0, -1]) :=
    contMDiff_projectiveMomentFunction _
  have hM₁ : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ) ∞ (ε • projectiveMomentFunction ℂ ![1, -1]) :=
    (contMDiff_projectiveMomentFunction _).const_smul ε
  -- Rescaling the form on `ℂP¹` by `ε` rescales its Hamiltonian by `ε`.
  exact h₂.prod (h₁.smul_form ε) (hM₂.mdifferentiable (by simp)) (hM₁.mdifferentiable (by simp))

/-- **Minus the height is the moment map of the circle action on the blown-up plane.** For every
real `ε`, the velocity `X` of the circle action is the Hamiltonian vector field of `-f`, for the
height `f` and the Kähler form `Ω_ε`: `ι_X Ω_ε = df`. -/
theorem isHamiltonianVectorField_projectiveBlownUpPlaneCircleVectorField (ε : ℝ) :
    (projectiveBlownUpPlaneKahlerForm ε).IsHamiltonianVectorField
      (-projectiveBlownUpPlaneHeight ε) projectiveBlownUpPlaneCircleVectorField := by
  have hval := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
  have hg : ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ) ∞
      (fun p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) ↦ projectiveMomentFunction ℂ ![1, 0, -1] p.1 +
        ε * projectiveMomentFunction ℂ ![1, -1] p.2) :=
    ((contMDiff_projectiveMomentFunction _).comp contMDiff_fst).add
      (contMDiff_const.mul ((contMDiff_projectiveMomentFunction _).comp contMDiff_snd))
  have hw₂ : (-![1, 0, -1] : Fin 3 → ℝ) = ![-1, 0, 1] := by
    funext i; fin_cases i <;> simp
  have hw₁ : (-![1, -1] : Fin 2 → ℝ) = ![-1, 1] := by
    funext i; fin_cases i <;> simp
  have hf : -projectiveBlownUpPlaneHeight ε =
      (fun p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) ↦ projectiveMomentFunction ℂ ![1, 0, -1] p.1 +
        ε * projectiveMomentFunction ℂ ![1, -1] p.2) ∘ Subtype.val := by
    funext x
    rw [Pi.neg_apply, projectiveBlownUpPlaneHeight_def, ← hw₂, ← hw₁,
      projectiveMomentFunction_neg_apply, projectiveMomentFunction_neg_apply, Function.comp_apply]
    ring
  rw [projectiveBlownUpPlaneKahlerForm_def, hf]
  exact (isHamiltonianVectorField_projectiveBlownUpPlaneAmbientForm ε).mpullback hval
    (fun _ ↦ (hg _).mdifferentiableAt (by simp))
    mfderiv_subtypeVal_projectiveBlownUpPlaneCircleVectorField

end TauCeti
