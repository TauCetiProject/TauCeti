/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Principal
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Lie.Adjoint.Basic
import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
import TauCeti.Geometry.Lie.MaurerCartan.Circle

/-!
# The connection of the Hopf bundle

The Hopf bundle `S²ⁿ⁺¹ → CPⁿ` carries the connection form `A_z(v) = Im ⟪z, v⟫`, which is twice the
contact form of the sphere, read in the Lie algebra of the circle through the generator of
`t ↦ exp (i t)`. Its horizontal spaces are the Hermitian complements of the lines `ℂ z`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience,
  1969, Chapter XI, §10, Example 10.5 (the fibration `S²ⁿ⁺¹ → CPⁿ`).
-/

public noncomputable section

open Bundle Function Metric MulOpposite Set
open scoped ContDiff InnerProductSpace Manifold RightActions

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

local notation "ℙI" => (𝓘(ℝ, Fin n → ℂ))
local notation "Eₙ" => EuclideanSpace ℂ (Fin (n + 1))
local notation "Sph" => sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1
local notation "SI" => 𝓡 (2 * n + 1)
local notation "Hopf" => ManifoldTotalSpace Circle (MapFiber (mk n))
local notation "ι₁" => (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))

variable (n) in
/-- The **connection form of the Hopf bundle** `S²ⁿ⁺¹ → CPⁿ`: twice the contact form of the
sphere, `A_z(v) = Im ⟪z, v⟫`, with values in the Lie algebra of the circle. -/
def hopfConnectionForm :
    SmoothForm ((ℙI).prod (𝓡 1)) Hopf (EuclideanSpace ℝ (Fin 1)) 1 :=
  SmoothForm.mapCoeff ι₁ (SmoothForm.mpullback (hopfTotalSpaceDiffeomorph n ∞)
    (hopfTotalSpaceDiffeomorph n ∞).contMDiff
      ((2 : ℝ) • (imInnerSymplecticForm Eₙ).sphereContactForm (2 * n + 1)))

/-- The Hopf connection form is `A(v) = Im ⟪z, v⟫`, read on the sphere. -/
theorem hopfConnectionForm_apply (p : Hopf) (v : TangentSpace ((ℙI).prod (𝓡 1)) p) :
    (hopfConnectionForm n).val p ![v] =
      ι₁ (⟪(hopfTotalSpaceDiffeomorph n ∞ p : Eₙ),
        mvfderiv SI ((↑) : Sph → Eₙ) (hopfTotalSpaceDiffeomorph n ∞ p)
          (mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n ∞) p v)⟫_ℂ).im := by
  rw [hopfConnectionForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  refine congrArg ι₁ ?_
  rw [SmoothForm.mpullback_apply_one]
  change (2 : ℝ) * ((imInnerSymplecticForm Eₙ).sphereContactForm (2 * n + 1)).val _ ![_] = _
  rw [SymplecticForm.sphereContactForm_apply, imInnerSymplecticForm_apply]
  ring

/-- The total-space diffeomorphism carries the fundamental vector fields of the right action on
the Hopf bundle to those of the circle action on the sphere. -/
private theorem mfderiv_hopfTotalSpaceDiffeomorph_rightFundamentalVectorField (p : Hopf)
    (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n ∞) p
        (rightFundamentalVectorField ((ℙI).prod (𝓡 1)) ξ p) =
      fundamentalVectorField SI ξ (hopfTotalSpaceDiffeomorph n ∞ p) := by
  have hfun : (hopfTotalSpaceDiffeomorph n ∞ ∘ fun u : Circle ↦ op u • p) =
      fun u : Circle ↦ u • hopfTotalSpaceDiffeomorph n ∞ p :=
    funext fun u ↦ hopfTotalSpaceDiffeomorph_op_smul u p
  rw [rightFundamentalVectorField_apply, ← mfderiv_comp_apply_of_eq (1 : Circle)
    ((hopfTotalSpaceDiffeomorph n ∞).contMDiff.mdifferentiable (by simp) p)
    (PrincipalBundle.mdifferentiableAt_orbit (n := ∞) (by simp) p 1) (by simp), hfun,
    fundamentalVectorField_apply]

/-- **The Hopf connection form is a connection form.** -/
theorem isConnectionForm_hopfConnectionForm :
    PrincipalBundle.IsConnectionForm (hopfConnectionForm n) := by
  refine ⟨fun p ξ ↦ ?_, fun u p v ↦ ?_⟩
  · rw [hopfConnectionForm_apply, mfderiv_hopfTotalSpaceDiffeomorph_rightFundamentalVectorField,
      mvfderiv_coe_fundamentalVectorField_sphere, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_eq_of_mem_sphere]
    have h := imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv ξ
    rw [imCircleLieAlgebra_apply] at h
    simp only [RCLike.ofReal_one, one_pow, mul_one, h]
    exact circleGroupLieAlgebraEquiv.symm_apply_apply ξ
  · have hfun : (hopfTotalSpaceDiffeomorph n ∞ ∘ fun q : Hopf ↦ op u • q) =
        (fun z : Sph ↦ u • z) ∘ hopfTotalSpaceDiffeomorph n ∞ :=
      funext fun q ↦ hopfTotalSpaceDiffeomorph_op_smul u q
    have hD := (hopfTotalSpaceDiffeomorph n ∞).contMDiff.mdifferentiable (by simp)
    have hu : MDifferentiable SI SI fun z : Sph ↦ u • z :=
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) u).mdifferentiable (by simp)
    have hv : mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n ∞) (op u • p)
        (mfderiv ((ℙI).prod (𝓡 1)) ((ℙI).prod (𝓡 1)) (fun q ↦ op u • q) p v) =
          mfderiv SI SI (fun z : Sph ↦ u • z) (hopfTotalSpaceDiffeomorph n ∞ p)
            (mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n ∞) p v) := by
      rw [← mfderiv_comp_apply_of_eq p (hD _)
        ((contMDiff_const_smul (I := (ℙI).prod (𝓡 1)) (n := ∞) (op u) p).mdifferentiableAt
          (by simp)) rfl, mfderiv_congr hfun]
      exact mfderiv_comp_apply p (hu _) (hD p) v
    have hinv := congrArg (fun α : SmoothForm SI Sph ℝ 1 ↦ α.val (hopfTotalSpaceDiffeomorph n ∞ p)
      ![mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n ∞) p v])
        (SymplecticForm.mpullback_smul_sphereContactForm
          (Ω := imInnerSymplecticForm Eₙ) (d := 2 * n + 1) imInnerSymplecticForm_apply u)
    rw [SmoothForm.mpullback_apply_one, SymplecticForm.sphereContactForm_apply,
      SymplecticForm.sphereContactForm_apply, imInnerSymplecticForm_apply,
      imInnerSymplecticForm_apply] at hinv
    rw [Lie.adjointContinuousLinearMap_eq_id, hopfConnectionForm_apply, hopfConnectionForm_apply,
      hv, hopfTotalSpaceDiffeomorph_op_smul]
    exact congrArg ι₁ (mul_left_cancel₀ (by norm_num) hinv)

end TauCeti.ComplexProjectiveSpace
