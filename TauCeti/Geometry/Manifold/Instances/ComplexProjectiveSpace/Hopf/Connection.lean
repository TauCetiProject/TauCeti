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
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Geometry.Lie.Adjoint.Basic
import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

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

/-- The Hopf connection form is twice the sphere contact form pulled back along the total-space
diffeomorphism and read in the Lie algebra of the circle. -/
theorem hopfConnectionForm_def :
    hopfConnectionForm n =
      SmoothForm.mapCoeff ι₁ (SmoothForm.mpullback (hopfTotalSpaceDiffeomorph n ∞)
        (hopfTotalSpaceDiffeomorph n ∞).contMDiff
          ((2 : ℝ) • (imInnerSymplecticForm Eₙ).sphereContactForm (2 * n + 1))) :=
  (rfl)

/-- Evaluate the pullback and coefficient map in the Hopf connection form. -/
private theorem hopfConnectionForm_val_apply (p : Hopf)
    (v : TangentSpace ((ℙI).prod (𝓡 1)) p) :
    (hopfConnectionForm n).val p ![v] =
      ι₁ (2 * ((imInnerSymplecticForm Eₙ).sphereContactForm (2 * n + 1)).val
        (hopfTotalSpaceDiffeomorph n ∞ p)
        ![mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n ∞) p v]) := by
  rw [hopfConnectionForm_def, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothForm.mpullback_apply_one, Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply,
    smul_eq_mul]

/-- The Hopf connection form is `A(v) = Im ⟪z, v⟫`, read on the sphere. -/
@[simp]
theorem hopfConnectionForm_apply (p : Hopf) (v : TangentSpace ((ℙI).prod (𝓡 1)) p) :
    (hopfConnectionForm n).val p ![v] =
      ι₁ (⟪(hopfTotalSpaceDiffeomorph n ∞ p : Eₙ),
        mvfderiv SI ((↑) : Sph → Eₙ) (hopfTotalSpaceDiffeomorph n ∞ p)
          (mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n ∞) p v)⟫_ℂ).im := by
  rw [hopfConnectionForm_val_apply]
  refine congrArg ι₁ ?_
  rw [SymplecticForm.sphereContactForm_apply, imInnerSymplecticForm_apply]
  ring

/-- A tangent vector is horizontal for the Hopf connection exactly when its image in the
ambient complex space is Hermitian-orthogonal to the point of the unit sphere. -/
theorem hopfConnectionForm_apply_eq_zero_iff (p : Hopf)
    (v : TangentSpace ((ℙI).prod (𝓡 1)) p) :
    (hopfConnectionForm n).val p ![v] = 0 ↔
      ⟪(hopfTotalSpaceDiffeomorph n ∞ p : Eₙ),
        mvfderiv SI ((↑) : Sph → Eₙ) (hopfTotalSpaceDiffeomorph n ∞ p)
          (mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n ∞) p v)⟫_ℂ = 0 := by
  let z := hopfTotalSpaceDiffeomorph n ∞ p
  let w := mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n ∞) p v
  have hre : (⟪(z : Eₙ), mvfderiv SI ((↑) : Sph → Eₙ) z w⟫_ℂ).re = 0 := by
    rw [← EuclideanSpace.real_inner_eq_re_inner, inner_coe_mvfderiv_subtypeVal_sphere]
  rw [hopfConnectionForm_apply]
  constructor
  · intro h
    have him : (⟪(z : Eₙ), mvfderiv SI ((↑) : Sph → Eₙ) z w⟫_ℂ).im = 0 :=
      circleGroupLieAlgebraEquiv.symm.injective (h.trans (map_zero ι₁).symm)
    exact Complex.ext (hre.trans Complex.zero_re.symm) (him.trans Complex.zero_im.symm)
  · intro h
    rw [h, Complex.zero_im, map_zero]

/-- **The Hopf connection form is a connection form.** -/
theorem isConnectionForm_hopfConnectionForm :
    PrincipalBundle.IsConnectionForm (hopfConnectionForm n) := by
  refine ⟨fun p ξ ↦ ?_, fun u p v ↦ ?_⟩
  · rw [hopfConnectionForm_val_apply,
      mfderiv_hopfTotalSpaceDiffeomorph_rightFundamentalVectorField (r := ∞),
      SymplecticForm.sphereContactForm_apply_of_mvfderiv_eq_smul
        imInnerSymplecticForm_apply (mvfderiv_coe_fundamentalVectorField_sphere ξ _)]
    have hx : (2 : ℝ) *
        ((mvfderiv (𝓡 1) (fun u : Circle ↦ (u : ℂ)) 1 ξ).im / 2) =
          circleGroupLieAlgebraEquiv ξ := by
      rw [← imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv, imCircleLieAlgebra_apply]
      ring
    -- The form coefficient and Lie algebra use definitionally equal model spaces. Compose the
    -- equalities as proof terms rather than asking calc to synthesize Trans between those types.
    exact (congrArg ι₁ hx).trans (circleGroupLieAlgebraEquiv.symm_apply_apply ξ)
  · have hfun : (hopfTotalSpaceDiffeomorph n ∞ ∘ fun q : Hopf ↦ op u • q) =
        (fun z : Sph ↦ u • z) ∘ hopfTotalSpaceDiffeomorph n ∞ :=
      funext fun q ↦ hopfTotalSpaceDiffeomorph_op_smul u q
    have hpull : SmoothForm.mpullback (fun q : Hopf ↦ op u • q)
        (contMDiff_const_smul (op u)) (hopfConnectionForm n) = hopfConnectionForm n := by
      rw [hopfConnectionForm_def, SmoothForm.mpullback_mapCoeff,
        SmoothForm.mpullback_mpullback_of_comp_eq _ _
          (hopfTotalSpaceDiffeomorph n ∞).contMDiff
          (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) u) hfun,
        map_smul, SymplecticForm.mpullback_smul_sphereContactForm imInnerSymplecticForm_apply u]
    have h := congrArg
      (fun A : SmoothForm ((ℙI).prod (𝓡 1)) Hopf (EuclideanSpace ℝ (Fin 1)) 1 ↦ A.val p ![v])
      hpull
    rw [SmoothForm.mpullback_apply_one] at h
    rw [Lie.adjointContinuousLinearMap_eq_id]
    -- The target carries a Lie-algebra coefficient, definitionally the trivial fibre. The
    -- identity evaluation lemma is applied as a term since rewriting sees distinct wrappers.
    exact h.trans (ContinuousLinearMap.id_apply (R₁ := ℝ)
      (M₁ := GroupLieAlgebra (𝓡 1) Circle) ((hopfConnectionForm n).val p ![v])).symm

end TauCeti.ComplexProjectiveSpace
