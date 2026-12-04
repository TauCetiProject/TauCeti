/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Complex conjugation of `CPⁿ` reverses the Fubini–Study form

Coordinatewise conjugation `x ↦ conj x` of `ℂⁿ⁺¹` is a real linear isometry that carries complex
lines to complex lines, since `c x ↦ conj c • conj x`. So it descends to an involution of complex
projective space, **complex conjugation** `[x] ↦ [conj x]`
(`TauCeti.ComplexProjectiveSpace.conjugation`), which in homogeneous coordinates conjugates every
coordinate (`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_conjugation_mk`).

* **Smoothness.** On the unit sphere `S²ⁿ⁺¹` conjugation is the restriction of a real linear
  isometry, hence smooth, and the Hopf projection `mk : S²ⁿ⁺¹ → CPⁿ` is a surjective submersion
  intertwining the two maps. So conjugation is a smooth involution of `CPⁿ`
  (`TauCeti.ComplexProjectiveSpace.contMDiff_conjugation`,
  `TauCeti.ComplexProjectiveSpace.conjugation_conjugation`).
* **The Fubini–Study form changes sign.** Conjugation reverses the Hermitian inner product,
  `⟪conj x, conj y⟫_ℂ = conj ⟪x, y⟫_ℂ`, so it multiplies the symplectic form `Im ⟪·, ·⟫_ℂ` of `ℂⁿ⁺¹`
  by `-1`. The Fubini–Study form is characterized by its pullback `π⁻¹ Im ⟪·, ·⟫_ℂ` to the sphere
  (`TauCeti.ComplexProjectiveSpace.eq_fubiniStudyForm_iff`), so conjugation pulls it back to its
  negative: `conjugation^* ω_FS = -ω_FS`
  (`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`). Conjugation is an
  antisymplectic involution of `(CPⁿ, ω_FS)`, unlike the unitary maps, which preserve `ω_FS`
  (`TauCeti.ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm`).

A map of a Grassmannian built from the Hermitian structure can be antiholomorphic, and composing
with conjugation corrects this: the Plücker point of the plane `L^⊥` of `ℂ³` is the conjugate of
`L`. This is how conjugation enters the comparison of the coadjoint orbit of rank-two projectors
of `U(3)` with the Plücker pullback of the Fubini–Study form, in
`TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Plucker`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.conjugation n`: complex conjugation `[x] ↦ [conj x]` of `CPⁿ`.

## Main results

* `TauCeti.ComplexProjectiveSpace.conjugation_mk`,
  `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_conjugation_mk`: conjugation on the
  class of a unit vector and in homogeneous coordinates.
* `TauCeti.ComplexProjectiveSpace.conjugation_conjugation`: conjugation is an involution.
* `TauCeti.ComplexProjectiveSpace.conjugation_basePoint`: it fixes the base point `[e₀]`.
* `TauCeti.ComplexProjectiveSpace.contMDiff_conjugation`: it is smooth.
* `TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`: it pulls the
  Fubini–Study form back to its negative.
-/

public section

noncomputable section

open Function Metric
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### Conjugation on the sphere -/

variable (n) in
/-- Coordinatewise conjugation of `ℂⁿ⁺¹`, the conjugation of the standard orthonormal basis, read
as a real linear isometry so that it acts on the unit sphere. -/
private def realConj : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation.toIsometryEquiv.toRealLinearIsometryEquiv

private theorem realConj_apply (x : EuclideanSpace ℂ (Fin (n + 1))) :
    realConj n x = (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation x := by
  simp [realConj]

/-- Conjugation carries unit multiples to conjugate unit multiples, `c x ↦ conj c • conj x`. -/
private theorem realConj_smul_smul (c : sphere (0 : ℂ) 1)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    realConj n • (c • x) =
      (⟨starRingEnd ℂ c, by simp⟩ : sphere (0 : ℂ) 1) • (realConj n • x) :=
  Subtype.ext <| by
    simp only [LinearIsometryEquiv.coe_smul_unitSphere, Sphere.coe_sphere_smul, realConj_apply,
      LinearIsometryEquiv.map_smulₛₗ]

/-! ### Conjugation of `CPⁿ` -/

variable (n) in
/-- **Complex conjugation of `CPⁿ`**, `[x] ↦ [conj x]`: the descent of coordinatewise conjugation
of the unit sphere `S²ⁿ⁺¹ ⊂ ℂⁿ⁺¹`, which carries unit multiples `c x` to unit multiples
`conj c • conj x`. It is a smooth involution
(`TauCeti.ComplexProjectiveSpace.contMDiff_conjugation`,
`TauCeti.ComplexProjectiveSpace.conjugation_conjugation`) reversing the Fubini–Study form
(`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`). -/
def conjugation : ComplexProjectiveSpace n → ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.lift n (fun x ↦ mk n (realConj n • x)) fun c x ↦ by
    rw [realConj_smul_smul, mk_smul]

/-- Conjugation lifts along the Hopf projection to the action of `realConj` on the sphere. -/
private theorem conjugation_mk_eq_mk_smul (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    conjugation n (mk n x) = mk n (realConj n • x) :=
  ComplexProjectiveSpace.lift_mk n _ _ x

/-- **Conjugation on the class of a unit vector** `x` is the class of the conjugate unit vector
`conj x`, the conjugation of `x` in the standard orthonormal basis. -/
@[simp]
theorem conjugation_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    conjugation n (mk n x) =
      mk n ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation x, by simp⟩ := by
  rw [conjugation_mk_eq_mk_smul]
  exact congrArg (mk n) (Subtype.ext (by rw [LinearIsometryEquiv.coe_smul_unitSphere,
    realConj_apply]))

/-- **Conjugation in homogeneous coordinates**: `[x₀ : ⋯ : xₙ] ↦ [conj x₀ : ⋯ : conj xₙ]`, read
through the homeomorphism `CPⁿ ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)`. -/
theorem homeomorphProjectivization_conjugation_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    homeomorphProjectivization n (conjugation n (mk n x)) =
      Projectivization.mk ℂ (star (WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1)))))
        (star_ne_zero.2 ((WithLp.ofLp_eq_zero _).not.2
          (ne_zero_of_mem_sphere one_ne_zero x))) := by
  rw [conjugation_mk, homeomorphProjectivization_mk]
  congr 1
  ext i
  rw [← EuclideanSpace.basisFun_inner, OrthonormalBasis.inner_conjugation,
    EuclideanSpace.basisFun_inner]
  rfl

/-- **Conjugation is an involution** of `CPⁿ`. -/
@[simp]
theorem conjugation_conjugation (x : ComplexProjectiveSpace n) :
    conjugation n (conjugation n x) = x := by
  induction x using ComplexProjectiveSpace.inductionOn with | h x => ?_
  rw [conjugation_mk, conjugation_mk]
  exact congrArg (mk n) (Subtype.ext (OrthonormalBasis.conjugation_conjugation _ _))

/-- Conjugation of `CPⁿ` is involutive. -/
theorem conjugation_involutive : Involutive (conjugation n) :=
  conjugation_conjugation

/-- **Conjugation fixes the base point** `[e₀]`, whose coordinates are real. -/
@[simp]
theorem conjugation_basePoint : conjugation n (basePoint n) = basePoint n := by
  rw [basePoint_def, conjugation_mk]
  exact congrArg (mk n) (Subtype.ext (by
    simpa [EuclideanSpace.basisFun_apply] using
      OrthonormalBasis.conjugation_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℂ) 0))

/-! ### Smoothness and the Fubini–Study form -/

/-- **Conjugation of `CPⁿ` is smooth**: it lifts along the surjective submersion `mk` to the
restriction of a real linear isometry to the sphere. -/
theorem contMDiff_conjugation {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) r (conjugation n) :=
  ((isSubmersion_mk r).contMDiff_comp_iff (mk_surjective n) le_rfl).1 <|
    ((contMDiff_mk r).comp (contMDiff_const_smul (realConj n))).congr fun x ↦
      conjugation_mk_eq_mk_smul x

/-- **Conjugation reverses the Fubini–Study form**: `conjugation^* ω_FS = -ω_FS`, so conjugation is
an antisymplectic involution of `(CPⁿ, ω_FS)`. It reverses the Hermitian inner product of `ℂⁿ⁺¹`, so
it multiplies the restriction of `Im ⟪·, ·⟫_ℂ` to the sphere, which is `π` times the pullback of
`ω_FS`, by `-1`. -/
@[simp]
theorem mpullback_conjugation_fubiniStudyForm :
    SmoothForm.mpullback (conjugation n) contMDiff_conjugation (fubiniStudyForm n) =
      -fubiniStudyForm n := by
  have hL (u w : EuclideanSpace ℂ (Fin (n + 1))) :
      (⟪realConj n u, realConj n w⟫_ℂ).im = -1 * (⟪u, w⟫_ℂ).im := by
    rw [realConj_apply, realConj_apply, OrthonormalBasis.inner_conjugation_conjugation,
      Complex.conj_im, neg_one_mul]
  refine neg_eq_iff_eq_neg.1 (eq_fubiniStudyForm_iff.2 ?_)
  rw [map_neg, SmoothForm.mpullback_mpullback_of_comp_eq (contMDiff_mk ∞) contMDiff_conjugation
      (contMDiff_const_smul (realConj n)) (contMDiff_mk ∞) (funext conjugation_mk_eq_mk_smul),
    mpullback_mk_fubiniStudyForm, map_smul,
    mpullback_mpullback_coe_sphere_of_im_inner_map_map_eq_mul _
      ((realConj n).toContinuousLinearEquiv : EuclideanSpace ℂ (Fin (n + 1)) →L[ℝ] _) (-1) hL
      (LinearIsometryEquiv.coe_smul_unitSphere _)]
  module

end TauCeti.ComplexProjectiveSpace
