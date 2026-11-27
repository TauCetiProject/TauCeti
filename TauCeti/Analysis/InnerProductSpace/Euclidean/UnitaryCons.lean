/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Stabilizing a unitary transformation by a first coordinate

Splitting off the first coordinate identifies `𝕜ⁿ⁺¹` with `𝕜 × 𝕜ⁿ`
(`EuclideanSpace.consEquivL`), orthogonally (`EuclideanSpace.inner_consEquivL`). So a unitary
transformation `U` of `𝕜ⁿ` extends to the unitary transformation `1 ⊕ U` of `𝕜ⁿ⁺¹`, which fixes
the first coordinate and acts by `U` on the others. This file constructs the resulting injective
homomorphism of unitary groups

`EuclideanSpace.unitaryConsHom 𝕜 n : U(𝕜ⁿ) →* U(𝕜ⁿ⁺¹)`.

For `𝕜 = ℝ` it is the stabilization `SO(n) → SO(n + 1)` on unitary operators. It is how a frame of
an oriented three-manifold `Y` becomes a frame of `S¹ × Y` adapted to the circle direction: the
structure group of the frame bundle of `Y` enters that of `S¹ × Y` through it.

## Main definitions

* `EuclideanSpace.unitaryConsHom 𝕜 n`: the homomorphism `U ↦ 1 ⊕ U`.

## Main results

* `EuclideanSpace.unitaryConsHom_apply_consEquivL`,
  `EuclideanSpace.unitaryConsHom_apply_toLp_cons`: `1 ⊕ U` sends `(r, v)` to `(r, U v)`.
* `EuclideanSpace.unitaryConsHom_injective`: the stabilization is injective.
-/

public section

noncomputable section

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The linear isometric automorphism `1 ⊕ U` of `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ` underlying
`EuclideanSpace.unitaryConsHom`. -/
private def consIsometryEquiv
    (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))) :
    EuclideanSpace 𝕜 (Fin (n + 1)) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)) :=
  LinearEquiv.isometryOfInner
    ((consEquivL 𝕜 n).symm.toLinearEquiv ≪≫ₗ
      ((LinearEquiv.refl 𝕜 𝕜).prodCongr (Unitary.linearIsometryEquiv U).toLinearEquiv) ≪≫ₗ
        (consEquivL 𝕜 n).toLinearEquiv)
    fun x y ↦ by
      obtain ⟨z, rfl⟩ := (consEquivL 𝕜 n).surjective x
      obtain ⟨w, rfl⟩ := (consEquivL 𝕜 n).surjective y
      simp [inner_consEquivL]

private theorem consIsometryEquiv_apply_consEquivL
    (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)))
    (z : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    consIsometryEquiv U (consEquivL 𝕜 n z) =
      consEquivL 𝕜 n (z.1, (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) z.2) := by
  simp only [consIsometryEquiv, LinearEquiv.coe_isometryOfInner, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearIsometryEquiv.coe_toLinearEquiv]
  -- `Unitary.linearIsometryEquiv U` applies `U` (`Unitary.coe_linearIsometryEquiv_apply`).
  exact congrArg (fun v ↦ consEquivL 𝕜 n (z.1, v))
    (DFunLike.congr_fun (Unitary.coe_linearIsometryEquiv_apply U) z.2)

variable (𝕜 n) in
/-- **The first-coordinate stabilization of the unitary group**: the homomorphism
`U(𝕜ⁿ) → U(𝕜ⁿ⁺¹)` sending `U` to `1 ⊕ U`, which fixes the first coordinate of `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ`
and acts by `U` on the others (`EuclideanSpace.unitaryConsHom_apply_consEquivL`). -/
def unitaryConsHom :
    unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) →*
      unitary (EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1))) where
  toFun U := Unitary.linearIsometryEquiv.symm (consIsometryEquiv U)
  map_one' := Subtype.ext <| ContinuousLinearMap.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := (consEquivL 𝕜 n).surjective x
    simp [consIsometryEquiv_apply_consEquivL]
  map_mul' U V := Subtype.ext <| ContinuousLinearMap.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := (consEquivL 𝕜 n).surjective x
    simp [consIsometryEquiv_apply_consEquivL]

/-- **`1 ⊕ U` sends `(r, v)` to `(r, U v)`** on `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ`. -/
@[simp]
theorem unitaryConsHom_apply_consEquivL
    (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)))
    (z : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    (unitaryConsHom 𝕜 n U : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)))
        (consEquivL 𝕜 n z) =
      consEquivL 𝕜 n (z.1, (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) z.2) :=
  consIsometryEquiv_apply_consEquivL U z

/-- **`1 ⊕ U` sends `(r, v)` to `(r, U v)`**, in coordinates: it fixes the first coordinate of
`Fin.cons r v` and applies `U` to the remaining ones. -/
@[simp]
theorem unitaryConsHom_apply_toLp_cons
    (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))) (r : 𝕜)
    (v : Fin n → 𝕜) :
    (unitaryConsHom 𝕜 n U : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)))
        (WithLp.toLp 2 (Fin.cons r v)) =
      WithLp.toLp 2 (Fin.cons r (WithLp.ofLp
        ((U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) (WithLp.toLp 2 v)))) := by
  simpa [consEquivL_apply] using unitaryConsHom_apply_consEquivL U (r, WithLp.toLp 2 v)

/-- **The first-coordinate stabilization of the unitary group is injective.** -/
theorem unitaryConsHom_injective : Function.Injective (unitaryConsHom 𝕜 n) := by
  intro U V h
  refine Subtype.ext (ContinuousLinearMap.ext fun v ↦ ?_)
  have := congrArg (fun W : unitary (EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜]
    EuclideanSpace 𝕜 (Fin (n + 1))) ↦ ((consEquivL 𝕜 n).symm
      ((W : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)))
        (consEquivL 𝕜 n (0, v)))).2) h
  simpa using this

end EuclideanSpace
