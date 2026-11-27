/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.CornerBlock

/-!
# Stabilizing a unitary transformation by a first coordinate

Splitting off the first coordinate identifies `𝕜ⁿ⁺¹` with `𝕜 × 𝕜ⁿ`
(`EuclideanSpace.consEquivL`), orthogonally (`EuclideanSpace.inner_consEquivL`). So a unitary
transformation `U` of `𝕜ⁿ` extends to the unitary transformation `1 ⊕ U` of `𝕜ⁿ⁺¹`, which fixes
the first coordinate and acts by `U` on the others. This file constructs the resulting injective
homomorphism of unitary groups

`EuclideanSpace.unitaryConsHom 𝕜 n : U(𝕜ⁿ) →* U(𝕜ⁿ⁺¹)`,

the block-diagonal embedding `B ↦ diag(1, B)` of unitary matrices (`Matrix.unitaryOneBlockSucc`)
read on operators through `Matrix.toEuclideanCLM`.

For `𝕜 = ℝ` it is the stabilization `O(n) → O(n + 1)` of orthogonal groups on unitary operators,
which restricts to `SO(n) → SO(n + 1)`. It is how a frame of an oriented three-manifold `Y` becomes
a frame of `S¹ × Y` adapted to the circle direction: the structure group of the frame bundle of `Y`
enters that of `S¹ × Y` through it.

## Main definitions

* `EuclideanSpace.unitaryConsHom 𝕜 n`: the homomorphism `U ↦ 1 ⊕ U`.

## Main results

* `EuclideanSpace.coe_unitaryConsHom`: `1 ⊕ U` is the operator of the matrix `diag(1, B)`.
* `EuclideanSpace.unitaryConsHom_apply_consEquivL`,
  `EuclideanSpace.unitaryConsHom_apply_toLp_cons`: `1 ⊕ U` sends `(r, v)` to `(r, U v)`.
* `EuclideanSpace.unitaryConsHom_injective`: the stabilization is injective.
-/

public section

noncomputable section

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The star monoid isomorphism between square matrices and operators on `𝕜ⁿ`
(`Matrix.toEuclideanCLM`), which `EuclideanSpace.unitaryConsHom` uses to move unitary operators to
unitary matrices and back. -/
private def toEuclideanCLMStarMulEquiv (m : ℕ) :
    Matrix (Fin m) (Fin m) 𝕜 ≃⋆* (EuclideanSpace 𝕜 (Fin m) →L[𝕜] EuclideanSpace 𝕜 (Fin m)) :=
  { (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := 𝕜)).toRingEquiv.toMulEquiv with
    map_star' := map_star (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := 𝕜)) }

variable (𝕜 n) in
/-- **The first-coordinate stabilization of the unitary group**: the homomorphism
`U(𝕜ⁿ) → U(𝕜ⁿ⁺¹)` sending `U` to `1 ⊕ U`, which fixes the first coordinate of `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ`
and acts by `U` on the others (`EuclideanSpace.unitaryConsHom_apply_consEquivL`). It is the
block-diagonal embedding `B ↦ diag(1, B)` of unitary matrices (`Matrix.unitaryOneBlockSucc`), read
on operators through `Matrix.toEuclideanCLM`. -/
def unitaryConsHom :
    unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) →*
      unitary (EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1))) :=
  (Unitary.mapEquiv (toEuclideanCLMStarMulEquiv (n + 1))).toMulEquiv.toMonoidHom.comp
    ((Matrix.unitaryOneBlockSucc 𝕜 n).comp
      (Unitary.mapEquiv (toEuclideanCLMStarMulEquiv n).symm).toMulEquiv.toMonoidHom)

/-- The operator `1 ⊕ U` is the operator of the block-diagonal matrix `diag(1, B)`, where `B` is
the matrix of `U`. -/
theorem coe_unitaryConsHom
    (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))) :
    (unitaryConsHom 𝕜 n U : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1))) =
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := 𝕜) (Matrix.cornerBlockSucc 1
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).symm
          (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)))) := by
  change (Unitary.map (toEuclideanCLMStarMulEquiv (n + 1)).toStarMonoidHom
    (Matrix.unitaryOneBlockSucc 𝕜 n
      (Unitary.map (toEuclideanCLMStarMulEquiv n).symm.toStarMonoidHom U))).val = _
  rw [Unitary.coe_map, Matrix.coe_unitaryOneBlockSucc, Unitary.coe_map]
  rfl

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
  set B := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).symm
    (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))
  have hU : (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) B :=
    (Matrix.toEuclideanCLM.apply_symm_apply _).symm
  rw [coe_unitaryConsHom, Matrix.toEuclideanCLM_toLp, hU, Matrix.toEuclideanCLM_toLp,
    WithLp.ofLp_toLp]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- **`1 ⊕ U` sends `(r, v)` to `(r, U v)`** on `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ`. -/
@[simp]
theorem unitaryConsHom_apply_consEquivL
    (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)))
    (z : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    (unitaryConsHom 𝕜 n U : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)))
        (consEquivL 𝕜 n z) =
      consEquivL 𝕜 n (z.1, (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) z.2) := by
  simp [consEquivL_apply]

/-- **The first-coordinate stabilization of the unitary group is injective**, as the block-diagonal
embedding `Matrix.unitaryOneBlockSucc` is. -/
theorem unitaryConsHom_injective : Function.Injective (unitaryConsHom 𝕜 n) :=
  (Unitary.mapEquiv _).injective.comp <|
    (Matrix.unitaryOneBlockSucc_injective).comp (Unitary.mapEquiv _).injective

end EuclideanSpace
