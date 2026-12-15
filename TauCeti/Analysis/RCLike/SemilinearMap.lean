/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Semilinear maps over continuous homomorphisms of `RCLike` fields

A continuous ring homomorphism `σ` between `RCLike` fields fixes the real scalars, so a semilinear
map `E : X →ₛₗ[σ] Y` is real-linear, for any real structures on `X` and `Y` compatible with the
scalar ones (`LinearMap.toRealLinearMap`). Unlike `AddMonoidHom.toRealLinearMap`, this needs the
continuity of `σ` only, not that of `E`. Over `ℂ`, it applies to linear and conjugate-linear
maps alike.
-/

public section

namespace LinearMap

variable {𝕜 𝕜₂ X Y : Type*} [RCLike 𝕜] [RCLike 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
  [AddCommMonoid X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
  [AddCommMonoid Y] [Module 𝕜₂ Y] [Module ℝ Y] [IsScalarTower ℝ 𝕜₂ Y]

/-- A semilinear map over a continuous ring homomorphism `σ` of `RCLike` fields, viewed as a
real-linear map: `σ` fixes the real scalars. -/
@[expose] def toRealLinearMap (E : X →ₛₗ[σ] Y) (hσ : Continuous σ) : X →ₗ[ℝ] Y where
  toFun := E
  map_add' := E.map_add
  map_smul' r x := by
    rw [RingHom.id_apply, ← algebraMap_smul 𝕜 r x, map_smulₛₗ, ← algebraMap_smul 𝕜₂ r (E x),
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_real_smul σ hσ,
      map_one]

@[simp]
theorem coe_toRealLinearMap (E : X →ₛₗ[σ] Y) (hσ : Continuous σ) :
    ⇑(E.toRealLinearMap hσ) = E :=
  rfl

end LinearMap
