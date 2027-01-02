/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Block.Slopes
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# The semilinear action of `GL_n` on its standard representation

Let `σ` be an endomorphism of an `R`-algebra `A`. A point `b` of `GL_n` with values in `A`, preceded
by `σ` on the scalars, acts `σ`-semilinearly on the scalar extension `A ⊗[R] Rⁿ` of the standard
representation (`TauCeti.Comodule.semilinearEndOfPoint`). In coordinates this is the map
`x ↦ b σ(x)` of the matrix `b`.

## Main results

* `TauCeti.GeneralLinear.piScalarRight_semilinearEndOfPoint`: the semilinear action of a point on
  the standard representation in terms of its matrix.
* `TauCeti.GeneralLinear.hasNewtonSlopes_semilinearEndOfPoint_iff`: over a field, the two maps have
  the same Newton slopes.
* `TauCeti.GeneralLinear.hasBlockSlopes_semilinearEndOfPoint_iff`: over a field, the two maps have
  the same block slopes.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} {A : Type*} [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

attribute [local instance] standardComodule

/-- **The semilinear action on the standard representation.** Under `A ⊗[R] Rⁿ ≃ Aⁿ`, the
`σ`-semilinear endomorphism attached to a point `b` of `GL_n` and the standard representation is the
map `x ↦ b σ(x)` of the matrix of `b`. -/
theorem piScalarRight_semilinearEndOfPoint (σ : A →ₐ[R] A)
    (b : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) (x : A ⊗[R] (Fin n → R)) :
    TensorProduct.piScalarRight R A A (Fin n) (Comodule.semilinearEndOfPoint (Fin n → R) σ b x) =
      Matrix.mulVecSemilinear (σ : A →+* A) (pointToGeneralLinear n b)
        (TensorProduct.piScalarRight R A A (Fin n) x) := by
  rw [Comodule.semilinearEndOfPoint_apply, piScalarRight_endOfPoint,
    TensorProduct.piScalarRight_rTensor A, Matrix.mulVecSemilinear_apply]
  simp only [AlgHom.coe_toLinearMap, RingHom.coe_coe]

/-- The semilinear endomorphism attached to a point `b` of `GL_n` over a field and the standard
representation has the same Newton slopes as the map `x ↦ b σ(x)` of the matrix of `b`. -/
theorem hasNewtonSlopes_semilinearEndOfPoint_iff {L : Type*} [Field L] [Algebra R L]
    {σ : L →ₐ[R] L} {b : WithConv (coordinateHopfAlgebra R n →ₐ[R] L)} {π : L} {ι : Type*}
    {s : ι → ℚ} :
    (Comodule.semilinearEndOfPoint (Fin n → R) σ b).HasNewtonSlopes π s ↔
      (Matrix.mulVecSemilinear (σ : L →+* L) (pointToGeneralLinear n b :
        Matrix (Fin n) (Fin n) L)).HasNewtonSlopes π s := by
  have key := piScalarRight_semilinearEndOfPoint n σ b
  refine ⟨fun h ↦ h.of_linearEquiv (TensorProduct.piScalarRight R L L (Fin n)) key, fun h ↦
    h.of_linearEquiv (TensorProduct.piScalarRight R L L (Fin n)).symm fun x ↦ ?_⟩
  rw [LinearEquiv.symm_apply_eq, key, LinearEquiv.apply_symm_apply]

/-- The semilinear endomorphism attached to a point `b` of `GL_n` over a field and the standard
representation has the same block slopes as the map `x ↦ b σ(x)` of the matrix of `b`. -/
theorem hasBlockSlopes_semilinearEndOfPoint_iff {L : Type*} [Field L] [Algebra R L]
    {σ : L →ₐ[R] L} {b : WithConv (coordinateHopfAlgebra R n →ₐ[R] L)} {π : L} {S : Multiset ℚ} :
    (Comodule.semilinearEndOfPoint (Fin n → R) σ b).HasBlockSlopes π S ↔
      (Matrix.mulVecSemilinear (σ : L →+* L) (pointToGeneralLinear n b :
        Matrix (Fin n) (Fin n) L)).HasBlockSlopes π S := by
  have key := piScalarRight_semilinearEndOfPoint n σ b
  refine ⟨fun h ↦ h.of_linearEquiv (TensorProduct.piScalarRight R L L (Fin n)) key, fun h ↦
    h.of_linearEquiv (TensorProduct.piScalarRight R L L (Fin n)).symm fun x ↦ ?_⟩
  rw [LinearEquiv.symm_apply_eq, key, LinearEquiv.apply_symm_apply]

end TauCeti.GeneralLinear
