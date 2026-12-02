/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Basic

/-!
# A morphism of DG algebras as a morphism of right DG modules

A differential graded algebra is a right DG module over itself
(`TauCeti.IsDGAlgebra.isDGRightModule`). A morphism of DG algebras `f : A → B` is then a morphism
of right DG `A`-modules from `A` to `B` restricted along `f` (`TauCeti.DGAlgHom.toRestrictScalars`),
since `f (a * a') = f a * f a'`.

Through this morphism, coefficients in `A` and in `f^* B` compare the twisted complex of a
twisting cocycle `m` over `A` with the twisted complex of its image `f ∘ m` over `B`: a
quasi-isomorphism `f` of DG algebras makes the free module of a semi-free cocycle and that of its
image quasi-isomorphic.

## Main definitions

* `TauCeti.DGAlgHom.toRestrictScalars`: a morphism of DG algebras `A → B` as a morphism of right DG
  `A`-modules `A → f^* B`.

## References

* B. Keller, *Deriving DG categories*, Sections 2 and 6.
-/

public section

namespace TauCeti

universe uR uA uB

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}

namespace DGAlgHom

variable (f : DGAlgHom hA hB)

/-- A morphism of DG algebras `f : A → B` as a morphism of right DG `A`-modules, from `A` acting
on itself by right multiplication to `B` acting on itself and restricted along `f`:
`f (a * a') = f a * f a'`. -/
noncomputable def toRestrictScalars :
    DGRightModuleHom hA.isDGRightModule (hB.isDGRightModule.restrictScalars f) where
  toFun a := DGRightModule.RestrictScalars.mk (f a)
  map_add' a a' := DGRightModule.RestrictScalars.ext (map_add f a a')
  map_smul' a a' := DGRightModule.RestrictScalars.ext <| by
    induction a using MulOpposite.rec' with
    | _ a =>
      rw [RingHom.id_apply, DGRightModule.RestrictScalars.val_op_smul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        MulOpposite.unop_op, map_mul]
  map_mem' hx := by
    rw [IsDGRightModule.mem_restrictScalarsGrading_iff,
      DGRightModule.RestrictScalars.linearEquiv_apply]
    exact Graded.map_mem f hx
  map_d' a := DGRightModule.RestrictScalars.ext <| by
    rw [IsDGRightModule.val_restrictScalarsDifferential]
    exact f.map_d a

@[simp]
theorem val_toRestrictScalars (a : A) : (f.toRestrictScalars a).val = f a :=
  (rfl)

end DGAlgHom

end TauCeti
