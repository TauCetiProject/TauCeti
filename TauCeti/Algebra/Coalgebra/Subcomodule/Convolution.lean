/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
public import TauCeti.RepresentationTheory.Irreducible
public import Mathlib.Algebra.Module.Projective
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Simple comodules and the convolution action

Let `C` be a coalgebra that is projective over a commutative ring `R`, for instance any coalgebra
over a field. Stability under every contraction of a coaction is then equivalent to being a
subcomodule. So the subcomodules of a comodule are exactly the subrepresentations of the
multiplicative monoid of the convolution dual
(`TauCeti.Subcomodule.convolutionSubrepresentationOrderIso`), and over a field a comodule is
simple if and only if it is irreducible as such a representation
(`TauCeti.Comodule.isIrreducible_convolutionAction_iff`).

This uses the full linear dual of the coalgebra, rather than only rational points of
an affine group. It applies to arbitrary projective coalgebras and includes nonreduced group
schemes.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Subcomodule

open Comodule

variable {R C M : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C] [Module.Projective R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- The subcomodules of a comodule over a projective coalgebra are the subrepresentations of the
multiplicative monoid of the convolution dual, with the same underlying submodules. -/
def convolutionSubrepresentationOrderIso :
    Subcomodule R C M ≃o
      Subrepresentation
        (convolutionAction (R := R) (C := C) (M := M) : WithConv (C →ₗ[R] R) →* Module.End R M)
        where
  toFun N :=
    { toSubmodule := N.toSubmodule
      apply_mem_toSubmodule := fun g v hv ↦ by
        simp only [AlgHom.coe_toMonoidHom, convolutionAction_apply,
          LinearMap.tensorComponent_def, LinearMap.comp_apply]
        exact N.rid_lTensor_coact_mem g.ofConv hv }
  invFun S := ofSubmodule S.toSubmodule fun m hm ↦
    (S.toSubmodule.tensor_mem_range_iff_forall_tensorComponent_mem (coact (C := C) m)).mpr
      fun f ↦ by
        simpa only [AlgHom.coe_toMonoidHom, convolutionAction_apply, WithConv.ofConv_toConv] using
          S.apply_mem_toSubmodule (WithConv.toConv f) hm
  left_inv _ := ext fun _ ↦ Iff.rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

/-- The subrepresentation of a subcomodule has the same underlying submodule. -/
@[simp]
theorem convolutionSubrepresentationOrderIso_toSubmodule (N : Subcomodule R C M) :
    (convolutionSubrepresentationOrderIso N).toSubmodule = N.toSubmodule :=
  (rfl)

/-- The subcomodule of a subrepresentation of the convolution dual has the same underlying
submodule. -/
@[simp]
theorem convolutionSubrepresentationOrderIso_symm_toSubmodule
    (S : Subrepresentation
      (convolutionAction (R := R) (C := C) (M := M) : WithConv (C →ₗ[R] R) →* Module.End R M)) :
    (convolutionSubrepresentationOrderIso.symm S).toSubmodule = S.toSubmodule :=
  (rfl)

end Subcomodule

namespace Comodule

variable {k C M : Type*} [Field k]
  [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M]

/-- A comodule over a field is irreducible under the multiplicative monoid of its convolution dual
if and only if it is simple. -/
theorem isIrreducible_convolutionAction_iff :
    Representation.IsIrreducible
        (convolutionAction (R := k) (C := C) (M := M) : WithConv (C →ₗ[k] k) →* Module.End k M) ↔
      IsSimpleOrder (Subcomodule k C M) :=
  Subcomodule.convolutionSubrepresentationOrderIso.isSimpleOrder_iff.symm

/-- A simple comodule is irreducible under the multiplicative monoid of its convolution dual. -/
theorem isIrreducible_convolutionAction [IsSimpleOrder (Subcomodule k C M)] :
    Representation.IsIrreducible
      (convolutionAction (R := k) (C := C) (M := M) : WithConv (C →ₗ[k] k) →* Module.End k M) :=
  isIrreducible_convolutionAction_iff.mpr inferInstance

end Comodule

end TauCeti
