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
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module

/-!
# Simple comodules and the convolution action

Let `C` be a coalgebra that is projective over a commutative ring `R`, for instance any coalgebra
over a field. Stability under every contraction of a coaction is then equivalent to being a
subcomodule (`TauCeti.Subcomodule.convolutionSubmoduleOrderIso`). So the subcomodules of a comodule
are exactly the subrepresentations of the multiplicative monoid of the convolution dual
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

attribute [local instance] convolutionModule in
/-- The subcomodules of a comodule over a projective coalgebra are the subrepresentations of the
multiplicative monoid of the convolution dual, with the same underlying submodules. Both directions
pass through the submodules for the convolution-dual action
(`TauCeti.Subcomodule.toConvolutionSubmodule` and `Submodule.toSubcomodule`). -/
noncomputable def convolutionSubrepresentationOrderIso :
    Subcomodule R C M ≃o
      Subrepresentation
        (convolutionAction (R := R) (C := C) (M := M) : WithConv (C →ₗ[R] R) →* Module.End R M)
        where
  toFun N :=
    { toSubmodule := N.toSubmodule
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [AlgHom.coe_toMonoidHom, convolutionAction_apply, ← convolutionModule_smul]
        exact (N.mem_toConvolutionSubmodule _).mp
          (N.toConvolutionSubmodule.smul_mem g ((N.mem_toConvolutionSubmodule v).mpr hv)) }
  invFun S := Submodule.toSubcomodule
    { S.toSubmodule with
      smul_mem' := fun g v hv ↦ by
        rw [convolutionModule_smul, ← convolutionAction_apply]
        exact S.apply_mem_toSubmodule g hv }
  left_inv _ := ext fun m ↦ Submodule.mem_toSubcomodule _ m
  right_inv _ := SetLike.ext fun m ↦ Submodule.mem_toSubcomodule _ m
  map_rel_iff' := Iff.rfl

/-- The subrepresentation of a subcomodule has the same underlying submodule. -/
@[simp]
theorem convolutionSubrepresentationOrderIso_toSubmodule (N : Subcomodule R C M) :
    (convolutionSubrepresentationOrderIso N).toSubmodule = N.toSubmodule :=
  (rfl)

/-- Passing a subcomodule to the subrepresentations of the convolution dual does not change
membership. -/
@[simp]
theorem mem_convolutionSubrepresentationOrderIso (N : Subcomodule R C M) (m : M) :
    m ∈ convolutionSubrepresentationOrderIso N ↔ m ∈ N :=
  Iff.rfl

end Subcomodule

end TauCeti

namespace Subrepresentation

open TauCeti Comodule

variable {R C M : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C] [Module.Projective R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- Passing a subrepresentation of the convolution dual to the subcomodules does not change
membership. -/
@[simp]
theorem mem_convolutionSubrepresentationOrderIso_symm
    (S : Subrepresentation
      (convolutionAction (R := R) (C := C) (M := M) : WithConv (C →ₗ[R] R) →* Module.End R M))
    (m : M) : m ∈ Subcomodule.convolutionSubrepresentationOrderIso.symm S ↔ m ∈ S :=
  Submodule.mem_toSubcomodule _ m

/-- The subcomodule of a subrepresentation of the convolution dual has the same underlying
submodule. -/
@[simp]
theorem convolutionSubrepresentationOrderIso_symm_toSubmodule
    (S : Subrepresentation
      (convolutionAction (R := R) (C := C) (M := M) : WithConv (C →ₗ[R] R) →* Module.End R M)) :
    (Subcomodule.convolutionSubrepresentationOrderIso.symm S).toSubmodule = S.toSubmodule :=
  Submodule.ext fun m ↦ S.mem_convolutionSubrepresentationOrderIso_symm m

end Subrepresentation

namespace TauCeti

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
