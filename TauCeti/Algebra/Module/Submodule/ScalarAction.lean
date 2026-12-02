/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Module

/-!
# Central scalar actions on quotients by Artinian submodules

An injective central scalar action stays injective after quotienting by an Artinian submodule.
The descending chain condition ensures that the scalar also acts surjectively on the submodule
being divided out. This allows regularity to pass to subquotients over a noncommutative ring.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- An injective central scalar action induces an injective action on the quotient by an
Artinian submodule. -/
theorem injective_smul_quotient (N : Submodule R M) [IsArtinian R N] {a : R}
    (hcentral : a ∈ Set.center R)
    (ha : Function.Injective (fun x : M ↦ a • x)) :
    Function.Injective (fun x : M ⧸ N ↦ a • x) := by
  have hN : Function.Surjective (fun x : N ↦ a • x) :=
    IsArtinian.surjective_of_injective_endomorphism (Module.End.smulLeft a hcentral)
      (fun x y h ↦ Subtype.ext (ha (congrArg Subtype.val h)))
  apply (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom (M ⧸ N) a)).mpr
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    intro hx
    have hax : a • x ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hx
    obtain ⟨y, hy⟩ := hN ⟨a • x, hax⟩
    have hxy : (y : M) = x := ha (congrArg Subtype.val hy)
    exact (Submodule.Quotient.mk_eq_zero N).mpr (hxy ▸ y.property)

end Submodule

