/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Isom

/-!
# The groupoid of isomorphisms of a morphism of presheaves is its kernel pair

The groupoid of isomorphisms `P ×_H P ⇉ P` of a strong transformation `P ⟶ H` from a presheaf has
as arrows the isomorphisms between the values of two sections. If `H` is the discrete pseudofunctor
of a presheaf `Q` and the transformation is given by a morphism of presheaves `α : P ⟶ Q`, an
isomorphism of values is an equality, so the groupoid is the kernel pair `P ×_Q P ⇉ P` of `α`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.isom.isKernelPair_ofPresheafMap`.
-/

public section

open CategoryTheory Limits Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w' w v u

namespace TauCeti.CategoryTheory.GroupoidObject.isom

variable {C : Type u} [Category.{v} C] {P Q : Cᵒᵖ ⥤ Type w}

/-- The source and the target of the groupoid of isomorphisms of a morphism of presheaves `α` are
the kernel pair of `α`. -/
theorem isKernelPair_ofPresheafMap (α : P ⟶ Q) :
    IsKernelPair α (isom (ofPresheafMap.{w'} α)).s (isom (ofPresheafMap.{w'} α)).t := by
  refine IsPullback.of_forall_isPullback_app fun T ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun r r' ⟨h, h'⟩ ↦ ?_, fun a b hab ↦ ?_⟩
  · ext r
    -- An arrow `r` is a morphism between the values of `α` at its source and target, in a discrete
    -- fibre.
    have h := ofPresheaf.eq_of_hom (IsomArrow.hom r)
    rwa [ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
      ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h
  · exact IsomArrow.ext_of_comp_objAppMap h h' (Subsingleton.elim _ _)
  · refine ⟨⟨a, b, ofPresheaf.homMk ?_⟩, rfl, rfl⟩
    rwa [ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
      ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

end TauCeti.CategoryTheory.GroupoidObject.isom
