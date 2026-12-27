/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Strong transformations whose components are equivalences

For strong transformations between pseudofunctors with values in `Cat`, the property that the
component at an object is an equivalence of categories holds for identities, is invariant under
invertible modifications, and satisfies left cancellation. Stability under composition is
`CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_comp_app`.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_id_app`: identities.
* `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_app_of_iso`: invariance under
  invertible modifications.
* `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_app_of_comp_iso`: if `η ≫ θ` is
  isomorphic to `ζ`, and the components of `θ` and `ζ` are equivalences, so are those of `η`.
-/

public section

universe w v w₁ v₁ u₁

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G H : B ⥤ᵖ Cat.{v, w}}

/-- The components of the identity strong transformation are equivalences. -/
instance isEquivalence_id_app (a : B) : ((𝟙 F : F ⟶ F).app a).toFunctor.IsEquivalence := by
  rw [categoryStruct_id_app, Cat.Hom.id_toFunctor]
  infer_instance

/-- If two strong transformations are isomorphic and the component of one of them at `a` is an
equivalence, so is that of the other. -/
theorem isEquivalence_app_of_iso {η θ : F ⟶ G} (e : η ≅ θ) (a : B)
    [(η.app a).toFunctor.IsEquivalence] : (θ.app a).toFunctor.IsEquivalence :=
  Functor.isEquivalence_of_iso (Cat.Hom.toNatIso (isoApp e a))

/-- **Left cancellation.** If `η ≫ θ` is isomorphic to `ζ` and the components of `θ` and `ζ` at `a`
are equivalences, so is that of `η`. -/
theorem isEquivalence_app_of_comp_iso (η : F ⟶ G) (θ : G ⟶ H) {ζ : F ⟶ H} (e : η ≫ θ ≅ ζ) (a : B)
    [(θ.app a).toFunctor.IsEquivalence] [(ζ.app a).toFunctor.IsEquivalence] :
    (η.app a).toFunctor.IsEquivalence := by
  have h := isEquivalence_app_of_iso e.symm a
  rw [comp_app, Cat.Hom.comp_toFunctor] at h
  exact Functor.isEquivalence_of_comp_right _ (θ.app a).toFunctor

end CategoryTheory.Pseudofunctor.StrongTrans
