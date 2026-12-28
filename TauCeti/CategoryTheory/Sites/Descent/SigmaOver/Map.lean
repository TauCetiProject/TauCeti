/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver.Map
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

/-!
# Local essential surjectivity and the extension from a slice

Let `η : F ⟶ F'` be a strong transformation between pseudofunctors on `LocallyDiscrete (Over S)ᵒᵖ`.
If `η` is locally essentially surjective for the topology `J.over S`, then the strong transformation
`CategoryTheory.Pseudofunctor.sigmaOver.mapStrongTrans η` between the extensions to `C` is locally
essentially surjective for `J`.
-/

public section

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.sigmaOver

open Opposite Bicategory
open scoped StrongTrans

variable {C : Type u} [Category.{v} C] {S : C} {J : GrothendieckTopology C}
  {F F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}} (η : F ⟶ F')

/-- The extension to `C` of a locally essentially surjective strong transformation is locally
essentially surjective. -/
instance isLocallyEssSurj_mapStrongTrans [StrongTrans.IsLocallyEssSurj η (J.over S)] :
    StrongTrans.IsLocallyEssSurj (mapStrongTrans η) J where
  exists_covering_lift {U} y := by
    obtain ⟨a, y⟩ := y
    obtain ⟨R, hR, h⟩ :=
      StrongTrans.IsLocallyEssSurj.exists_covering_lift (η := η) (J := J.over S) y
    refine ⟨Sieve.overEquiv _ R, (J.mem_over_iff R).1 hR, fun V f hf ↦ ?_⟩
    obtain ⟨x, ⟨e⟩⟩ := h _ ((Sieve.overEquiv_iff _ _).1 hf)
    -- The functor of `mapStrongTrans η` sends `(f ≫ a, x)` to `(ι F' (f ≫ a)).obj (η x)`, and the
    -- pullback of `(a, y)` along `f` is `(ι F' (f ≫ a)).obj` of the pullback of `y`, by definition
    -- (`mapStrongTrans_app_toFunctor`, `sigmaOver_map_toFunctor`, `mapFiber_obj_base`,
    -- `mapFiber_obj_fiber`, `map_obj_base`, `map_obj_fiber`, `ι_obj_base`, `ι_obj_fiber`).
    exact ⟨⟨_, x⟩, ⟨(ι F' (f ≫ a)).mapIso e⟩⟩

end CategoryTheory.Pseudofunctor.sigmaOver
