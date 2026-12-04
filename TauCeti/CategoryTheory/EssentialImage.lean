/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentialImage

/-!
# Natural transformations out of the target of an essentially surjective functor

Natural transformations between functors out of the target of an essentially surjective functor are
determined by their components on the image of that functor.
-/

public section

namespace CategoryTheory.NatTrans

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Two natural transformations between functors out of the target of an essentially surjective
functor `L` are equal if their components agree on the image of `L`. -/
lemma ext_of_essSurj (L : C ⥤ D) [L.EssSurj] {G H : D ⥤ E} {α β : G ⟶ H}
    (h : ∀ x, α.app (L.obj x) = β.app (L.obj x)) : α = β := by
  ext y
  rw [← cancel_epi (G.map (L.objObjPreimageIso y).hom), α.naturality, β.naturality, h]

end CategoryTheory.NatTrans
