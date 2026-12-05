/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Membership in a sheafified subfunctor

For a subfunctor `G` of a presheaf `F`, Mathlib defines the sheafification `G.sheafify J` as the
sections `s` whose sieve `G.sieveOfSection s` covers. This file records that definition as a
membership lemma; membership in `G.sieveOfSection s` itself is Mathlib's
`Subfunctor.sieveOfSection_apply`.
-/

public section

universe w v u

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} (G : Subfunctor F)

/-- A section lies in the sheafification of `G` iff its sieve in `G` is a covering sieve. -/
@[simp]
theorem mem_sheafify_iff (J : GrothendieckTopology C) {U : Cᵒᵖ} (s : F.obj U) :
    s ∈ (G.sheafify J).obj U ↔ G.sieveOfSection s ∈ J (Opposite.unop U) :=
  Iff.rfl

end CategoryTheory.Subfunctor
