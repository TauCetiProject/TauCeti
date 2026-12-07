/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Membership in the sieve of a section and in a sheafified subfunctor

For a subfunctor `G` of a presheaf `F`, Mathlib defines the sieve `G.sieveOfSection s` of arrows
along which a section `s` lands in `G`, and the sheafification `G.sheafify J` as the sections whose
sieve covers. This file records both definitions as membership lemmas.
-/

public section

universe w v u

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} (G : Subfunctor F)

/-- An arrow lies in the sieve of a section `s` iff `s` restricts along it into `G`. -/
theorem mem_sieveOfSection_iff {U : Cᵒᵖ} (s : F.obj U) {V : C} (f : V ⟶ Opposite.unop U) :
    G.sieveOfSection s f ↔ F.map f.op s ∈ G.obj (Opposite.op V) :=
  Iff.rfl

/-- A section lies in the sheafification of `G` iff its sieve in `G` is a covering sieve. -/
theorem mem_sheafify_iff (J : GrothendieckTopology C) {U : Cᵒᵖ} (s : F.obj U) :
    s ∈ (G.sheafify J).obj U ↔ G.sieveOfSection s ∈ J (Opposite.unop U) :=
  Iff.rfl

end CategoryTheory.Subfunctor
