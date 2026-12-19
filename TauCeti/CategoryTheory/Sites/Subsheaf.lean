/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Membership in sheafified subfunctors and subsheaves

For a subfunctor `G` of a presheaf `F`, Mathlib defines the sieve `G.sieveOfSection s` of arrows
along which a section `s` lands in `G`, and the sheafification `G.sheafify J` as the sections whose
sieve covers. This file records both definitions as membership lemmas, together with membership
in the sieve of a section in a supremum of subfunctors. When both `F` and `G` are sheaves,
membership in `G` can be checked after restricting along a covering singleton.
-/

public section

open Opposite

universe w v u

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} (G : Subfunctor F)

/-- An arrow lies in the sieve of a section `s` iff `s` restricts along it into `G`. -/
theorem mem_sieveOfSection_iff {U : Cᵒᵖ} (s : F.obj U) {V : C} (f : V ⟶ Opposite.unop U) :
    G.sieveOfSection s f ↔ F.map f.op s ∈ G.obj (Opposite.op V) :=
  Iff.rfl

/-- An arrow lies in the sieve of a section `s` in a supremum of subfunctors iff `s` restricts along
it into one of them. -/
theorem mem_sieveOfSection_iSup_iff {ι : Sort*} {U : ι → Subfunctor F} {W : Cᵒᵖ} (s : F.obj W)
    {V : C} (f : V ⟶ Opposite.unop W) :
    (⨆ i, U i).sieveOfSection s f ↔ ∃ i, F.map f.op s ∈ (U i).obj (Opposite.op V) := by
  rw [mem_sieveOfSection_iff, iSup_obj, Set.mem_iUnion]

/-- A section lies in the sheafification of `G` iff its sieve in `G` is a covering sieve. -/
theorem mem_sheafify_iff (J : GrothendieckTopology C) {U : Cᵒᵖ} (s : F.obj U) :
    s ∈ (G.sheafify J).obj U ↔ G.sieveOfSection s ∈ J (Opposite.unop U) :=
  Iff.rfl

/-- A section belongs to a subsheaf if and only if its restriction along a covering
singleton does. -/
theorem mem_obj_iff_of_covering_singleton {J : GrothendieckTopology C} (hF : Presieve.IsSheaf J F)
    (hG : Presieve.IsSheaf J G.toFunctor) {U V : C} (j : U ⟶ V)
    (hj : Sieve.generate (Presieve.singleton j) ∈ J V) (s : F.obj (op V)) :
    s ∈ G.obj (op V) ↔ F.map j.op s ∈ G.obj (op U) := by
  refine ⟨fun h ↦ G.map j.op h, fun h ↦ (G.isSheaf_iff hF).mp hG _ s ?_⟩
  apply J.superset_covering _ hj
  rw [Sieve.generate_le_iff]
  intro Y i hi
  cases hi
  exact h

end CategoryTheory.Subfunctor
