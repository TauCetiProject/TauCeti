/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition

/-!
# Local membership in a subsheaf

Membership in a subsheaf can be checked by restriction along a covering singleton.
Sections of a sheaf descend along such a cover when they agree on its self-pullback.
-/

public section

open Opposite

namespace CategoryTheory.Subfunctor

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Type w}

/-- A section belongs to a subsheaf if and only if its restriction along a covering
singleton does. -/
theorem mem_obj_iff_of_covering_singleton (G : Subfunctor F) (hF : Presieve.IsSheaf J F)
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

namespace CategoryTheory.Presheaf.IsSheaf

open Limits

universe w v u

/-- A section of a sheaf descends uniquely along a covering singleton if its two
restrictions to the self-pullback agree. -/
theorem existsUnique_restriction_of_covering_singleton
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {P : Cᵒᵖ ⥤ Type w}
    (hP : Presheaf.IsSheaf J P) {U V W : C} (d : U ⟶ V)
    (hcover : Sieve.generate (Presieve.singleton d) ∈ J V)
    {p₁ p₂ : W ⟶ U} (H : IsPullback p₁ p₂ d d)
    (s : P.obj (op U)) (hs : P.map p₁.op s = P.map p₂.op s) :
    ∃! t : P.obj (op V), P.map d.op t = s := by
  have hsingleton : Presieve.IsSheafFor P (Presieve.singleton d) :=
    (Presieve.isSheafFor_iff_generate _).mpr (hP.isSheafFor _ hcover)
  have hlimit := (Equalizer.Presieve.isSheafFor_singleton_iff H.cone H.isLimit).mp hsingleton
  rw [Types.type_equalizer_iff_unique] at hlimit
  exact hlimit s hs

end CategoryTheory.Presheaf.IsSheaf
