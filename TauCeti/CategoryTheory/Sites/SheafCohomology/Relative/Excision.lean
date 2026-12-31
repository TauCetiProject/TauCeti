/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative.Sections
import TauCeti.CategoryTheory.Sites.Pair
import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Excision for relative free sheaves

Let `Φ : C ⥤ Sheaf J Ab` be a functor of free abelian sheaves on a site. Consider a commutative
square

```text
U' --i'--> V'
|a         |b
U  --i-->  V
```

in which `i` is a monomorphism, `i` and `b` generate a covering sieve of `V`, and `U'` contains the
intersection of `U` and `V'`. This file shows that the square induces an isomorphism
`Φ V' / Φ U' ⟶ Φ V / Φ U` of relative free sheaves if two morphisms to `V'` with the same composite
to `V` agree locally, away from the places where the composite factors through `U`
(`TauCeti.CategoryTheory.FreeSheafSections.isIso_relativeCokernelMap_of_ofTwoArrows_mem`). The pairs
`(V', U')` and `(V, U)` then have the same relative cohomology.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.CategoryTheory.FreeSheafSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}} (e : FreeSheafSections Φ)

include e in
/-- **Excision.** Consider a commutative square

```text
U' --i'--> V'
|a         |b
U  --i-->  V
```

in which `i` is a monomorphism, `i` and `b` generate a covering sieve, and every morphism to `V'`
whose composite to `V` factors through `i` factors through `i'`. Suppose that for any two morphisms
`k₁ k₂ : Y ⟶ V'` with the same composite to `V`, the object `Y` is covered by morphisms that
equalize `k₁` and `k₂` or whose composite to `V` factors through `i`. Then the induced map of
relative free sheaves is an isomorphism. -/
theorem isIso_relativeCokernelMap_of_ofTwoArrows_mem {U' V' U V : C} {i' : U' ⟶ V'} {i : U ⟶ V}
    {a : U' ⟶ U} {b : V' ⟶ V} (w : i' ≫ b = a ≫ i) [Mono i]
    (hV : Sieve.ofTwoArrows i b ∈ J V)
    (hb : ∀ ⦃Y : C⦄ (k₁ k₂ : Y ⟶ V'), k₁ ≫ b = k₂ ≫ b →
      Sieve.equalizer k₁ k₂ ⊔ (Sieve.generate (.singleton i)).pullback (k₁ ≫ b) ∈ J Y)
    (h : ∀ ⦃Y : C⦄ (k₁ : Y ⟶ U) (k₂ : Y ⟶ V'), k₁ ≫ i = k₂ ≫ b → ∃ c : Y ⟶ U', c ≫ i' = k₂) :
    IsIso (relativeCokernelMap Φ i' i a b w) := by
  refine (e.isIso_relativeCokernelMap_iff _ _ _ _ _).2 fun G s hs ↦ ?_
  obtain ⟨t, ht, huniq⟩ :=
    (G.isSheaf_obj_comp (forget AddCommGrpCat)).existsUnique_map_eq_of_ofTwoArrows_mem hV hb
      (0 : G.obj.obj _) s fun Y k₁ k₂ hk ↦ by
        obtain ⟨c, rfl⟩ := h k₁ k₂ hk
        simp only [Functor.comp_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, map_zero, op_comp,
          Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
          (AddMonoidHom.mem_ker).1 hs]
  simp only [Functor.comp_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at ht huniq
  exact ⟨t, ⟨(AddMonoidHom.mem_ker).2 ht.1, ht.2⟩,
    fun t' ht' ↦ huniq t' ⟨(AddMonoidHom.mem_ker).1 ht'.1, ht'.2⟩⟩

end TauCeti.CategoryTheory.FreeSheafSections
