/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.CategoryTheory.Generator.Preadditive
public import TauCeti.CategoryTheory.Functor.FullOfEpi
public import TauCeti.CategoryTheory.Functor.MapBijective
public import TauCeti.CategoryTheory.Preadditive.Yoneda

/-!
# The fully faithful Hom functor of a finite projective generator

If every object is a quotient of a finite sum of a projective object `G`, then `Hom(G, -)`
is fully faithful. Surjectivity on finite sums follows from the co-Yoneda computation and
passes to their quotients by epimorphic descent.
-/

public section

open CategoryTheory Limits Projective

namespace TauCeti

attribute [local instance] Abelian.hasFiniteBiproducts

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The Hom functor of a projective finite generator is fully faithful. -/
noncomputable def fullyFaithfulPreadditiveCoyonedaObjOfFiniteGenerator (G : C) [Projective G]
    (hgen : ∀ X : C, ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ G) ⟶ X), Epi p) :
    (preadditiveCoyonedaObj G).FullyFaithful := by
  have hG : IsSeparator G := by
    apply ObjectProperty.IsSeparating.mk_of_exists_epi.{0}
    intro X
    obtain ⟨n, p, hp⟩ := hgen X
    exact ⟨Fin n, fun _ ↦ G, fun _ ↦ ⟨⟨⟩⟩, _, biproduct.isColimit _, p, hp⟩
  let _ := (isSeparator_iff_faithful_preadditiveCoyonedaObj G).mp hG
  let _ := (projective_iff_preservesEpimorphisms_preadditiveCoyonedaObj G).mp inferInstance
  let _ : (preadditiveCoyonedaObj G).Full :=
    { map_surjective := fun {X Y} ↦ by
        obtain ⟨n, p, hp⟩ := hgen X
        let _ := hp
        exact (preadditiveCoyonedaObj G).map_surjective_of_epi p
          ((preadditiveCoyonedaObj G).map_bijective_biproduct (fun _ : Fin n ↦ G)
            (fun _ ↦ preadditiveCoyonedaObj_map_bijective_self G Y)).2 }
  exact .ofFullyFaithful _

end TauCeti
