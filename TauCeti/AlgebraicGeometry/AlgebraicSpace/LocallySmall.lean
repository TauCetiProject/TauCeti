/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

/-!
# Algebraic spaces form a locally small category

Algebraic spaces over `Scheme.{u}` are presheaves of types in `Type u` on a category with objects in
`Type (u + 1)`, so their morphisms form types in `Type (u + 1)`. These types are `u`-small: a
morphism `F ⟶ G` is determined by its composition with an étale atlas `h_U ⟶ F`, which is an element
of `G(U)`.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- Two morphisms to an fppf separated presheaf, for instance to an algebraic space, agree if they
agree on an étale atlas. -/
theorem EtaleAtlas.hom_ext {F G : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) (hG : Presieve.IsSeparated Scheme.fppfTopology G) {f g : F ⟶ G}
    (h : a ≫ f = a ≫ g) : f = g := by
  have := ha.isLocallySurjective
  ext T x
  refine (hG _ (Presheaf.imageSieve_mem Scheme.fppfTopology a x)).ext fun V t ⟨y, hy⟩ ↦ ?_
  have key (k : F ⟶ G) : G.map t.op (k.app T x) = (a ≫ k).app (.op V) y := by
    rw [NatTrans.comp_app_apply, hy, NatTrans.naturality_apply]
  exact (key f).trans ((congrArg (fun k : yoneda.obj U ⟶ G ↦ k.app (.op V) y) h).trans (key g).symm)

/-- The category of algebraic spaces over `Scheme.{u}` is locally `u`-small. -/
instance AlgSpace.locallySmall : LocallySmall.{u} AlgSpace.{u} where
  hom_small F G := by
    obtain ⟨U, a, ha⟩ := F.property.exists_etaleAtlas
    refine small_of_injective (β := G.obj.obj (.op U)) (f := fun φ ↦ yonedaEquiv (a ≫ φ.hom))
      fun φ ψ h ↦ ?_
    exact ObjectProperty.hom_ext _ <| ha.hom_ext
      ((isSheaf_iff_isSheaf_of_type _ _).1 G.property.isSheaf).isSeparated (yonedaEquiv.injective h)

end TauCeti.AlgebraicGeometry.Spaces
