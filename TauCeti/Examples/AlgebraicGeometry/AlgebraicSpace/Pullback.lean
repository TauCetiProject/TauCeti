/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Examples for fibre products of algebraic spaces

A fibre product of schemes is their fibre product as algebraic spaces, and the fibre products of
`Spaces.AlgSpace` are those of presheaves on schemes. The chart of a fibre product `F ×_H G` is the
fibre product of the two atlases over `H` itself, not over an atlas of `H`: for
`F = G = H = Spec k` with the atlases `U = V = Spec k` lifted to the two different components of
`W' = Spec k ⊔ Spec k`, the scheme `U ×_{W'} V` is empty and gives no atlas of `F ×_H G = Spec k`,
whereas `U ×_H V = Spec k` does.
-/

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces AlgSpace

universe u

-- A fibre product of schemes is their fibre product as algebraic spaces, compatibly with the
-- first projections.
example {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    (PreservesPullback.iso ofScheme f g).hom ≫ pullback.fst _ _ = ofScheme.map (pullback.fst f g) :=
  PreservesPullback.iso_hom_fst ofScheme f g

-- The fibre product in `AlgSpace` is the fibre product of the underlying presheaves.
noncomputable example {F G H : AlgSpace.{u}} (f : F ⟶ H) (g : G ⟶ H) :
    (pullback f g).obj ≅ pullback f.hom g.hom :=
  PreservesPullback.iso toPresheaf f g

-- `AlgSpace` has all finite limits, for instance equalizers.
example {F G : AlgSpace.{u}} (f g : F ⟶ G) : HasEqualizer f g := inferInstance

-- The product of the functors of points of two schemes is an algebraic space.
example (X Y : Scheme.{u}) : IsAlgebraicSpace (yoneda.obj X ⨯ yoneda.obj Y) :=
  (IsAlgebraicSpace.yoneda_obj X).prod (IsAlgebraicSpace.yoneda_obj Y)

-- Over `W' = Spec k ⊔ Spec k`, the two components `U = V = Spec k` have empty fibre product.
example (k : Type u) [Field k] :
    IsEmpty ↑(pullback (C := Scheme.{u})
      (coprod.inl : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k)) coprod.inr) :=
  Scheme.isEmpty_pullback _ _ (isCompl_range_inl_inr _ _).disjoint

-- So `U ×_{W'} V` is no atlas of `F ×_H G = Spec k`: its map to `Spec k` is not surjective.
example (k : Type u) [Field k]
    (φ : pullback (C := Scheme.{u})
      (coprod.inl : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k)) coprod.inr ⟶ Spec (.of k)) :
    ¬ EtaleAtlas (yoneda.map φ) := by
  rw [etaleAtlas_yoneda_map_iff]
  rintro ⟨-, ⟨hs⟩⟩
  obtain ⟨x, -⟩ := hs (Nonempty.some inferInstance)
  exact (Scheme.isEmpty_pullback _ _ (isCompl_range_inl_inr _ _).disjoint).elim x

-- Over `H = Spec k` itself, `U ×_H V = Spec k`, and the induced morphism to `F ×_H G` is an atlas.
example (k : Type u) [Field k] :
    EtaleAtlas (pullback.lift (f := 𝟙 (yoneda.obj (Spec (.of k)))) (g := 𝟙 _) (𝟙 _ ≫ 𝟙 _)
      (𝟙 _ ≫ 𝟙 _) rfl) :=
  have ha : EtaleAtlas (𝟙 (yoneda.obj (Spec (.of k)))) := .of_isIso _
  ha.pullback_lift ha (by simpa using IsPullback.id_horiz (𝟙 (yoneda.obj (Spec (.of k)))))

-- Every morphism from a scheme to an algebraic space is representable in `AlgSpace`.
example {U : Scheme.{u}} {F : AlgSpace.{u}} (f : ofScheme.obj U ⟶ F) {V : Scheme.{u}}
    (g : ofScheme.obj V ⟶ F) :
    ∃ (W : Scheme.{u}) (snd : W ⟶ V) (fst : ofScheme.obj W ⟶ ofScheme.obj U),
      IsPullback fst (ofScheme.map snd) f g :=
  ofScheme_relativelyRepresentable f g
