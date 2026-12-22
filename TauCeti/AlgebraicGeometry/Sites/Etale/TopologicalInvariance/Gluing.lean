/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance
import TauCeti.AlgebraicGeometry.Gluing.UniversalHomeomorphism

/-!
# Descending étale schemes along a universal homeomorphism is a local problem

Let `f : X ⟶ Y` be a universal homeomorphism. An étale `X`-scheme `V` is in the essential image of
`f.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` as soon as a basis of open subschemes of `V` is
(`AlgebraicGeometry.Scheme.Hom.mem_essImage_smallEtaleBaseChange_of_isBasis`). This is the gluing
step in the topological invariance of the small étale site (Stacks, Tag 04DZ), and holds for every
universal homeomorphism.

For each member `W` of the basis choose an étale `Y`-scheme `D W` with `D W ×_Y X ≅ W`. By full
faithfulness the inclusions `W ≤ W'` give morphisms `D W ⟶ D W'`, which are open immersions. The
universal homeomorphisms `W ≅ D W ×_Y X ⟶ D W` then glue to a universal homeomorphism `V ⟶ U` onto a
scheme étale over `Y`, and `V ≅ U ×_Y X` because a commutative square with étale vertical sides and
universal homeomorphisms as horizontal sides is cartesian
(`AlgebraicGeometry.Scheme.Hom.isPullback_of_isUniversalHomeomorphism`).

Whenever `f.smallEtaleBaseChange` is an equivalence of categories, it identifies the two small étale
sites: it is a dense subsite
(`AlgebraicGeometry.Scheme.Hom.isDenseSubsite_smallEtaleBaseChange`), so Mathlib's
`CategoryTheory.Functor.IsDenseSubsite.sheafEquiv` applies.

## References

* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- An étale `X`-scheme `V` is a base change along `f` of an étale `Y`-scheme iff there is a
cartesian square over `f` with left side `V ⟶ X` and right side étale. -/
theorem mem_essImage_smallEtaleBaseChange_iff (V : X.Etale) :
    f.smallEtaleBaseChange.essImage V ↔
      ∃ (U : Scheme.{u}) (u : U ⟶ Y) (g : V.left ⟶ U),
        AlgebraicGeometry.Etale u ∧ IsPullback g V.hom u f := by
  refine ⟨fun ⟨U, ⟨e⟩⟩ ↦ ?_, fun ⟨U, u, g, hu, h⟩ ↦
    ⟨Etale.mk u, ⟨MorphismProperty.Over.isoMk h.isoPullback.symm h.isoPullback_inv_snd⟩⟩⟩
  let i : V.left ≅ pullback U.hom f :=
    (Etale.forget X ⋙ CategoryTheory.Over.forget X).mapIso e.symm
  have hi : i.hom ≫ pullback.snd U.hom f = V.hom := MorphismProperty.Over.w e.inv
  exact ⟨U.left, U.hom, i.hom ≫ pullback.fst U.hom f, U.prop, .of_iso_pullback
    ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hi]⟩ i rfl hi⟩

/-- Two maps `i : W ⟶ U ×_Y X` and `i' : W' ⟶ U' ×_Y X` compatible with the base change `m` of
`k : U ⟶ U'` have compatible projections to `U` and `U'`. -/
private theorem comp_fst_comp_eq_of_comp_eq {f : X ⟶ Y} {W W' U U' : Scheme.{u}} {u : U ⟶ Y}
    {u' : U' ⟶ Y} {i : W ⟶ pullback u f} {i' : W' ⟶ pullback u' f} {j : W ⟶ W'} {k : U ⟶ U'}
    {m : pullback u f ⟶ pullback u' f} (h₁ : j ≫ i' = i ≫ m)
    (h₂ : m ≫ pullback.fst u' f = pullback.fst u f ≫ k) :
    (i ≫ pullback.fst u f) ≫ k = j ≫ i' ≫ pullback.fst u' f := by
  rw [Category.assoc, ← h₂, reassoc_of% h₁]

/-- A map `i : W ⟶ U ×_Y X` over `X` lies over `Y` after projecting to `U`. -/
private theorem comp_fst_comp_eq_of_comp_snd_eq {f : X ⟶ Y} {W U : Scheme.{u}} {u : U ⟶ Y}
    {i : W ⟶ pullback u f} {w : W ⟶ X} (h : i ≫ pullback.snd u f = w) :
    (i ≫ pullback.fst u f) ≫ u = w ≫ f := by
  rw [Category.assoc, pullback.condition, reassoc_of% h]

variable [IsUniversalHomeomorphism f]

/-- **Being a base change along a universal homeomorphism is local.** Let `f : X ⟶ Y` be a universal
homeomorphism and `V` an étale `X`-scheme. If the opens `W` of `V` which are base changes along `f`
of étale `Y`-schemes form a basis of the topology of `V`, then `V` is a base change along `f` of an
étale `Y`-scheme. -/
theorem mem_essImage_smallEtaleBaseChange_of_isBasis (V : X.Etale)
    (hV : Opens.IsBasis {W : V.left.Opens |
      f.smallEtaleBaseChange.essImage (Etale.mk (W.ι ≫ V.hom))}) :
    f.smallEtaleBaseChange.essImage V := by
  let P (W : V.left.Opens) : Prop := f.smallEtaleBaseChange.essImage (Etale.mk (W.ι ≫ V.hom))
  let G : Subtype P ⥤ X.Etale :=
    { obj W := Etale.mk (W.val.ι ≫ V.hom)
      map h := MorphismProperty.Over.homMk (V.left.homOfLE (leOfHom h))
        (V.left.homOfLE_ι_assoc (leOfHom h) V.hom)
      map_id W := MorphismProperty.Over.Hom.ext (V.left.homOfLE_rfl _)
      map_comp h k := MorphismProperty.Over.Hom.ext
        (V.left.homOfLE_homOfLE (leOfHom h) (leOfHom k)).symm }
  let L : Subtype P ⥤ Y.Etale :=
    Functor.essImage.liftFunctor G f.smallEtaleBaseChange fun W ↦ W.property
  let e : L ⋙ f.smallEtaleBaseChange ≅ G := Functor.essImage.liftFunctorCompIso _ _ _
  let D : Subtype P ⥤ Scheme.{u} := L ⋙ Etale.forget Y ⋙ CategoryTheory.Over.forget Y
  let i (W : Subtype P) : W.val.toScheme ⟶ pullback (L.obj W).hom f := (e.inv.app W).left
  have hi (W : Subtype P) : IsIso (i W) :=
    inferInstanceAs (IsIso ((Etale.forget X ⋙ CategoryTheory.Over.forget X).map (e.inv.app W)))
  let s (W : Subtype P) : W.val.toScheme ⟶ D.obj W := i W ≫ pullback.fst (L.obj W).hom f
  have hs' (W : Subtype P) : IsUniversalHomeomorphism (s W) :=
    MorphismProperty.comp_mem @IsUniversalHomeomorphism (i W) (pullback.fst (L.obj W).hom f)
      inferInstance inferInstance
  have hs {W W' : Subtype P} (h : W ⟶ W') :
      s W ≫ D.map h = V.left.homOfLE (leOfHom h) ≫ s W' := by
    have h₁ : V.left.homOfLE (leOfHom h) ≫ i W' =
        i W ≫ (f.smallEtaleBaseChange.map (L.map h)).left :=
      congrArg (·.left) (e.inv.naturality h)
    have h₂ : (f.smallEtaleBaseChange.map (L.map h)).left ≫ pullback.fst (L.obj W').hom f =
        pullback.fst (L.obj W).hom f ≫ D.map h := f.smallEtaleBaseChange_map_left_fst (L.map h)
    exact comp_fst_comp_eq_of_comp_eq h₁ h₂
  let d : D ⟶ (Functor.const _).obj Y :=
    { app W := (L.obj W).hom
      naturality W W' h := (MorphismProperty.Over.w (L.map h)).trans (Category.comp_id _).symm }
  have hd' (W : Subtype P) : AlgebraicGeometry.Etale (d.app W) := (L.obj W).prop
  have hd (W : Subtype P) : s W ≫ d.app W = W.val.ι ≫ V.hom ≫ f := by
    have h₁ : i W ≫ pullback.snd (L.obj W).hom f = W.val.ι ≫ V.hom :=
      MorphismProperty.Over.w (e.inv.app W)
    exact (comp_fst_comp_eq_of_comp_snd_eq h₁).trans (Category.assoc _ _ _)
  have hDmap {W W' : Subtype P} (h : W ⟶ W') : IsOpenImmersion (D.map h) := by
    have : UniversallyInjective (s W ≫ D.map h) := by
      rw [hs h]
      exact MorphismProperty.comp_mem @UniversallyInjective _ (s W') inferInstance
        (hs' W').universallyInjective
    have : AlgebraicGeometry.Etale (D.map h ≫ d.app W') := by simpa using hd' W
    exact .of_etale_of_universallyInjective_comp (s W) (D.map h) (d.app W')
  obtain ⟨U, u, g, hu, hg, hgu⟩ :=
    exists_isUniversalHomeomorphism_of_basis D s (V.hom ≫ f) hV hs d hd
  have : AlgebraicGeometry.Etale (V.hom : V.left ⟶ X) := V.prop
  exact (f.mem_essImage_smallEtaleBaseChange_iff V).mpr
    ⟨U, u, g, hu, f.isPullback_of_isUniversalHomeomorphism V.hom u g hgu⟩

/-- When base change along a universal homeomorphism `f : X ⟶ Y` is an equivalence of categories, it
is an equivalence of sites: it preserves and reflects covering sieves of the small étale
topologies. -/
instance isDenseSubsite_smallEtaleBaseChange [f.smallEtaleBaseChange.IsEquivalence] :
    f.smallEtaleBaseChange.IsDenseSubsite Y.smallEtaleTopology X.smallEtaleTopology where
  functorPushforward_mem_iff {V R} := f.smallEtaleBaseChange_functorPushforward_mem_iff R

end AlgebraicGeometry.Scheme.Hom
