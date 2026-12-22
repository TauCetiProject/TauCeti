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

/-- A morphism `j` of étale `Y`-schemes which becomes an open immersion along universal
homeomorphisms `s` and `s'` is an open immersion. -/
private theorem isOpenImmersion_of_isUniversalHomeomorphism {W W' D D' Y : Scheme.{u}}
    (s : W ⟶ D) (s' : W' ⟶ D') (i : W ⟶ W') (j : D ⟶ D') (d' : D' ⟶ Y)
    [IsUniversalHomeomorphism s] [IsUniversalHomeomorphism s'] [IsOpenImmersion i]
    [AlgebraicGeometry.Etale d'] (hj : AlgebraicGeometry.Etale (j ≫ d')) (h : s ≫ j = i ≫ s') :
    IsOpenImmersion j := by
  have : UniversallyInjective (s ≫ j) := by
    rw [h]
    exact MorphismProperty.comp_mem @UniversallyInjective _ _ inferInstance inferInstance
  have : UniversallyInjective j := .of_comp_surjective s _
  have : AlgebraicGeometry.Etale j := .of_comp _ d'
  exact .of_etale_of_universallyInjective _

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- An étale `X`-scheme `V` is a base change along `f` of an étale `Y`-scheme iff there is a
cartesian square over `f` with left side `V ⟶ X` and right side étale. -/
theorem mem_essImage_smallEtaleBaseChange_iff (V : X.Etale) :
    f.smallEtaleBaseChange.essImage V ↔
      ∃ (U : Scheme.{u}) (u : U ⟶ Y) (g : V.left ⟶ U),
        AlgebraicGeometry.Etale u ∧ IsPullback g V.hom u f := by
  refine ⟨fun ⟨U, ⟨e⟩⟩ ↦ ⟨U.left, U.hom, e.inv.left ≫ pullback.fst U.hom f, U.prop, ?_⟩,
    fun ⟨U, u, g, hu, h⟩ ↦ ⟨Etale.mk u, ⟨MorphismProperty.Over.isoMk h.isoPullback.symm
      h.isoPullback_inv_snd⟩⟩⟩
  let i : V.left ≅ pullback U.hom f :=
    (Etale.forget X ⋙ CategoryTheory.Over.forget X).mapIso e.symm
  have hi : i.hom ≫ pullback.snd U.hom f = V.hom := MorphismProperty.Over.w e.inv
  exact .of_iso_pullback ⟨(Category.assoc _ _ _).trans
    ((congrArg (i.hom ≫ ·) pullback.condition).trans ((reassoc_of% hi) f))⟩ i rfl hi

variable [IsUniversalHomeomorphism f]

/-- Let `f` and `g : V ⟶ U` be universal homeomorphisms in a commutative square
`g ≫ u = v ≫ f` with `u` and `v` étale. Then the square is cartesian. -/
theorem isPullback_of_isUniversalHomeomorphism {V U : Scheme.{u}} (v : V ⟶ X) (u : U ⟶ Y)
    (g : V ⟶ U) (h : g ≫ u = v ≫ f) [AlgebraicGeometry.Etale v] [AlgebraicGeometry.Etale u]
    [IsUniversalHomeomorphism g] : IsPullback g v u f := by
  -- `V` and `U ×_Y X` are étale over `X`, and universally homeomorphic to `U`
  let k : V ⟶ pullback u f := pullback.lift g v h
  have hk₁ : k ≫ pullback.fst u f = g := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd u f = v := pullback.lift_snd _ _ _
  have : AlgebraicGeometry.Etale k :=
    have : AlgebraicGeometry.Etale (k ≫ pullback.snd u f) := hk₂ ▸ inferInstance
    .of_comp k (pullback.snd u f)
  have hg₀ : UniversallyInjective g := inferInstance
  have hg' : ∀ (K : Type u) [Field K],
      Function.Injective fun a : Spec (.of K) ⟶ V ↦ a ≫ g :=
    ((tfae_universallyInjective g).out 1 2).mp hg₀
  have hk : ∀ (K : Type u) [Field K],
      Function.Injective fun a : Spec (.of K) ⟶ V ↦ a ≫ k := fun K _ a b hab ↦
    hg' K (by simpa only [Category.assoc, hk₁] using congrArg (· ≫ pullback.fst u f) hab)
  have : UniversallyInjective k := ((tfae_universallyInjective k).out 1 2).mpr hk
  have : Surjective k := ⟨fun z ↦ by
    obtain ⟨v, hv⟩ := g.surjective (pullback.fst u f z)
    refine ⟨v, (IsUniversalHomeomorphism.isHomeomorph (pullback.fst u f)).injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hk₁, hv]⟩
  have : IsIso k := isIso_of_etale_of_universallyInjective_of_surjective k
  exact .of_iso_pullback ⟨h⟩ (asIso k) hk₁ hk₂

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
  let L : Subtype P ⥤ Y.Etale := Functor.essImage.liftFunctor G f.smallEtaleBaseChange fun W ↦ W.property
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
    calc s W ≫ D.map h = i W ≫ pullback.fst (L.obj W).hom f ≫ D.map h := Category.assoc _ _ _
      _ = _ := (congrArg (i W ≫ ·) h₂.symm).trans ((reassoc_of% h₁) _).symm
  let d : D ⟶ (Functor.const _).obj Y :=
    { app W := (L.obj W).hom
      naturality W W' h := (MorphismProperty.Over.w (L.map h)).trans (Category.comp_id _).symm }
  have hd' (W : Subtype P) : AlgebraicGeometry.Etale (d.app W) := (L.obj W).prop
  have hd (W : Subtype P) : s W ≫ d.app W = W.val.ι ≫ V.hom ≫ f := by
    have h₁ : i W ≫ pullback.snd (L.obj W).hom f = W.val.ι ≫ V.hom :=
      MorphismProperty.Over.w (e.inv.app W)
    calc s W ≫ d.app W = i W ≫ pullback.fst (L.obj W).hom f ≫ (L.obj W).hom := Category.assoc _ _ _
      _ = _ := (congrArg (i W ≫ ·) pullback.condition).trans
        ((reassoc_of% h₁) f)
  have hDmap {W W' : Subtype P} (h : W ⟶ W') : IsOpenImmersion (D.map h) := by
    exact isOpenImmersion_of_isUniversalHomeomorphism (s W) (s W') _ (D.map h) (d.app W')
      ((d.naturality h).trans (Category.comp_id _) ▸ hd' W) (hs h)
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
