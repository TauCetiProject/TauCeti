/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Locally fully faithful strong transformations

Let `J` be a Grothendieck topology on `C` and `η : F ⟶ P` a strong transformation of `Cat`-valued
pseudofunctors on `LocallyDiscrete Cᵒᵖ`. It is *locally full* for `J` if every morphism
`η M ⟶ η N` over `U` is, after pullback along the arrows of a covering sieve of `U`, the image of a
morphism between the pullbacks of `M` and `N`; and *locally faithful* if two morphisms `M ⟶ N` with
the same image under `η` agree after pullback along the arrows of a covering sieve. Transformations
with full, respectively faithful, components have these properties for every topology, and so does
the comparison of a pseudofunctor with its Hom-sheafification, whose components are neither full
nor faithful in general. On the presheaves of local morphisms, a locally full, respectively locally
faithful, transformation is locally surjective, respectively locally injective.

A strong transformation `ψ : F ⟶ G` into a prestack extends to the morphisms between images under a
locally fully faithful `η : F ⟶ P`: for `z : η M ⟶ η N` there is a unique morphism
`η.liftHom J ψ z : ψ M ⟶ ψ N` whose pullback along `f` is the image under `ψ` of every morphism
`f^* M ⟶ f^* N` that `η` sends to the pullback of `z`. When `ψ` is locally fully faithful and `P`
is a prestack as well, this is a bijection (`StrongTrans.liftHomEquiv`).

## Main declarations

* `CategoryTheory.Pseudofunctor.StrongTrans.IsLocallyFull`,
  `CategoryTheory.Pseudofunctor.StrongTrans.IsLocallyFaithful`, and their stability under
  composition.
* `CategoryTheory.Pseudofunctor.StrongTrans.exists_covering_isIso_map`: a locally fully faithful
  strong transformation locally reflects isomorphisms.
* `CategoryTheory.Pseudofunctor.StrongTrans.liftHom`: the extension of a strong transformation into
  a prestack to morphisms between images under `η`, characterized by `StrongTrans.map_liftHom` and
  `StrongTrans.liftHom_eq`, and compatible with composition and pullback.
* `CategoryTheory.Pseudofunctor.StrongTrans.liftHomEquiv`: the bijection between the morphisms
  `η M ⟶ η N` and `ψ M ⟶ ψ N` for locally fully faithful `η` and `ψ` into prestacks.
* `CategoryTheory.Pseudofunctor.StrongTrans.faithful_of_isLocallyFaithful`,
  `CategoryTheory.Pseudofunctor.StrongTrans.full_of_isLocallyFull`: a locally fully faithful
  strong transformation of prestacks is fully faithful on fibres, since the local lifts of a
  morphism `η M ⟶ η N` glue.

## References

* [Stacks Project, Section 02ZM](https://stacks.math.columbia.edu/tag/02ZM)
-/

public section

universe v' u' v u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F G P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- A strong transformation `η : F ⟶ G` is *locally full* for a Grothendieck topology `J` if every
morphism `η M ⟶ η N` over `U` is the image of a morphism `f^* M ⟶ f^* N` after pullback along every
arrow `f` of some `J`-covering sieve of `U`. -/
class IsLocallyFull (η : StrongTrans F G) (J : GrothendieckTopology C) : Prop where
  /-- Every morphism between images under `η` lifts along `η` after pullback along every arrow of
  some covering sieve. -/
  exists_covering_lift {U : C} {M N : F.obj (.mk (op U))}
    (z : (η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ y : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N,
        η.mapPullHom y = (G.map f.op.toLoc).toFunctor.map z

/-- A strong transformation `η : F ⟶ G` is *locally faithful* for a Grothendieck topology `J` if
any two morphisms `M ⟶ N` over `U` with the same image under `η` have the same pullback along every
arrow of some `J`-covering sieve of `U`. -/
class IsLocallyFaithful (η : StrongTrans F G) (J : GrothendieckTopology C) : Prop where
  /-- Two morphisms with the same image under `η` agree after pullback along every arrow of some
  covering sieve. -/
  exists_covering_map_eq {U : C} {M N : F.obj (.mk (op U))} (y y' : M ⟶ N)
    (h : (η.app (.mk (op U))).toFunctor.map y = (η.app (.mk (op U))).toFunctor.map y') :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      (F.map f.op.toLoc).toFunctor.map y = (F.map f.op.toLoc).toFunctor.map y'

section Instances

variable (J : GrothendieckTopology C)

/-- A strong transformation with full components is locally full, for every topology. -/
instance (priority := 900) isLocallyFull_of_full (η : StrongTrans F G)
    [∀ a, (η.app a).toFunctor.Full] : η.IsLocallyFull J where
  exists_covering_lift {U M N} z := by
    obtain ⟨y, rfl⟩ := (η.app _).toFunctor.map_surjective z
    exact ⟨⊤, J.top_mem U, fun V f _ ↦ ⟨_, η.mapPullHom_map y f⟩⟩

/-- A strong transformation with faithful components is locally faithful, for every topology. -/
instance (priority := 900) isLocallyFaithful_of_faithful (η : StrongTrans F G)
    [∀ a, (η.app a).toFunctor.Faithful] : η.IsLocallyFaithful J where
  exists_covering_map_eq {U M N} y y' h := ⟨⊤, J.top_mem U, fun V f _ ↦ by
    rw [(η.app _).toFunctor.map_injective h]⟩

/-- The composite of locally full strong transformations is locally full. -/
instance isLocallyFull_comp (α : F ⟶ G) (β : G ⟶ P) [α.IsLocallyFull J] [β.IsLocallyFull J] :
    (α ≫ β).IsLocallyFull J where
  exists_covering_lift {U M N} z := by
    obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := β) (J := J)
      (M := (α.app _).toFunctor.obj M) (N := (α.app _).toFunctor.obj N) z
    choose y hy using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦ h f hf
    choose S hS hLift using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦
      IsLocallyFull.exists_covering_lift (η := α) (J := J)
        ((α.naturalityObjIso f.op.toLoc M).hom ≫ y hf ≫ (α.naturalityObjIso f.op.toLoc N).inv)
    -- Bind the cover for lifting along `β` with the covers for the local lifts along `α`.
    refine ⟨Sieve.bind R S, J.bind_covering hR hS, ?_⟩
    rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    obtain ⟨w, hw⟩ := hLift hf g hg
    refine ⟨_, (comp_mapPullHom α β _).trans ((congrArg (fun t ↦ β.mapPullHom t)
      (α.mapPullHom_compIso_of_eq f f g w (y hf) hw)).trans ?_)⟩
    rw [mapPullHom_pullHom, hy hf]
    -- The component of `α ≫ β` in the type of `z` is the composite of those of `α` and `β`, by
    -- definition.
    exact pullHom_map (F := P) (M := (β.app _).toFunctor.obj ((α.app _).toFunctor.obj M))
      (N := (β.app _).toFunctor.obj ((α.app _).toFunctor.obj N)) z f g (g ≫ f) rfl

/-- The composite of locally faithful strong transformations is locally faithful. -/
instance isLocallyFaithful_comp (α : F ⟶ G) (β : G ⟶ P) [α.IsLocallyFaithful J]
    [β.IsLocallyFaithful J] : (α ≫ β).IsLocallyFaithful J where
  exists_covering_map_eq {U M N} y y' h := by
    obtain ⟨R, hR, h⟩ := IsLocallyFaithful.exists_covering_map_eq (η := β) (J := J)
      ((α.app _).toFunctor.map y) ((α.app _).toFunctor.map y') h
    have h' ⦃V : C⦄ ⦃f : V ⟶ U⦄ (hf : R f) :
        (α.app _).toFunctor.map ((F.map f.op.toLoc).toFunctor.map y) =
          (α.app _).toFunctor.map ((F.map f.op.toLoc).toFunctor.map y') := by
      rw [← cancel_epi (α.naturalityObjIso f.op.toLoc M).inv,
        ← cancel_mono (α.naturalityObjIso f.op.toLoc N).hom]
      have e := h f hf
      rw [← mapPullHom_map, ← mapPullHom_map, mapPullHom_def, mapPullHom_def] at e
      simpa only [naturalityObjIso_hom, naturalityObjIso_inv, Category.assoc] using e
    choose S hS hEq using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦
      IsLocallyFaithful.exists_covering_map_eq (η := α) (J := J) _ _ (h' hf)
    refine ⟨Sieve.bind R S, J.bind_covering hR hS, ?_⟩
    rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    rw [← pullHom_map y f g _ rfl, ← pullHom_map y' f g _ rfl, pullHom, pullHom, hEq hf g hg]

end Instances

section LocalMorphisms

variable (η : StrongTrans F G) (J : GrothendieckTopology C) {U : C} (M N : F.obj (.mk (op U)))

/-- A locally full strong transformation is locally surjective on presheaves of local morphisms. -/
instance isLocallySurjective_presheafHomMap [η.IsLocallyFull J] :
    Presheaf.IsLocallySurjective (J.over U) (η.presheafHomMap M N) where
  imageSieve_mem {T} s := by
    obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J)
      ((η.naturalityObjIso T.hom.op.toLoc M).hom ≫ s ≫ (η.naturalityObjIso T.hom.op.toLoc N).inv)
    refine (J.over U).superset_covering (fun T' g hg ↦ ?_) (J.overEquiv_symm_mem_over T R hR)
    obtain ⟨y, hy⟩ := h g.left ((Sieve.overEquiv_symm_iff R g).1 hg)
    obtain ⟨T', t', rfl⟩ := Over.mk_surjective T'
    obtain ⟨g, rfl, rfl⟩ : ∃ (g' : T' ⟶ T.left) (w : g' ≫ T.hom = t'), g = Over.homMk g' w :=
      ⟨g.left, Over.w g, rfl⟩
    exact ⟨_, (η.presheafHomMap_app_apply M N _ _).trans
      (η.mapPullHom_compIso_of_eq T.hom T.hom g y s hy)⟩

/-- A locally faithful strong transformation is locally injective on presheaves of local
morphisms. -/
instance isLocallyInjective_presheafHomMap [η.IsLocallyFaithful J] :
    Presheaf.IsLocallyInjective (J.over U) (η.presheafHomMap M N) where
  equalizerSieve_mem {T} y y' h := by
    rw [presheafHomMap_app_apply, presheafHomMap_app_apply] at h
    obtain ⟨R, hR, h⟩ := IsLocallyFaithful.exists_covering_map_eq (η := η) (J := J) y y'
      (η.mapPullHom_eq_mapPullHom_iff.1 h)
    refine (J.over U).superset_covering (fun T' g hg ↦ ?_) (J.overEquiv_symm_mem_over _ R hR)
    rw [Presheaf.equalizerSieve_apply]
    simp only [presheafHom_map, TypeCat.ofHom_apply]
    exact congrArg (fun t ↦ _ ≫ t ≫ _) (h g.left ((Sieve.overEquiv_symm_iff R g).1 hg))

variable {M N} in
/-- A locally fully faithful strong transformation locally reflects isomorphisms: if the image of
`y` is an isomorphism, then the pullbacks of `y` along the arrows of a covering sieve are
isomorphisms. -/
lemma exists_covering_isIso_map [η.IsLocallyFull J] [η.IsLocallyFaithful J] (y : M ⟶ N)
    [IsIso ((η.app (.mk (op U))).toFunctor.map y)] :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → IsIso ((F.map f.op.toLoc).toFunctor.map y) := by
  obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J)
    (inv ((η.app (.mk (op U))).toFunctor.map y))
  choose x hx using h
  -- The local lift `x f hf` of the inverse is an inverse of `f^* y` after a further covering.
  have key ⦃V : C⦄ (f : V ⟶ U) (hf : R f) :
      ∃ S ∈ J V, ∀ ⦃W : C⦄ (g : W ⟶ V), S g →
        IsIso ((F.map g.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map y)) := by
    have h₁ : η.mapPullHom ((F.map f.op.toLoc).toFunctor.map y ≫ x f hf) = η.mapPullHom (𝟙 _) := by
      rw [mapPullHom_comp, hx, mapPullHom_map, ← Functor.map_comp, IsIso.hom_inv_id,
        Functor.map_id, mapPullHom_id]
    have h₂ : η.mapPullHom (x f hf ≫ (F.map f.op.toLoc).toFunctor.map y) = η.mapPullHom (𝟙 _) := by
      rw [mapPullHom_comp, hx, mapPullHom_map, ← Functor.map_comp, IsIso.inv_hom_id,
        Functor.map_id, mapPullHom_id]
    obtain ⟨S₁, hS₁, e₁⟩ := IsLocallyFaithful.exists_covering_map_eq (η := η) (J := J) _ _
      (η.mapPullHom_eq_mapPullHom_iff.1 h₁)
    obtain ⟨S₂, hS₂, e₂⟩ := IsLocallyFaithful.exists_covering_map_eq (η := η) (J := J) _ _
      (η.mapPullHom_eq_mapPullHom_iff.1 h₂)
    refine ⟨S₁ ⊓ S₂, J.intersection_covering hS₁ hS₂, fun W g ⟨hg₁, hg₂⟩ ↦
      ⟨(F.map g.op.toLoc).toFunctor.map (x f hf), ?_, ?_⟩⟩
    · rw [← Functor.map_comp, e₁ g hg₁, Functor.map_id]
    · rw [← Functor.map_comp, e₂ g hg₂, Functor.map_id]
  choose S hS hIso using key
  refine ⟨Sieve.bind R S, J.bind_covering hR hS, ?_⟩
  rintro W _ ⟨V, g, f, hf, hg, rfl⟩
  rw [← pullHom_map y f g (g ≫ f) rfl]
  exact (isIso_pullHom_iff _ g (g ≫ f) (g ≫ f) rfl rfl).2 (hIso f hf g hg)

end LocalMorphisms

section LiftHom

variable (η : StrongTrans F P) (J : GrothendieckTopology C) (ψ : StrongTrans F G)

/-- Two local morphisms with the same image under a locally faithful strong transformation have the
same image under every strong transformation into a prestack. -/
lemma mapPullHom_eq_of_mapPullHom_eq [η.IsLocallyFaithful J] [G.IsPrestack J]
    ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄
    ⦃f₂ : Y ⟶ X₂⦄
    {y y' : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂}
    (h : η.mapPullHom y = η.mapPullHom y') : ψ.mapPullHom y = ψ.mapPullHom y' := by
  obtain ⟨R, hR, h₁⟩ := IsLocallyFaithful.exists_covering_map_eq (η := η) (J := J) y y'
    (η.mapPullHom_eq_mapPullHom_iff.1 h)
  exact ψ.mapPullHom_eq_mapPullHom_iff.2 <|
    IsPrestack.hom_ext hR fun T g hg ↦ by rw [← mapPullHom_map, ← mapPullHom_map, h₁ g hg]

variable [η.IsLocallyFull J] [η.IsLocallyFaithful J] [G.IsPrestack J] {U : C}
  {M N Q : F.obj (.mk (op U))}

include J in
private lemma exists_liftHom
    (z : (η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N) :
    ∃ t : (ψ.app (.mk (op U))).toFunctor.obj M ⟶ (ψ.app (.mk (op U))).toFunctor.obj N,
      ∀ ⦃V : C⦄ (f : V ⟶ U)
        (y : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N),
        η.mapPullHom y = (P.map f.op.toLoc).toFunctor.map z →
          (G.map f.op.toLoc).toFunctor.map t = ψ.mapPullHom y := by
  obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) z
  choose y hy using h
  -- The pullback of a local lift of `z` is a local lift of `z`.
  have key ⦃V : C⦄ (f : V ⟶ U)
      (x : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N)
      (hx : η.mapPullHom x = (P.map f.op.toLoc).toFunctor.map z) ⦃W : C⦄ (g : W ⟶ V) (f' : W ⟶ U)
      (e : g ≫ f = f') :
      η.mapPullHom (pullHom x g f' f' e e) = (P.map f'.op.toLoc).toFunctor.map z := by
    rw [mapPullHom_pullHom, hx, pullHom_map]
  obtain ⟨t, ht⟩ := IsPrestack.exists_map_eq hR (fun T g hg ↦ ψ.mapPullHom (y g hg))
    fun T g hg T' h g' hg' e ↦ by
      rw [← mapPullHom_pullHom]
      exact mapPullHom_eq_of_mapPullHom_eq η J ψ
        ((key g _ (hy g hg) h g' e).trans (hy g' hg').symm)
  refine ⟨t, fun V f x hx ↦ IsPrestack.hom_ext (J.pullback_stable f hR) fun W g hg ↦ ?_⟩
  have e : pullHom ((G.map f.op.toLoc).toFunctor.map t) g (g ≫ f) (g ≫ f) rfl rfl =
      pullHom (ψ.mapPullHom x) g (g ≫ f) (g ≫ f) rfl rfl := by
    rw [pullHom_map, ht (g ≫ f) hg, ← mapPullHom_pullHom]
    exact mapPullHom_eq_of_mapPullHom_eq η J ψ ((hy _ hg).trans (key f x hx g _ rfl).symm)
  rw [map_eq_pullHom _ g (g ≫ f) (g ≫ f) rfl rfl, e, ← map_eq_pullHom]

/-- The extension of a strong transformation `ψ : F ⟶ G` into a prestack to the morphisms between
images under a locally fully faithful `η : F ⟶ P`: the morphism `ψ M ⟶ ψ N` glued from the images
under `ψ` of the local lifts of `z : η M ⟶ η N` along `η`. -/
noncomputable def liftHom
    (z : (η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N) :
    (ψ.app (.mk (op U))).toFunctor.obj M ⟶ (ψ.app (.mk (op U))).toFunctor.obj N :=
  (exists_liftHom η J ψ z).choose

/-- The pullback of `η.liftHom J ψ z` along `f` is the image under `ψ` of every local lift of `z`
over `f`. -/
lemma map_liftHom
    (z : (η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N)
    {V : C} (f : V ⟶ U)
    (y : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N)
    (hy : η.mapPullHom y = (P.map f.op.toLoc).toFunctor.map z) :
    (G.map f.op.toLoc).toFunctor.map (η.liftHom J ψ z) = ψ.mapPullHom y :=
  (exists_liftHom η J ψ z).choose_spec f y hy

/-- `η.liftHom J ψ z` is the only morphism whose pullbacks along the arrows of a covering sieve are
the images under `ψ` of local lifts of `z`. -/
lemma liftHom_eq
    {z : (η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N}
    {t : (ψ.app (.mk (op U))).toFunctor.obj M ⟶ (ψ.app (.mk (op U))).toFunctor.obj N}
    {R : Sieve U} (hR : R ∈ J U)
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ y : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N,
        η.mapPullHom y = (P.map f.op.toLoc).toFunctor.map z ∧
          (G.map f.op.toLoc).toFunctor.map t = ψ.mapPullHom y) :
    η.liftHom J ψ z = t :=
  IsPrestack.hom_ext hR fun _ f hf ↦
    let ⟨y, hy, ht⟩ := h f hf
    (map_liftHom η J ψ z f y hy).trans ht.symm

/-- On images of morphisms of `F`, the extension is `ψ`. -/
@[simp]
lemma liftHom_map (y : M ⟶ N) :
    η.liftHom J ψ ((η.app (.mk (op U))).toFunctor.map y) =
      (ψ.app (.mk (op U))).toFunctor.map y :=
  liftHom_eq η J ψ (J.top_mem U) fun _ f _ ↦
    ⟨_, η.mapPullHom_map y f, (ψ.mapPullHom_map y f).symm⟩

@[simp]
lemma liftHom_id : η.liftHom J ψ (𝟙 ((η.app (.mk (op U))).toFunctor.obj M)) = 𝟙 _ := by
  rw [← Functor.map_id, liftHom_map, Functor.map_id]

@[simp, reassoc]
lemma liftHom_comp
    (z : (η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N)
    (z' : (η.app (.mk (op U))).toFunctor.obj N ⟶ (η.app (.mk (op U))).toFunctor.obj Q) :
    η.liftHom J ψ (z ≫ z') = η.liftHom J ψ z ≫ η.liftHom J ψ z' := by
  obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) z
  obtain ⟨R', hR', h'⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) z'
  refine liftHom_eq η J ψ (J.intersection_covering hR hR') fun V f ⟨hf, hf'⟩ ↦ ?_
  obtain ⟨y, hy⟩ := h f hf
  obtain ⟨y', hy'⟩ := h' f hf'
  exact ⟨y ≫ y', by rw [mapPullHom_comp, hy, hy', Functor.map_comp], by
    rw [Functor.map_comp, map_liftHom η J ψ z f y hy, map_liftHom η J ψ z' f y' hy',
      mapPullHom_comp]⟩

/-- The extension is compatible with pullback along `q : V ⟶ U`, through the naturality
isomorphisms of `η` and of `ψ`. -/
lemma liftHom_naturality {V : C} (q : V ⟶ U)
    (z : (η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N) :
    η.liftHom J ψ ((η.naturalityObjIso q.op.toLoc M).hom ≫
        (P.map q.op.toLoc).toFunctor.map z ≫ (η.naturalityObjIso q.op.toLoc N).inv) =
      (ψ.naturalityObjIso q.op.toLoc M).hom ≫
        (G.map q.op.toLoc).toFunctor.map (η.liftHom J ψ z) ≫
          (ψ.naturalityObjIso q.op.toLoc N).inv := by
  obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) z
  refine liftHom_eq η J ψ (J.pullback_stable q hR) fun W g hg ↦ ?_
  obtain ⟨y, hy⟩ := h (g ≫ q) hg
  -- A local lift of `z` along `g ≫ q`, as a morphism between iterated pullbacks, is a local lift
  -- of the pullback of `z` along `q`. The same computation applies to `ψ`.
  have key {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (θ : StrongTrans F H)
      (b : (θ.app (.mk (op U))).toFunctor.obj M ⟶ (θ.app (.mk (op U))).toFunctor.obj N)
      (hb : θ.mapPullHom y = (H.map (g ≫ q).op.toLoc).toFunctor.map b) :
      θ.mapPullHom (f₁ := g) (f₂ := g) (M₁ := (F.map q.op.toLoc).toFunctor.obj M)
        (M₂ := (F.map q.op.toLoc).toFunctor.obj N)
        ((F.mapComp' q.op.toLoc g.op.toLoc (g ≫ q).op.toLoc).inv.toNatTrans.app M ≫ y ≫
          (F.mapComp' q.op.toLoc g.op.toLoc (g ≫ q).op.toLoc).hom.toNatTrans.app N) =
        (H.map g.op.toLoc).toFunctor.map ((θ.naturalityObjIso q.op.toLoc M).hom ≫
          (H.map q.op.toLoc).toFunctor.map b ≫ (θ.naturalityObjIso q.op.toLoc N).inv) := by
    rw [mapPullHom_comp, mapPullHom_comp, mapPullHom_mapComp'_inv _ _ _ _ rfl,
      mapPullHom_mapComp'_hom _ _ _ _ rfl, hb, Functor.map_comp, Functor.map_comp,
      map_eq_pullHom ((H.map q.op.toLoc).toFunctor.map b) g (g ≫ q) (g ≫ q) rfl rfl, pullHom_map]
    simp only [naturalityObjIso_hom, naturalityObjIso_inv, Category.assoc]
  exact ⟨_, key η z hy, (key ψ _ (map_liftHom η J ψ z _ y hy).symm).symm⟩

variable [P.IsPrestack J] [ψ.IsLocallyFull J] [ψ.IsLocallyFaithful J]

/-- Extending along `η` and then along `ψ` is the identity. -/
@[simp]
lemma liftHom_liftHom
    (z : (η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N) :
    ψ.liftHom J η (η.liftHom J ψ z) = z := by
  obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) z
  refine liftHom_eq ψ J η hR fun V f hf ↦ ?_
  obtain ⟨y, hy⟩ := h f hf
  exact ⟨y, (map_liftHom η J ψ z f y hy).symm, hy.symm⟩

variable (M N) in
/-- For two locally fully faithful strong transformations `η : F ⟶ P` and `ψ : F ⟶ G` into
prestacks, the morphisms `η M ⟶ η N` are the morphisms `ψ M ⟶ ψ N`. -/
noncomputable def liftHomEquiv :
    ((η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N) ≃
      ((ψ.app (.mk (op U))).toFunctor.obj M ⟶ (ψ.app (.mk (op U))).toFunctor.obj N) where
  toFun := η.liftHom J ψ
  invFun := ψ.liftHom J η
  left_inv := liftHom_liftHom η J ψ
  right_inv := liftHom_liftHom ψ J η

@[simp]
lemma liftHomEquiv_apply
    (z : (η.app (.mk (op U))).toFunctor.obj M ⟶ (η.app (.mk (op U))).toFunctor.obj N) :
    η.liftHomEquiv J ψ M N z = η.liftHom J ψ z := (rfl)

@[simp]
lemma liftHomEquiv_symm_apply
    (t : (ψ.app (.mk (op U))).toFunctor.obj M ⟶ (ψ.app (.mk (op U))).toFunctor.obj N) :
    (η.liftHomEquiv J ψ M N).symm t = ψ.liftHom J η t := (rfl)

end LiftHom

section FullyFaithful

variable (η : StrongTrans F G) (J : GrothendieckTopology C)

/-- A locally faithful strong transformation out of a prestack is faithful on fibres. -/
theorem faithful_of_isLocallyFaithful [η.IsLocallyFaithful J] [F.IsPrestack J] (U : C) :
    (η.app (.mk (op U))).toFunctor.Faithful where
  map_injective {_ _ y y'} h := by
    obtain ⟨R, hR, hR'⟩ := IsLocallyFaithful.exists_covering_map_eq (η := η) (J := J) y y' h
    exact IsPrestack.hom_ext hR hR'

/-- A locally fully faithful strong transformation of prestacks is full on fibres: the local lifts
of a morphism `η M ⟶ η N` glue. -/
theorem full_of_isLocallyFull [η.IsLocallyFull J] [η.IsLocallyFaithful J] [F.IsPrestack J]
    [G.IsPrestack J] (U : C) : (η.app (.mk (op U))).toFunctor.Full where
  map_surjective {M N} z := by
    have (a : LocallyDiscrete Cᵒᵖ) : ((StrongTrans.id F).app a).toFunctor.IsEquivalence :=
      Functor.isEquivalence_refl
    -- The lift is the extension of the identity of `F` along `η`, and extending `η` along the
    -- identity of `F` is applying `η`.
    exact ⟨η.liftHom J (StrongTrans.id F) z,
      ((StrongTrans.id F).liftHom_map J η _).symm.trans
        (liftHom_liftHom η J (StrongTrans.id F) z)⟩

end FullyFaithful

end CategoryTheory.Pseudofunctor.StrongTrans
