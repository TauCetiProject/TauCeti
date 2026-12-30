/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.LocallyFullyFaithful

/-!
# Locally essentially surjective strong transformations into and out of a prestack

Let `η : F ⟶ P` be a strong transformation of pseudofunctors `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` which is
locally essentially surjective for a Grothendieck topology `J` (`StrongTrans.IsLocallyEssSurj`):
every object of `P` over `U` is isomorphic to an image under `η` after pullback along every arrow
of some covering sieve of `U`. For a prestack `G` for `J`, precomposition with `η`,
`Bicategory.precomp G η : (P ⟶ G) ⥤ (F ⟶ G)`, sends a modification `Δ : Φ ⟶ Φ'` to its
restriction `η ◁ Δ`. This file shows that it is faithful (`StrongTrans.faithful_precomp`), and
full when `η` is also locally full (`StrongTrans.full_precomp`), for instance when its components
are full.

A component of `Δ` at an object `A` of `P` over `U` is determined by its pullbacks along a covering
sieve of `U`, as `G` is a prestack; along the arrows `g` of the sieve on which `g^* A` is in the
essential image of `η`, these pullbacks are determined by the naturality of `Δ` and by its values
at images under `η`, that is, by `η ◁ Δ`. Conversely, when `η` is locally full, the components of a
modification `Γ : η ≫ Φ ⟶ η ≫ Φ'` are natural with respect to all morphisms between images under
`η`, as this may be checked locally in the prestack `G`. So they extend to the objects in the
essential image of `η`, and these extensions glue along the covering sieves to a modification
`Φ ⟶ Φ'` restricting to `Γ`.

Applied to the unit of the stackification of a prestack, which has fully faithful components and
is locally essentially surjective, this gives the full faithfulness part of the universal property
of the stackification (`TauCeti.Stack.stackificationUniversal`).

The file also shows that thinness of fibres passes along `η` when `P` is a prestack and `η` is
locally full: if parallel morphisms in the fibres of `F` are equal, the same holds in the fibres of
`P` (`StrongTrans.isThin_obj_of_isLocallyEssSurj`).

## Main declarations

* `CategoryTheory.Pseudofunctor.StrongTrans.IsLocallyEssSurj`: local essential surjectivity
  of a strong transformation for a Grothendieck topology.
* `CategoryTheory.Pseudofunctor.StrongTrans.exists_covering_nonempty`: a strong transformation
  carries local nonemptiness of its source to its target.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_of_exists_covering_iso`: a strong
  transformation from a locally nonempty pseudofunctor to a locally connected one is locally
  essentially surjective.
* `CategoryTheory.Pseudofunctor.StrongTrans.localImageSieve`: the sieve of arrows along which an
  object of `G` lifts along `η` up to isomorphism; `η` is locally essentially surjective exactly
  when these sieves are covering (`isLocallyEssSurj_iff_localImageSieve_mem`).
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_comp`: closure under composition.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_of_isLocallyEssSurj_fac`: if `α ≫ β`
  is isomorphic to a locally essentially surjective strong transformation, then `β` is locally
  essentially surjective.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_whiskerLeft`: restriction along a
  cocontinuous functor preserves local essential surjectivity.
* `CategoryTheory.Pseudofunctor.StrongTrans.faithful_precomp`,
  `CategoryTheory.Pseudofunctor.StrongTrans.full_precomp`: precomposition with a locally
  essentially surjective strong transformation, respectively one which is also locally full,
  is faithful, respectively full, on strong transformations into a prestack.
* `CategoryTheory.Pseudofunctor.StrongTrans.isThin_obj_of_isLocallyEssSurj`: a prestack that
  receives a locally full and locally essentially surjective strong transformation, from a
  pseudofunctor with thin fibres, has thin fibres.

## References

* [Stacks Project, Lemma 0435](https://stacks.math.columbia.edu/tag/0435)
-/

public section

noncomputable section

universe v' u' v u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- A strong transformation `η : F ⟶ G` is *locally essentially surjective* for a Grothendieck
topology `J` if every object of `G` over `U` lifts along `η` up to isomorphism after pullback
along every arrow of some `J`-covering sieve of `U`. -/
class IsLocallyEssSurj (η : StrongTrans F G) (J : GrothendieckTopology C) : Prop where
  /-- Every object `y` of `G` over `U` lifts along `η`, up to isomorphism, after pullback along
  every arrow of some covering sieve of `U`. -/
  exists_covering_lift {U : C} (y : G.obj (.mk (op U))) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ x : F.obj (.mk (op V)),
      Nonempty ((η.app (.mk (op V))).toFunctor.obj x ≅ (G.map f.op.toLoc).toFunctor.obj y)

section LocalImageSieve

variable {J : GrothendieckTopology C} (η : StrongTrans F G)

/-- A strong transformation whose components are essentially surjective is locally essentially
surjective, for every topology. -/
theorem isLocallyEssSurj_of_essSurj (hη : ∀ U : C, (η.app (.mk (op U))).toFunctor.EssSurj) :
    η.IsLocallyEssSurj J where
  exists_covering_lift {U} y := ⟨⊤, J.top_mem U, fun V f _ ↦
    have := hη V
    ⟨(η.app (.mk (op V))).toFunctor.objPreimage ((G.map f.op.toLoc).toFunctor.obj y),
      ⟨(η.app (.mk (op V))).toFunctor.objObjPreimageIso _⟩⟩⟩

/-- An isomorphism `e : G(g)(η_V x) ≅ G(g)(G(f) z)` between the restrictions along `g : W ⟶ V`
of `η_V x` and `G(f) z` gives an isomorphism `η_W (F(g) x) ≅ G(g ≫ f) z`, through `c_g(x)` and
the composition isomorphism of `G`. -/
noncomputable def restrictImageIso {U V W : C} {z : G.obj (.mk (op U))} {f : V ⟶ U}
    {x : F.obj (.mk (op V))} (g : W ⟶ V)
    (e : (G.map g.op.toLoc).toFunctor.obj ((η.app (.mk (op V))).toFunctor.obj x) ≅
      (G.map g.op.toLoc).toFunctor.obj ((G.map f.op.toLoc).toFunctor.obj z)) :
    (η.app (.mk (op W))).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj x) ≅
      (G.map (g ≫ f).op.toLoc).toFunctor.obj z :=
  η.naturalityObjIso g.op.toLoc x ≪≫ e ≪≫
    ((Cat.Hom.toNatIso (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc)).app z).symm

/-- The forward arrow of `restrictImageIso`, as the composite of its three factors. -/
theorem restrictImageIso_hom {U V W : C} {z : G.obj (.mk (op U))} {f : V ⟶ U}
    {x : F.obj (.mk (op V))} (g : W ⟶ V)
    (e : (G.map g.op.toLoc).toFunctor.obj ((η.app (.mk (op V))).toFunctor.obj x) ≅
      (G.map g.op.toLoc).toFunctor.obj ((G.map f.op.toLoc).toFunctor.obj z)) :
    (η.restrictImageIso g e).hom =
      (η.naturalityObjIso g.op.toLoc x).hom ≫ e.hom ≫
        (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).inv.toNatTrans.app z := by
  simp [restrictImageIso]

include η in
/-- **Local nonemptiness passes along any strong transformation** `η : F ⟶ G`: if `F` has objects
over the arrows of a covering sieve of `U`, then so does `G`. -/
theorem exists_covering_nonempty {U : C}
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → Nonempty (F.obj (.mk (op V)))) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → Nonempty (G.obj (.mk (op V))) :=
  h.imp fun _ ⟨hR, h⟩ ↦ ⟨hR, fun V f hf ↦ (h f hf).map (η.app (.mk (op V))).toFunctor.obj⟩

/-- A strong transformation from a locally nonempty pseudofunctor to a pseudofunctor in which
any two objects are locally isomorphic is locally essentially surjective. -/
theorem isLocallyEssSurj_of_exists_covering_iso
    (hne : ∀ U : C, ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty (F.obj (.mk (op V))))
    (hiso : ∀ {U : C} (x y : G.obj (.mk (op U))), ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((G.map f.op.toLoc).toFunctor.obj x ≅ (G.map f.op.toLoc).toFunctor.obj y)) :
    η.IsLocallyEssSurj J where
  exists_covering_lift {U} z := by
    obtain ⟨R, hR, hne⟩ := hne U
    choose S hS hiso using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦
      hiso ((η.app (.mk (op V))).toFunctor.obj (hne f hf).some) ((G.map f.op.toLoc).toFunctor.obj z)
    refine ⟨Sieve.bind R S, J.bind_covering hR hS, ?_⟩
    rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    obtain ⟨e⟩ := hiso hf g hg
    exact ⟨_, ⟨η.restrictImageIso g e⟩⟩

/-- The **local-image sieve** of `z` over `U`: the arrows `f : V ⟶ U` such that `G(f) z` is
isomorphic to the image `η_V x` of some object `x` over `V`, that is, lies in the essential image
of `η_V`. -/
def localImageSieve {U : C} (z : G.obj (.mk (op U))) : Sieve U where
  arrows V f := (η.app (.mk (op V))).toFunctor.essImage ((G.map f.op.toLoc).toFunctor.obj z)
  downward_closed := fun ⟨_, ⟨e⟩⟩ g ↦
    ⟨_, ⟨η.restrictImageIso g ((G.map g.op.toLoc).toFunctor.mapIso e)⟩⟩

theorem mem_localImageSieve_iff {U V : C} (z : G.obj (.mk (op U))) (f : V ⟶ U) :
    η.localImageSieve z f ↔ ∃ x : F.obj (.mk (op V)),
      Nonempty ((η.app (.mk (op V))).toFunctor.obj x ≅ (G.map f.op.toLoc).toFunctor.obj z) :=
  Iff.rfl

/-- The identity of `U` lies in the local-image sieve of `z` exactly when `z` is isomorphic to
`η_U y` for some `y` over `U`. -/
theorem id_mem_localImageSieve_iff {U : C} (z : G.obj (.mk (op U))) :
    η.localImageSieve z (𝟙 U) ↔
      ∃ y : F.obj (.mk (op U)), Nonempty ((η.app (.mk (op U))).toFunctor.obj y ≅ z) := by
  let d := (Cat.Hom.toNatIso (G.mapId' (𝟙 U).op.toLoc (by simp))).app z
  exact ⟨fun ⟨y, ⟨e⟩⟩ ↦ ⟨y, ⟨e ≪≫ d⟩⟩, fun ⟨y, ⟨e⟩⟩ ↦ ⟨y, ⟨e ≪≫ d.symm⟩⟩⟩

/-- A strong transformation is locally essentially surjective exactly when the local-image sieve
of every object of `G` is covering. -/
theorem isLocallyEssSurj_iff_localImageSieve_mem :
    η.IsLocallyEssSurj J ↔ ∀ {U : C} (z : G.obj (.mk (op U))), η.localImageSieve z ∈ J U :=
  ⟨fun _ _ z ↦
    have ⟨_, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J) z
    J.superset_covering (fun _ f hf ↦ h f hf) hR,
    fun h ↦ ⟨fun z ↦ ⟨_, h z, fun _ _ hf ↦ hf⟩⟩⟩

variable (J) in
/-- **The local-image sieve is covering** when `η` is locally essentially surjective, in
particular when `F` and `G` are gerbes (`StrongTrans.isLocallyEssSurj_of_isGerbe`). -/
theorem localImageSieve_mem [η.IsLocallyEssSurj J] {U : C} (z : G.obj (.mk (op U))) :
    η.localImageSieve z ∈ J U :=
  (η.isLocallyEssSurj_iff_localImageSieve_mem.1 inferInstance) z

end LocalImageSieve

/-- The identity strong transformation is locally essentially surjective for every topology. -/
instance isLocallyEssSurj_id (J : GrothendieckTopology C) :
    (StrongTrans.id F).IsLocallyEssSurj J :=
  isLocallyEssSurj_of_essSurj _ fun _ ↦ by
    dsimp only [StrongTrans.id, Cat.Hom.id_toFunctor]
    infer_instance

/-- The composite of locally essentially surjective strong transformations for the same
Grothendieck topology is locally essentially surjective. -/
instance isLocallyEssSurj_comp {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (α : F ⟶ G) (β : G ⟶ H) {J : GrothendieckTopology C}
    [α.IsLocallyEssSurj J] [β.IsLocallyEssSurj J] :
    (α ≫ β).IsLocallyEssSurj J where
  exists_covering_lift {U} z := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := β) (J := J) z
    choose y e using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦ h f hf
    choose S hS hLift using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦
      IsLocallyEssSurj.exists_covering_lift (η := α) (J := J) (y hf)
    -- Bind the cover for lifting along β with the covers for the local lifts along α.
    refine ⟨Sieve.bind R S, J.bind_covering hR hS, ?_⟩
    rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    obtain ⟨x, ⟨a⟩⟩ := hLift hf g hg
    obtain ⟨b⟩ := e hf
    exact ⟨x, ⟨(β.app (.mk (op W))).toFunctor.mapIso a ≪≫
      β.restrictImageIso g ((H.map g.op.toLoc).toFunctor.mapIso b)⟩⟩

/-- If a composite `α ≫ β` is isomorphic to a locally essentially surjective strong
transformation `γ`, then `β` is locally essentially surjective: a local lift `x` along `γ` gives
the local lift `α x` along `β`. -/
theorem isLocallyEssSurj_of_isLocallyEssSurj_fac {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    {α : F ⟶ G} {β : G ⟶ H} {γ : F ⟶ H} (e : α ≫ β ≅ γ) {J : GrothendieckTopology C}
    [γ.IsLocallyEssSurj J] : β.IsLocallyEssSurj J where
  exists_covering_lift {U} z := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := γ) (J := J) z
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨x, ⟨a⟩⟩ := h f hf
    exact ⟨(α.app (.mk (op V))).toFunctor.obj x,
      ⟨(Cat.Hom.toNatIso (isoApp e (.mk (op V)))).app x ≪≫ a⟩⟩

/-- Local essential surjectivity is invariant under invertible modifications. -/
theorem isLocallyEssSurj_of_iso {J : GrothendieckTopology C} {η η' : F ⟶ G} (e : η ≅ η')
    [η.IsLocallyEssSurj J] : η'.IsLocallyEssSurj J :=
  isLocallyEssSurj_of_isLocallyEssSurj_fac (α := 𝟙 F) (λ_ η' ≪≫ e.symm)

/-- **Restriction preserves local essential surjectivity.** If `η : F ⟶ G` is locally essentially
surjective for `J` and `P : D ⥤ C` is cocontinuous for `K` and `J`, then the restriction of `η`
along `P` is locally essentially surjective for `K`: a covering sieve of `P U` on which an object
lifts pulls back to a covering sieve of `U`. -/
theorem isLocallyEssSurj_whiskerLeft {D : Type*} [Category* D] (P : D ⥤ C)
    (K : GrothendieckTopology D) (J : GrothendieckTopology C) (η : F ⟶ G) [η.IsLocallyEssSurj J]
    [P.IsCocontinuous K J] : (P.op.toPseudofunctor.whiskerLeft η).IsLocallyEssSurj K where
  exists_covering_lift {U} y := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J) y
    exact ⟨R.functorPullback P, P.cover_lift K J hR, fun V f hf ↦ h (P.map f) hf⟩

variable {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {η : F ⟶ P} {Φ Φ' : P ⟶ G} (Γ : η ≫ Φ ⟶ η ≫ Φ')

/-- The component at `M` of a modification `Γ : η ≫ Φ ⟶ η ≫ Φ'`, with its source and target
written as images of `η M`. -/
private def appObj {a : LocallyDiscrete Cᵒᵖ} (M : F.obj a) :
    (Φ.app a).toFunctor.obj ((η.app a).toFunctor.obj M) ⟶
      (Φ'.app a).toFunctor.obj ((η.app a).toFunctor.obj M) :=
  (Γ.as.app a).toNatTrans.app M

/-- The naturality square of a modification `Γ : η ≫ Φ ⟶ η ≫ Φ'` along `f`, on an object. -/
private lemma appObj_comp_naturalityObjIso_hom {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (M : F.obj a) :
    appObj Γ ((F.map f).toFunctor.obj M) ≫ (Φ'.app b).toFunctor.map (η.naturalityObjIso f M).hom ≫
        (Φ'.naturalityObjIso f ((η.app a).toFunctor.obj M)).hom =
      (Φ.app b).toFunctor.map (η.naturalityObjIso f M).hom ≫
        (Φ.naturalityObjIso f ((η.app a).toFunctor.obj M)).hom ≫
          (G.map f).toFunctor.map (appObj Γ M) := by
  have h := app_comp_naturalityObjIso_hom Γ f M
  simp only [naturalityObjIso_hom, comp_naturality_hom_app] at h
  rw [naturalityObjIso_hom, naturalityObjIso_hom, naturalityObjIso_hom]
  -- `h` is the claim, up to unfolding `appObj` and the composites in `Cat`.
  exact h.trans (Category.assoc _ _ _)

/-- The pullback along `f` of a component of a modification `Γ : η ≫ Φ ⟶ η ≫ Φ'`. -/
private lemma map_appObj {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (M : F.obj a) :
    (G.map f).toFunctor.map (appObj Γ M) =
      (Φ.naturalityObjIso f ((η.app a).toFunctor.obj M)).inv ≫
        (Φ.app b).toFunctor.map (η.naturalityObjIso f M).inv ≫
          appObj Γ ((F.map f).toFunctor.obj M) ≫
            (Φ'.app b).toFunctor.map (η.naturalityObjIso f M).hom ≫
              (Φ'.naturalityObjIso f ((η.app a).toFunctor.obj M)).hom := by
  rw [appObj_comp_naturalityObjIso_hom, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

/-- The value at an object in the essential image of `η` of the modification `Φ ⟶ Φ'` extending
`Γ : η ≫ Φ ⟶ η ≫ Φ'`. -/
private def localApp {a : LocallyDiscrete Cᵒᵖ} {B : P.obj a}
    (hB : (η.app a).toFunctor.essImage B) :
    (Φ.app a).toFunctor.obj B ⟶ (Φ'.app a).toFunctor.obj B :=
  (Φ.app a).toFunctor.map hB.getIso.inv ≫ appObj Γ hB.witness ≫
    (Φ'.app a).toFunctor.map hB.getIso.hom

section LocallyFull

variable (J : GrothendieckTopology C) [η.IsLocallyFull J] [G.IsPrestack J]

include J

/-- The components of a modification `Γ : η ≫ Φ ⟶ η ≫ Φ'` are natural with respect to all
morphisms between objects in the image of `η`, not only images of morphisms. -/
private lemma appObj_naturality {a : LocallyDiscrete Cᵒᵖ} {M M' : F.obj a}
    (z : (η.app a).toFunctor.obj M ⟶ (η.app a).toFunctor.obj M') :
    (Φ.app a).toFunctor.map z ≫ appObj Γ M' = appObj Γ M ≫ (Φ'.app a).toFunctor.map z := by
  obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) z
  refine IsPrestack.hom_ext hR fun V f hf ↦ ?_
  obtain ⟨y, hy⟩ := h f hf
  -- The pullback of `z` along `f` lifts to `y`, and `Γ` is natural with respect to `y`.
  have hΓ := map_app_comp_mapPullHom Γ y
  rw [comp_mapPullHom, comp_mapPullHom, hy, mapPullHom_map, mapPullHom_map] at hΓ
  rw [Functor.map_comp, Functor.map_comp]
  exact hΓ.symm

/-- `localApp` may be computed from any presentation of its object as an image under `η`. -/
private lemma localApp_eq {a : LocallyDiscrete Cᵒᵖ} {B : P.obj a}
    (hB : (η.app a).toFunctor.essImage B) {M : F.obj a} (e : (η.app a).toFunctor.obj M ≅ B) :
    localApp Γ hB = (Φ.app a).toFunctor.map e.inv ≫ appObj Γ M ≫
      (Φ'.app a).toFunctor.map e.hom := by
  have h := appObj_naturality Γ J (hB.getIso.hom ≫ e.inv)
  have he : e.inv = hB.getIso.inv ≫ hB.getIso.hom ≫ e.inv := by simp
  rw [localApp, he, Functor.map_comp, Category.assoc, reassoc_of% h, ← Functor.map_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The values `localApp` are natural. -/
private lemma localApp_naturality {a : LocallyDiscrete Cᵒᵖ} {B B' : P.obj a}
    (hB : (η.app a).toFunctor.essImage B) (hB' : (η.app a).toFunctor.essImage B') (x : B ⟶ B') :
    (Φ.app a).toFunctor.map x ≫ localApp Γ hB' = localApp Γ hB ≫ (Φ'.app a).toFunctor.map x := by
  have h := appObj_naturality Γ J (hB.getIso.hom ≫ x ≫ hB'.getIso.inv)
  have hx : x ≫ hB'.getIso.inv = hB.getIso.inv ≫ hB.getIso.hom ≫ x ≫ hB'.getIso.inv := by simp
  rw [localApp, localApp, ← Functor.map_comp_assoc, hx, Functor.map_comp, Category.assoc,
    reassoc_of% h]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Category.comp_id]

/-- The values `localApp` are compatible with pullbacks. -/
private lemma map_localApp {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) {B : P.obj a}
    (hB : (η.app a).toFunctor.essImage B) :
    (G.map f).toFunctor.map (localApp Γ hB) =
      (Φ.naturalityObjIso f B).inv ≫ localApp Γ (map_obj_mem_essImage η f hB) ≫
        (Φ'.naturalityObjIso f B).hom := by
  rw [localApp_eq Γ J (map_obj_mem_essImage η f hB)
    (η.naturalityObjIso f _ ≪≫ (P.map f).toFunctor.mapIso hB.getIso), localApp]
  simp only [Functor.map_comp, map_appObj, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Category.assoc]
  rw [naturalityObjIso_inv_naturality_assoc, naturalityObjIso_hom_naturality]

end LocallyFull

section Prestack

open LocallyDiscreteOpToCat

section Glue

variable (J : GrothendieckTopology C) [η.IsLocallyFull J] [G.IsPrestack J]

include J in
/-- The local values `localApp` along the arrows of `η.localImageSieve A` are compatible. -/
private lemma pullHom_localApp {U T T' : C} (A : P.obj (.mk (op U))) (g : T ⟶ U)
    (hg : η.localImageSieve A g) (h : T' ⟶ T) :
    pullHom ((Φ.naturalityObjIso g.op.toLoc A).inv ≫ localApp Γ hg ≫
        (Φ'.naturalityObjIso g.op.toLoc A).hom) h (h ≫ g) (h ≫ g) =
      (Φ.naturalityObjIso (h ≫ g).op.toLoc A).inv ≫
        localApp Γ ((η.localImageSieve A).downward_closed hg h) ≫
          (Φ'.naturalityObjIso (h ≫ g).op.toLoc A).hom := by
  rw [pullHom_naturalityObjIso, map_localApp Γ J h.op.toLoc hg]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% (localApp_naturality Γ J ((η.localImageSieve A).downward_closed hg h)
    (map_obj_mem_essImage η h.op.toLoc hg) (P.compIso g.op h.op (h ≫ g).op op_comp.symm A).hom),
    ← Functor.map_comp_assoc, Iso.hom_inv_id, Functor.map_id, Category.id_comp]

variable (η) in
include J in
/-- The component at `A` of the modification `Φ ⟶ Φ'` extending `Γ : η ≫ Φ ⟶ η ≫ Φ'`, glued from
the local values `localApp`. -/
private lemma exists_glueApp [η.IsLocallyEssSurj J] {U : C} (A : P.obj (.mk (op U))) :
    ∃ φ : (Φ.app _).toFunctor.obj A ⟶ (Φ'.app _).toFunctor.obj A,
      ∀ ⦃T : C⦄ (g : T ⟶ U) (hg : η.localImageSieve A g),
        (G.map g.op.toLoc).toFunctor.map φ = (Φ.naturalityObjIso g.op.toLoc A).inv ≫
          localApp Γ hg ≫ (Φ'.naturalityObjIso g.op.toLoc A).hom :=
  IsPrestack.exists_map_eq (η.localImageSieve_mem J A)
    (fun _ g hg ↦ (Φ.naturalityObjIso g.op.toLoc A).inv ≫ localApp Γ hg ≫
      (Φ'.naturalityObjIso g.op.toLoc A).hom)
    (fun _ g hg _ h _ _ e ↦ by
      subst e
      exact pullHom_localApp Γ J A g hg h)

variable [η.IsLocallyEssSurj J]

/-- The component at `A` of the modification `Φ ⟶ Φ'` extending `Γ : η ≫ Φ ⟶ η ≫ Φ'`. -/
private def glueApp {U : C} (A : P.obj (.mk (op U))) :
    (Φ.app _).toFunctor.obj A ⟶ (Φ'.app _).toFunctor.obj A :=
  (exists_glueApp η Γ J A).choose

/-- The pullbacks of the glued component are the local values `localApp`. -/
private lemma map_glueApp {U T : C} (A : P.obj (.mk (op U))) (g : T ⟶ U)
    (hg : η.localImageSieve A g) :
    (G.map g.op.toLoc).toFunctor.map (glueApp Γ J A) = (Φ.naturalityObjIso g.op.toLoc A).inv ≫
      localApp Γ hg ≫ (Φ'.naturalityObjIso g.op.toLoc A).hom :=
  (exists_glueApp η Γ J A).choose_spec g hg

/-- At an object in the essential image of `η`, the glued component is `localApp`. -/
private lemma glueApp_eq_localApp {U : C} {A : P.obj (.mk (op U))}
    (hA : (η.app _).toFunctor.essImage A) : glueApp Γ J A = localApp Γ hA :=
  IsPrestack.hom_ext (η.localImageSieve_mem J A) fun _ g hg ↦
    (map_glueApp Γ J A g hg).trans (map_localApp Γ J g.op.toLoc hA).symm

/-- The glued components are natural. -/
private lemma glueApp_naturality {U : C} {A A' : P.obj (.mk (op U))} (x : A ⟶ A') :
    (Φ.app _).toFunctor.map x ≫ glueApp Γ J A' = glueApp Γ J A ≫ (Φ'.app _).toFunctor.map x :=
  IsPrestack.hom_ext
    (J.intersection_covering (η.localImageSieve_mem J A) (η.localImageSieve_mem J A'))
    fun _ g ⟨hg, hg'⟩ ↦ by
      rw [Functor.map_comp, Functor.map_comp, map_glueApp Γ J A g hg, map_glueApp Γ J A' g hg',
        naturalityObjIso_inv_naturality_assoc, reassoc_of% (localApp_naturality Γ J hg hg'),
        Category.assoc, Category.assoc, naturalityObjIso_hom_naturality]

/-- The glued components are compatible with the naturality isomorphisms of `Φ` and `Φ'`. -/
private lemma glueApp_comp_naturalityObjIso_hom {U V : C} (q : V ⟶ U) (A : P.obj (.mk (op U))) :
    glueApp Γ J ((P.map q.op.toLoc).toFunctor.obj A) ≫ (Φ'.naturalityObjIso q.op.toLoc A).hom =
      (Φ.naturalityObjIso q.op.toLoc A).hom ≫
        (G.map q.op.toLoc).toFunctor.map (glueApp Γ J A) := by
  rw [← Iso.eq_comp_inv]
  refine IsPrestack.hom_ext (η.localImageSieve_mem J ((P.map q.op.toLoc).toFunctor.obj A))
    fun W r hr ↦ ?_
  have hrq : η.localImageSieve A (r ≫ q) :=
    Functor.essImage.ofIso (P.compIso q.op r.op (r ≫ q).op op_comp.symm A).symm hr
  have h₁ := pullHom_naturalityObjIso Φ Φ' q r A ((Φ.naturalityObjIso q.op.toLoc A).hom ≫
    (G.map q.op.toLoc).toFunctor.map (glueApp Γ J A) ≫ (Φ'.naturalityObjIso q.op.toLoc A).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h₁
  rw [pullHom_map, map_glueApp Γ J A _ hrq] at h₁
  -- Cancel the naturality isomorphisms along `r ≫ q`.
  have h₂ : localApp Γ hrq =
      (Φ.app _).toFunctor.map (P.compIso q.op r.op (r ≫ q).op op_comp.symm A).hom ≫
      (Φ.naturalityObjIso r.op.toLoc _).hom ≫ (G.map r.op.toLoc).toFunctor.map
        ((Φ.naturalityObjIso q.op.toLoc A).hom ≫ (G.map q.op.toLoc).toFunctor.map (glueApp Γ J A) ≫
          (Φ'.naturalityObjIso q.op.toLoc A).inv) ≫
        (Φ'.naturalityObjIso r.op.toLoc _).inv ≫
          (Φ'.app _).toFunctor.map (P.compIso q.op r.op (r ≫ q).op op_comp.symm A).inv := by
    rw [← cancel_epi (Φ.naturalityObjIso (r ≫ q).op.toLoc A).inv,
      ← cancel_mono (Φ'.naturalityObjIso (r ≫ q).op.toLoc A).hom]
    simpa only [Category.assoc] using h₁
  -- Compare with `localApp` at the pullback of `q^* A` along `r`.
  have h₃ : localApp Γ hr = (Φ.naturalityObjIso r.op.toLoc _).hom ≫
      (G.map r.op.toLoc).toFunctor.map ((Φ.naturalityObjIso q.op.toLoc A).hom ≫
        (G.map q.op.toLoc).toFunctor.map (glueApp Γ J A) ≫
          (Φ'.naturalityObjIso q.op.toLoc A).inv) ≫
        (Φ'.naturalityObjIso r.op.toLoc _).inv := by
    have h := localApp_naturality Γ J hrq hr (P.compIso q.op r.op (r ≫ q).op op_comp.symm A).hom
    rw [h₂] at h
    rw [← cancel_epi ((Φ.app _).toFunctor.map
      (P.compIso q.op r.op (r ≫ q).op op_comp.symm A).hom), h]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.comp_id]
  rw [map_glueApp Γ J _ r hr, h₃]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The modification `Φ ⟶ Φ'` extending `Γ : η ≫ Φ ⟶ η ≫ Φ'`, glued from its values at the
objects in the essential image of `η`. -/
private def glue : Φ ⟶ Φ' where
  as :=
    { app a := ⟨{ app A := glueApp Γ J (U := a.as.unop) A
                  naturality _ _ x := glueApp_naturality Γ J x }⟩
      naturality f := Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun A ↦ by
        have h := glueApp_comp_naturalityObjIso_hom Γ J f.as.unop A
        rw [naturalityObjIso_hom, naturalityObjIso_hom] at h
        -- `h` is the claim, up to unfolding the components of `glue`.
        exact h }

/-- The glued modification extends `Γ`. -/
private lemma whiskerLeft_glue : η ◁ glue Γ J = Γ := by
  ext ⟨⟨U⟩⟩ : 2
  refine NatTrans.ext (funext fun M ↦ ?_)
  -- The component of `η ◁ glue Γ J` at `M` is `glueApp Γ J` at `η M`, by definition of `glue`.
  refine (glueApp_eq_localApp Γ J (A := (η.app _).toFunctor.obj M)
    (Functor.obj_mem_essImage _ M)).trans ?_
  rw [localApp_eq Γ J _ (Iso.refl _)]
  simp only [Iso.refl_inv, Iso.refl_hom, Functor.map_id, Category.id_comp, Category.comp_id]
  -- `appObj Γ M` is the component of `Γ` at `M` by definition.
  rfl

end Glue

/-- The pullback of a component of a modification `Δ : Φ ⟶ Φ'` to an object in the essential
image of `η` is determined by the whiskered modification `η ◁ Δ`. -/
private lemma map_app_eq (Δ : Φ ⟶ Φ') {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (A : P.obj a)
    {M : F.obj b} (e : (η.app b).toFunctor.obj M ≅ (P.map f).toFunctor.obj A) :
    (G.map f).toFunctor.map ((Δ.as.app a).toNatTrans.app A) =
      (Φ.naturalityObjIso f A).inv ≫ (Φ.app b).toFunctor.map e.inv ≫
        (Δ.as.app b).toNatTrans.app ((η.app b).toFunctor.obj M) ≫ (Φ'.app b).toFunctor.map e.hom ≫
          (Φ'.naturalityObjIso f A).hom := by
  rw [← cancel_epi (Φ.naturalityObjIso f A).hom, ← app_comp_naturalityObjIso_hom,
    Iso.hom_inv_id_assoc, reassoc_of% ((Δ.as.app b).toNatTrans.naturality e.inv),
    ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp]

variable (G η) in
/-- **Precomposition with a locally essentially surjective transformation is faithful** on
strong transformations into a prestack: a modification `Δ : Φ ⟶ Φ'` between strong
transformations `P ⟶ G` is determined by its restriction `η ◁ Δ` along a locally essentially
surjective `η : F ⟶ P`, when `G` is a prestack. -/
theorem faithful_precomp (J : GrothendieckTopology C) [η.IsLocallyEssSurj J] [G.IsPrestack J] :
    (precomp G η).Faithful where
  map_injective {Φ Φ'} Δ Δ' h := by
    ext ⟨⟨U⟩⟩ : 2
    refine NatTrans.ext (funext fun A ↦ ?_)
    refine IsPrestack.hom_ext (η.localImageSieve_mem J A) fun T g hg ↦ ?_
    have hM : (Δ.as.app _).toNatTrans.app ((η.app _).toFunctor.obj hg.witness) =
        (Δ'.as.app _).toNatTrans.app ((η.app _).toFunctor.obj hg.witness) := by
      have h' := congrArg (fun t ↦ (t.as.app (.mk (op T))).toNatTrans.app hg.witness) h
      simp only [precomp_map, whiskerLeft_as_app, Cat.whiskerLeft_app] at h'
      -- `h'` is the claim, its type written through `precomp G η` rather than `Φ` and `η`.
      exact h'
    rw [map_app_eq Δ g.op.toLoc A hg.getIso, map_app_eq Δ' g.op.toLoc A hg.getIso, hM]

variable (G η) in
/-- **Precomposition with a locally essentially surjective and locally full transformation is
full** on strong transformations into a prestack: if `η : F ⟶ P` is locally full and locally
essentially surjective, every modification `η ≫ Φ ⟶ η ≫ Φ'` between strong transformations `P ⟶ G`
into a prestack `G` is the restriction of a modification `Φ ⟶ Φ'`. In particular this applies when
the components of `η` are full. -/
theorem full_precomp (J : GrothendieckTopology C) [η.IsLocallyFull J]
    [η.IsLocallyEssSurj J] [G.IsPrestack J] : (precomp G η).Full where
  map_surjective Γ := ⟨glue Γ J, whiskerLeft_glue Γ J⟩

end Prestack

/-- Two morphisms between images under a locally full strong transformation `η : F ⟶ G` into a
prestack are equal if `F` has thin fibres. -/
private lemma subsingleton_hom_obj (η : StrongTrans F G) [η.IsLocallyFull J] [G.IsPrestack J]
    (hF : ∀ V : C, Quiver.IsThin (F.obj (.mk (op V)))) {V : C} (x y : F.obj (.mk (op V))) :
    Subsingleton ((η.app (.mk (op V))).toFunctor.obj x ⟶ (η.app (.mk (op V))).toFunctor.obj y) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  obtain ⟨R, hR, hφ⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) φ
  obtain ⟨S, hS, hψ⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) ψ
  refine IsPrestack.hom_ext (J.intersection_covering hR hS) fun W f hf ↦ ?_
  obtain ⟨a, ha⟩ := hφ f hf.1
  obtain ⟨b, hb⟩ := hψ f hf.2
  rw [← ha, ← hb, (hF W _ _).elim a b]

variable (J) in
/-- A prestack that receives a strong transformation which is locally full and locally essentially
surjective, from a pseudofunctor with thin fibres, has thin fibres. -/
theorem isThin_obj_of_isLocallyEssSurj (η : StrongTrans F G) [η.IsLocallyEssSurj J]
    [η.IsLocallyFull J] [G.IsPrestack J]
    (hF : ∀ V : C, Quiver.IsThin (F.obj (.mk (op V)))) (U : C) :
    Quiver.IsThin (G.obj (.mk (op U))) := by
  intro M N
  refine ⟨fun φ ψ ↦ ?_⟩
  obtain ⟨R, hR, hM⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J) M
  obtain ⟨S, hS, hN⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J) N
  refine IsPrestack.hom_ext (J.intersection_covering hR hS) fun V f hf ↦ ?_
  obtain ⟨x, ⟨ex⟩⟩ := hM f hf.1
  obtain ⟨y, ⟨ey⟩⟩ := hN f hf.2
  have := subsingleton_hom_obj (J := J) η hF x y
  exact (ex.homCongr ey).symm.subsingleton.elim _ _

end CategoryTheory.Pseudofunctor.StrongTrans
