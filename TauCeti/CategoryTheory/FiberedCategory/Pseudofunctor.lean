/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.FiberedCategory.CartesianFunctor

/-!
# The pseudofunctor of a cleavage

Let `p : 𝒳 ⥤ 𝒮` be a fibred functor with a cleavage `L`. The pullback functors
`L.pullback f : Fiber p S ⥤ Fiber p R`, together with the identity isomorphisms `L.pullbackId` and
the composition isomorphisms `L.pullbackComp`, form a pseudofunctor
`LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat` sending `S` to the fibre `Fiber p S`
([Stacks, Tag 02XJ](https://stacks.math.columbia.edu/tag/02XJ)). The comparison isomorphisms
`Cleavage.pullbackIso` between two cleavages assemble into a strong transformation between the
corresponding pseudofunctors. More generally, a cartesian functor between fibred categories
induces a strong transformation between the pseudofunctors of their cleavages, and a natural
transformation over the identity of `𝒮` induces a modification between these. The comparison
strong transformations between two cleavages compose up to invertible modifications, and the one
from `L` to itself is isomorphic to the identity, so they form an equivalence between the
pseudofunctors of any two cleavages.
The two invertible modifications follow the pattern of
`TauCeti.EquivariantGroupoidLift.Hom.idTransportHomIso` and
`TauCeti.EquivariantGroupoidLift.Hom.compTransportHomIso` in
`TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Transport`.

The converse direction is in Mathlib: for a pseudofunctor `F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat`, the
projection `Pseudofunctor.CoGrothendieck.forget F : ∫ᶜ F ⥤ 𝒮` is fibred, and its fibre over `S`
is equivalent to `F.obj ⟨op S⟩` through `Fiber.inducedFunctor (CoGrothendieck.comp_const F S)`
(see `Mathlib.CategoryTheory.FiberedCategory.Grothendieck`).

## Main declarations

* `CategoryTheory.Functor.Cleavage.pseudofunctor`: the pseudofunctor `𝒮ᵒᵖ ⥤ Cat` of fibres and
  pullback functors determined by a cleavage of a fibred functor.
* `CategoryTheory.Functor.Cleavage.pullbackCommSqIso`: the comparison of composite pullbacks
  attached to a commutative square, obtained from the pseudofunctor.
* `CategoryTheory.Functor.Cleavage.pseudofunctorStrongTrans`: the strong transformation between
  the pseudofunctors of two cleavages, with identity components and naturality isomorphisms given
  by `Cleavage.pullbackIso`.
* `CategoryTheory.Functor.Cleavage.isFiberedInGroupoids_iff_isGroupoid_pseudofunctor_obj`: a
  fibered category is fibred in groupoids iff the pseudofunctor of a cleavage takes groupoid
  values (Stacks, Section 003S).
* `CategoryTheory.BasedFunctor.pseudofunctorStrongTrans`: for fibred `𝒳` and `𝒴` with cleavages
  `L` and `L'`, the strong transformation `L.pseudofunctor ⟶ L'.pseudofunctor` induced by a
  cartesian functor, with components `BasedFunctor.fiberFunctor` and naturality isomorphisms
  given by `BasedFunctor.fiberFunctorPullbackIso`.
* `CategoryTheory.BasedNatTrans.pseudofunctorModification`: the modification between such strong
  transformations induced by a natural transformation over the identity of `𝒮`.
* `CategoryTheory.Functor.Cleavage.pseudofunctorStrongTransSelfIso` and
  `CategoryTheory.Functor.Cleavage.pseudofunctorStrongTransCompIso`: the transformation from a
  cleavage to itself is isomorphic to the identity, and the transformations compose.
* `CategoryTheory.Functor.Cleavage.pseudofunctorEquivalence`: the equivalence between the
  pseudofunctors of two cleavages.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Cleavage

open Category Opposite Bicategory Fiber Pseudofunctor.StrongTrans

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
  [p.IsFibered] (L : p.Cleavage)

/-- The pseudofunctor `𝒮ᵒᵖ ⥤ Cat` determined by a cleavage of a fibred functor `p`: it sends `S`
to the fibre `Fiber p S`, a morphism `f` to the pullback functor `L.pullback f`, and its identity
and composition isomorphisms are `L.pullbackId` and `L.pullbackComp'`. -/
-- The body is exposed so that the fibres and pullback functors are definitionally `Fiber p S`
-- and `L.pullback f`, as needed to state the formulas for `pseudofunctorStrongTrans`.
@[expose, simps! obj map mapId mapComp]
noncomputable def pseudofunctor : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun S ↦ Cat.of (Fiber p S.unop))
    (fun f ↦ L.pullback f.unop) (fun S ↦ L.pullbackId S.unop)
    (fun f g fg h ↦ L.pullbackComp' g.unop f.unop fg.unop (by rw [← h]; rfl))
    (fun _ _ _ _ _ _ _ _ _ _ a ↦ L.pullbackComp'_hom_app_map_pullbackComp'_hom_app _ _ _ _ _ _
      _ _ _ a)
    (fun _ _ a ↦ L.pullbackComp'_hom_app_map_pullbackId_hom_app _ _ a)
    (fun _ _ a ↦ L.pullbackComp'_hom_app_pullbackId_hom_app _ _ a)

/-- The flexible composition comparison of the pseudofunctor is the chosen pullback
composition isomorphism, on components. -/
@[simp]
lemma pseudofunctor_mapComp'_hom_toNatTrans_app {R S T : LocallyDiscrete 𝒮ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (a : Fiber p R.as.unop) :
    (L.pseudofunctor.mapComp' f g fg h).hom.toNatTrans.app a =
      (L.pullbackComp' g.as.unop f.as.unop fg.as.unop (by cases h; rfl)).hom.app a := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- The constructor stores this component; the Cat wrappers and LocallyDiscrete.as reduce.
  rfl

/-- The inverse flexible composition comparison of the pseudofunctor, on components. -/
@[simp]
lemma pseudofunctor_mapComp'_inv_toNatTrans_app {R S T : LocallyDiscrete 𝒮ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (a : Fiber p R.as.unop) :
    (L.pseudofunctor.mapComp' f g fg h).inv.toNatTrans.app a =
      (L.pullbackComp' g.as.unop f.as.unop fg.as.unop (by cases h; rfl)).inv.app a := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- The constructor stores this component; the Cat wrappers and LocallyDiscrete.as reduce.
  rfl

section CommSqIso

variable {R' R S' S : 𝒮} {h : R' ⟶ R} {f : R' ⟶ S'} {q : R ⟶ S} {u : S' ⟶ S}
  (sq : CommSq h f q u)

/-- For a commutative square `h ≫ q = f ≫ u`, the canonical isomorphism
`L.pullback q ⋙ L.pullback h ≅ L.pullback u ⋙ L.pullback f`. -/
noncomputable def pullbackCommSqIso :
    L.pullback q ⋙ L.pullback h ≅ L.pullback u ⋙ L.pullback f :=
  Cat.Hom.toNatIso (L.pseudofunctor.isoMapOfCommSq sq.op.flip.toLoc)

@[reassoc (attr := simp)]
lemma pullbackCommSqIso_hom_app_fac (a : Fiber p S) :
    fiberInclusion.map ((L.pullbackCommSqIso sq).hom.app a) ≫ L.hom f (L.obj u a) ≫ L.hom u a =
      L.hom h (L.obj q a) ≫ L.hom q a := by
  -- The Cat endpoints reduce to the chosen pullback functors only at reducible transparency.
  dsimp only [pullbackCommSqIso, Cat.Hom.toNatIso]
  erw [Pseudofunctor.isoMapOfCommSq_eq _ _ (f ≫ u).op.toLoc
    (congrArg (fun k ↦ k.op.toLoc) sq.w)]
  dsimp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Cat.Hom.toNatTrans_comp]
  -- Component evaluation needs the same reduction of the Cat functor endpoints.
  erw [NatTrans.comp_app, pseudofunctor_mapComp'_inv_toNatTrans_app,
    pseudofunctor_mapComp'_hom_toNatTrans_app]
  simp only [Quiver.Hom.toLoc, Quiver.Hom.unop_op]
  -- The fibre endpoints are still presented as values of the Cat pseudofunctor.
  erw [Functor.map_comp]
  simp only [Category.assoc]
  erw [pullbackComp'_hom_app_fac, pullbackComp'_inv_app_fac]

@[reassoc (attr := simp)]
lemma pullbackCommSqIso_inv_app_fac (a : Fiber p S) :
    fiberInclusion.map ((L.pullbackCommSqIso sq).inv.app a) ≫ L.hom h (L.obj q a) ≫ L.hom q a =
      L.hom f (L.obj u a) ≫ L.hom u a := by
  -- The Cat endpoints reduce to the chosen pullback functors only at reducible transparency.
  dsimp only [pullbackCommSqIso, Cat.Hom.toNatIso]
  erw [Pseudofunctor.isoMapOfCommSq_eq _ _ (f ≫ u).op.toLoc
    (congrArg (fun k ↦ k.op.toLoc) sq.w)]
  dsimp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Cat.Hom.toNatTrans_comp]
  -- Component evaluation needs the same reduction of the Cat functor endpoints.
  erw [NatTrans.comp_app, pseudofunctor_mapComp'_inv_toNatTrans_app,
    pseudofunctor_mapComp'_hom_toNatTrans_app]
  simp only [Quiver.Hom.toLoc, Quiver.Hom.unop_op]
  -- The fibre endpoints are still presented as values of the Cat pseudofunctor.
  erw [Functor.map_comp]
  simp only [Category.assoc]
  erw [pullbackComp'_hom_app_fac, pullbackComp'_inv_app_fac]

end CommSqIso

variable (L' : p.Cleavage)

/-- The strong transformation between the pseudofunctors of two cleavages `L` and `L'`. Its
components are identity functors and its naturality isomorphisms are given by
`L.pullbackIso L'`. -/
-- The body is exposed so that the naturality isomorphisms can be stated with the identity
-- components as endpoints.
@[expose, simps app naturality]
noncomputable def pseudofunctorStrongTrans :
    L.pseudofunctor ⟶ L'.pseudofunctor where
  app _ := 𝟙 _
  naturality f := ρ_ _ ≪≫ Cat.Hom.isoMk (L.pullbackIso L' f.as.unop) ≪≫ (λ_ _).symm
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete L.pseudofunctor L'.pseudofunctor
      (fun _ ↦ 𝟙 _) (fun f ↦ ρ_ _ ≪≫ Cat.Hom.isoMk (L.pullbackIso L' f.as.unop) ≪≫ (λ_ _).symm) η
  naturality_id S :=
    Cat.rightUnitor_trans_leftUnitor_symm_naturality_id _ _ _
      (L.pullbackIso_hom_app_pullbackId_hom_app L' S.as.unop)
  naturality_comp f g :=
    Cat.rightUnitor_trans_leftUnitor_symm_naturality_comp _ _ _ _ _
      (L.pullbackIso_hom_app_pullbackComp'_hom_app L' g.as.unop f.as.unop _ _)

/-- The components of the comparison strong transformation between the pseudofunctors of two
cleavages are equivalences, indeed identities. -/
instance isEquivalence_pseudofunctorStrongTrans_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    ((L.pseudofunctorStrongTrans L').app S).toFunctor.IsEquivalence := by
  rw [pseudofunctorStrongTrans_app, Cat.Hom.id_toFunctor]
  exact Equivalence.refl.isEquivalence_functor

section equivalence


variable (L'' : p.Cleavage)

/-- The strong transformation from the pseudofunctor of a cleavage to itself is isomorphic to the
identity. -/
noncomputable def pseudofunctorStrongTransSelfIso :
    L.pseudofunctorStrongTrans L ≅ 𝟙 L.pseudofunctor :=
  isoMk (fun _ ↦ Iso.refl _) fun f ↦ by
    simp only [categoryStruct_id_naturality_hom]
    exact Cat.rightUnitor_trans_leftUnitor_symm_id_modification
      (Cat.Hom.isoMk (L.pullbackIso L f.as.unop)) fun a ↦ by simp

/-- The strong transformations between the pseudofunctors of cleavages compose: the
transformation from `L` to `L''` is isomorphic to the composite of the transformations from `L` to
`L'` and from `L'` to `L''`. -/
noncomputable def pseudofunctorStrongTransCompIso :
    L.pseudofunctorStrongTrans L'' ≅
      L.pseudofunctorStrongTrans L' ≫ L'.pseudofunctorStrongTrans L'' :=
  isoMk (fun _ ↦ (λ_ _).symm) fun f ↦ by
    simp only [categoryStruct_comp_naturality_hom]
    exact Cat.rightUnitor_trans_leftUnitor_symm_trans_modification
      (Cat.Hom.isoMk (L.pullbackIso L' f.as.unop)) (Cat.Hom.isoMk (L'.pullbackIso L'' f.as.unop))
      (Cat.Hom.isoMk (L.pullbackIso L'' f.as.unop)) fun a ↦ by
        simpa only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, Iso.trans_hom,
          NatTrans.comp_app] using congr($(L.pullbackIso_trans L' L'' f.as.unop).hom.app a)

@[simp]
lemma pseudofunctorStrongTransSelfIso_hom_as_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    L.pseudofunctorStrongTransSelfIso.hom.as.app S = 𝟙 (𝟙 (L.pseudofunctor.obj S)) :=
  (rfl)

@[simp]
lemma pseudofunctorStrongTransSelfIso_inv_as_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    L.pseudofunctorStrongTransSelfIso.inv.as.app S = 𝟙 (𝟙 (L.pseudofunctor.obj S)) :=
  (rfl)

@[simp]
lemma pseudofunctorStrongTransCompIso_hom_as_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    (L.pseudofunctorStrongTransCompIso L' L'').hom.as.app S =
      (λ_ (𝟙 (L.pseudofunctor.obj S))).inv :=
  (rfl)

@[simp]
lemma pseudofunctorStrongTransCompIso_inv_as_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    (L.pseudofunctorStrongTransCompIso L' L'').inv.as.app S =
      (λ_ (𝟙 (L.pseudofunctor.obj S))).hom :=
  (rfl)

/-- The pseudofunctors of two cleavages of a fibred functor are equivalent. The equivalence has
the strong transformation `pseudofunctorStrongTrans` from `L` to `L'` as its forward component and
the one from `L'` to `L` as its inverse. -/
-- The body is exposed so that its unit and counit can be stated: their types mention the
-- forward and inverse transformations, which are those of the body only by definition.
@[expose]
noncomputable def pseudofunctorEquivalence :
    Bicategory.Equivalence L.pseudofunctor L'.pseudofunctor :=
  .mkOfAdjointifyCounit
    (L.pseudofunctorStrongTransSelfIso.symm ≪≫ L.pseudofunctorStrongTransCompIso L' L)
    ((L'.pseudofunctorStrongTransCompIso L L').symm ≪≫ L'.pseudofunctorStrongTransSelfIso)

@[simp]
lemma pseudofunctorEquivalence_hom :
    (L.pseudofunctorEquivalence L').hom = L.pseudofunctorStrongTrans L' :=
  (rfl)

@[simp]
lemma pseudofunctorEquivalence_inv :
    (L.pseudofunctorEquivalence L').inv = L'.pseudofunctorStrongTrans L :=
  (rfl)

@[simp]
lemma pseudofunctorEquivalence_unit :
    (L.pseudofunctorEquivalence L').unit =
      L.pseudofunctorStrongTransSelfIso.symm ≪≫ L.pseudofunctorStrongTransCompIso L' L :=
  (rfl)

lemma pseudofunctorEquivalence_counit :
    (L.pseudofunctorEquivalence L').counit =
      Bicategory.adjointifyCounit
        (L.pseudofunctorStrongTransSelfIso.symm ≪≫ L.pseudofunctorStrongTransCompIso L' L)
        ((L'.pseudofunctorStrongTransCompIso L L').symm ≪≫ L'.pseudofunctorStrongTransSelfIso) :=
  (rfl)

end equivalence

end CategoryTheory.Functor.Cleavage

namespace CategoryTheory.Functor.Cleavage

open Opposite

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

/-- The pseudofunctor of a cleavage of a category fibred in groupoids takes groupoid values. -/
instance isGroupoid_pseudofunctor_obj [p.IsFiberedInGroupoids] (L : p.Cleavage)
    (S : LocallyDiscrete 𝒮ᵒᵖ) : IsGroupoid (L.pseudofunctor.obj S) :=
  inferInstanceAs (IsGroupoid (Fiber p S.as.unop))

/-- A fibered category is fibred in groupoids iff the pseudofunctor of one (equivalently, any)
cleavage takes groupoid values. -/
lemma isFiberedInGroupoids_iff_isGroupoid_pseudofunctor_obj [p.IsFibered] (L : p.Cleavage) :
    p.IsFiberedInGroupoids ↔ ∀ S, IsGroupoid (L.pseudofunctor.obj S) :=
  ⟨fun _ _ ↦ inferInstance, fun h ↦
    have (S : 𝒮) : IsGroupoid (Fiber p S) := h ⟨op S⟩
    .of_isGroupoid_fiber p⟩

end CategoryTheory.Functor.Cleavage

/-! ### Cartesian functors and the pseudofunctors of cleavages -/

open CategoryTheory.Functor

namespace CategoryTheory

open Bicategory Opposite Pseudofunctor.StrongTrans

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 𝒴 : BasedCategory.{v₂, u₂} 𝒮}
  [𝒳.p.IsFibered] [𝒴.p.IsFibered] (L : 𝒳.p.Cleavage) (L' : 𝒴.p.Cleavage)

namespace BasedFunctor

variable (F : 𝒳 ⥤ᵇ 𝒴) [F.IsCartesian]

/-- The strong transformation between the pseudofunctors of cleavages of `𝒳` and `𝒴` induced by
a cartesian functor `F`. Its component at `S` is the functor `F.fiberFunctor S` between the fibres,
and its naturality isomorphisms are the inverses of `F.fiberFunctorPullbackIso`. -/
-- The body is exposed so that the components and naturality isomorphisms can be stated.
@[expose]
noncomputable def pseudofunctorStrongTrans : L.pseudofunctor ⟶ L'.pseudofunctor where
  app S := (F.fiberFunctor S.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (F.fiberFunctorPullbackIso L L' f.as.unop).symm
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete L.pseudofunctor L'.pseudofunctor
      (fun S ↦ (F.fiberFunctor S.as.unop).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (F.fiberFunctorPullbackIso L L' f.as.unop).symm) η
  -- In the two conditions below, the bicategorical `Cat` simp lemmas do not fire because the
  -- values of `L.pseudofunctor` are fibres only after unfolding, so each condition is restated
  -- componentwise at an object `a` of the fibre, where whiskerings, unitors and associators of
  -- `Cat` are images, components and identities.
  naturality_id S := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (a : Fiber 𝒳.p S.as.unop) ↦ ?_))
    change (F.fiberFunctorPullbackIso L L' (𝟙 _)).inv.app a ≫
        (L'.pullbackId _).hom.app ((F.fiberFunctor _).obj a) =
      (F.fiberFunctor _).map ((L.pullbackId _).hom.app a) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact (Iso.inv_comp_eq ((F.fiberFunctorPullbackIso L L' _).app a)).2
      (F.fiberFunctorPullbackIso_hom_app_map_pullbackId_hom_app L L' _ a).symm
  naturality_comp f g := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (a : Fiber 𝒳.p _) ↦ ?_))
    change (F.fiberFunctorPullbackIso L L' _).inv.app a ≫
        (L'.pullbackComp' g.as.unop f.as.unop _ rfl).hom.app ((F.fiberFunctor _).obj a) =
      (F.fiberFunctor _).map ((L.pullbackComp' g.as.unop f.as.unop _ rfl).hom.app a) ≫ 𝟙 _ ≫
        (F.fiberFunctorPullbackIso L L' g.as.unop).inv.app ((L.pullback f.as.unop).obj a) ≫ 𝟙 _ ≫
          (L'.pullback g.as.unop).map ((F.fiberFunctorPullbackIso L L' f.as.unop).inv.app a) ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
    refine (Iso.inv_comp_eq ((F.fiberFunctorPullbackIso L L' _).app a)).2 ?_
    rw [Iso.app_hom, fiberFunctorPullbackIso_hom_app_map_pullbackComp'_hom_app_assoc]
    simp [← Functor.map_comp]

@[simp]
lemma pseudofunctorStrongTrans_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    (F.pseudofunctorStrongTrans L L').app S = (F.fiberFunctor S.as.unop).toCatHom :=
  (rfl)

@[simp]
lemma pseudofunctorStrongTrans_naturality {S T : LocallyDiscrete 𝒮ᵒᵖ} (f : S ⟶ T) :
    (F.pseudofunctorStrongTrans L L').naturality f =
      Cat.Hom.isoMk (F.fiberFunctorPullbackIso L L' f.as.unop).symm :=
  (rfl)

/-- When the functors on fibres of a cartesian functor are equivalences, so are the components of
the induced strong transformation between the pseudofunctors of cleavages. -/
lemma isEquivalence_pseudofunctorStrongTrans_app (L : 𝒳.p.Cleavage) (L' : 𝒴.p.Cleavage)
    (h : ∀ S, (F.fiberFunctor S).IsEquivalence) (U : 𝒮) :
    ((F.pseudofunctorStrongTrans L L').app (.mk (op U))).toFunctor.IsEquivalence := by
  rw [pseudofunctorStrongTrans_app, Functor.toCatHom_toFunctor]
  exact h U

end BasedFunctor

namespace BasedNatTrans

open BasedFunctor

variable {F G : 𝒳 ⥤ᵇ 𝒴} [F.IsCartesian] [G.IsCartesian] (α : F ⟶ G)

/-- The modification between the strong transformations induced by cartesian functors `F` and `G`
given by a natural transformation `α` over the identity of `𝒮`. Its component at `S` is
`fiberNatTrans α S`. -/
noncomputable def pseudofunctorModification :
    Modification (F.pseudofunctorStrongTrans L L') (G.pseudofunctorStrongTrans L L') where
  app S := (fiberNatTrans α S.as.unop).toCatHom₂
  naturality f := by
    -- As for `BasedFunctor.pseudofunctorStrongTrans`, the condition is restated componentwise.
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (a : Fiber 𝒳.p _) ↦ ?_))
    change (fiberNatTrans α _).app ((L.pullback f.as.unop).obj a) ≫
        (G.fiberFunctorPullbackIso L L' f.as.unop).inv.app a =
      (F.fiberFunctorPullbackIso L L' f.as.unop).inv.app a ≫
        (L'.pullback f.as.unop).map ((fiberNatTrans α _).app a)
    refine (Iso.eq_inv_comp ((F.fiberFunctorPullbackIso L L' _).app a)).2 ?_
    rw [← Category.assoc]
    refine (Iso.comp_inv_eq ((G.fiberFunctorPullbackIso L L' _).app a)).2 ?_
    exact (map_fiberNatTrans_app_fiberFunctorPullbackIso_hom_app α L L' _ a).symm

@[simp]
lemma pseudofunctorModification_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    (pseudofunctorModification L L' α).app S = (fiberNatTrans α S.as.unop).toCatHom₂ :=
  (rfl)

end BasedNatTrans

end CategoryTheory
