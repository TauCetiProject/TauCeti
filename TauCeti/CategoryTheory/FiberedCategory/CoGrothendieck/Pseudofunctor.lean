/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# A pseudofunctor and the pseudofunctor of a cleavage of its Grothendieck construction

Let `F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat` be a pseudofunctor. Mathlib shows that the projection
`Pseudofunctor.CoGrothendieck.forget F : ∫ᶜ F ⥤ 𝒮` is fibred, with canonical cartesian lifts
`CoGrothendieck.cartesianLift`, and that the functors `F.obj S ⥤ Fiber (forget F) S`
(`CoGrothendieck.toFiber`) are equivalences. For any cleavage `L` of `forget F`, this file
assembles these functors into a strong transformation
`CoGrothendieck.toPseudofunctorStrongTrans L : F ⟶ L.pseudofunctor` to the pseudofunctor of the
cleavage. Its naturality isomorphisms `CoGrothendieck.toFiberPullbackIso` compare the image of
`f^* b` with the chosen pullback of the image of `b`; both are domains of cartesian lifts of `f`
([Stacks, Tag 02XJ](https://stacks.math.columbia.edu/tag/02XJ)). With the converse direction
`Cleavage.fromCoGrothendieck` of `TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Basic`, this
compares pseudofunctors with fibred categories in both directions.

The components of `toPseudofunctorStrongTrans L` are equivalences, so it is an equivalence in the
bicategory of pseudofunctors (`CoGrothendieck.toPseudofunctorEquivalence`, by Tau Ceti's
`StrongTrans.equivalenceOfIsEquivalence`). Hence `F` is a prestack (resp. stack) for a topology `J`
if and only if the pseudofunctor of any cleavage of `forget F` is
(`CoGrothendieck.isPrestack_iff_isPrestack_pseudofunctor`,
`CoGrothendieck.isStack_iff_isStack_pseudofunctor`).

The fibres of `∫ᶜ F` live in the universes `max u₁ u₂` and `max v₁ v₂`, so `F` is taken with
values in `Cat.{max v₁ v₂, max u₁ u₂}`, as for pseudofunctors on a large site.

## References

* [Stacks Project, Section 02XJ](https://stacks.math.columbia.edu/tag/02XJ)
* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004]
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite Bicategory CategoryTheory.Functor Fiber CategoryTheory.Pseudofunctor.StrongTrans

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮]
  (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{max v₁ v₂, max u₁ u₂})

/-- The functor from `F.obj S` to the fibre of `forget F` over `S`, an equivalence. -/
noncomputable abbrev toFiber (S : 𝒮) : F.obj ⟨op S⟩ ⥤ Fiber (forget F) S :=
  Fiber.inducedFunctor (comp_const F S)

/-- Mathlib's canonical cartesian lift `CoGrothendieck.cartesianLift`, between the images under
`toFiber`. -/
noncomputable abbrev toFiberLift {R S : 𝒮} (f : R ⟶ S) (b : F.obj ⟨op S⟩) :
    fiberInclusion.obj ((toFiber F R).obj ((F.map f.op.toLoc).toFunctor.obj b)) ⟶
      fiberInclusion.obj ((toFiber F S).obj b) :=
  cartesianLift b f

instance {R S : 𝒮} (f : R ⟶ S) (b : F.obj ⟨op S⟩) :
    IsCartesian (forget F) f (toFiberLift F f b) :=
  have := isStronglyCartesian_homCartesianLift b f
  inferInstanceAs (IsCartesian (forget F) f (cartesianLift b f))

variable {F} (L : (forget F).Cleavage)

/-- The chosen pullback of `toFiber F S b` along `f` is `toFiber F R (f^* b)`, up to the
isomorphism comparing the cartesian lift of the cleavage with the canonical cartesian lift
`CoGrothendieck.cartesianLift`. -/
noncomputable def toFiberPullbackIso {R S : 𝒮} (f : R ⟶ S) :
    (F.map f.op.toLoc).toFunctor ⋙ toFiber F R ≅ toFiber F S ⋙ L.pullback f :=
  NatIso.ofComponents
    (fun b ↦ isoOfIsCartesian (p := forget F) (a := (toFiber F R).obj _) f
      (toFiberLift F f b) (L.hom f ((toFiber F S).obj b)))
    (fun {b b'} φ ↦ L.hom_ext (by
      simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.assoc]
      rw [isoOfIsCartesian_hom_fac, Cleavage.pullback_map_fac, isoOfIsCartesian_hom_fac_assoc]
      ext
      · -- The bases are `𝟙 R ≫ f` and `f ≫ 𝟙 S`, by the composition in `∫ᶜ F`.
        exact (show 𝟙 R ≫ f = f ≫ 𝟙 S by simp)
      · erw [categoryStruct_comp_fiber, categoryStruct_comp_fiber]
        -- Unfold the fibre components of `ι`, `cartesianLift` and the composition of `∫ᶜ F`.
        change ((F.map f.op.toLoc).toFunctor.map φ ≫
            (F.mapId ⟨op R⟩).inv.toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj b')) ≫
            (F.map (𝟙 R).op.toLoc).toFunctor.map (𝟙 _) ≫
            (F.mapComp f.op.toLoc (𝟙 R).op.toLoc).inv.toNatTrans.app b' =
          (𝟙 _ ≫ (F.map f.op.toLoc).toFunctor.map (φ ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app b') ≫
            (F.mapComp (𝟙 S).op.toLoc f.op.toLoc).inv.toNatTrans.app b') ≫ eqToHom _
        simp [F.mapComp_id_right_inv_app, F.mapComp_id_left_inv_app,
          Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
          ← Cat.Hom₂.comp_app]
        simp [← Functor.map_comp_assoc]))

/-- `toFiberPullbackIso` followed by the cartesian lift of the cleavage is the canonical
cartesian lift. -/
@[reassoc (attr := simp)]
lemma toFiberPullbackIso_hom_app_fac {R S : 𝒮} (f : R ⟶ S) (b : F.obj ⟨op S⟩) :
    fiberInclusion.map ((toFiberPullbackIso L f).hom.app b) ≫ L.hom f ((toFiber F S).obj b) =
      toFiberLift F f b :=
  isoOfIsCartesian_hom_fac _ _ _

/-- `toFiberPullbackIso` is compatible with the composition isomorphisms of `F` and of the
cleavage. -/
lemma toFiberPullbackIso_hom_app_pullbackComp'_hom_app {R S T : 𝒮} (f : R ⟶ S) (g : S ⟶ T)
    (b : F.obj ⟨op T⟩) :
    (toFiberPullbackIso L (f ≫ g)).hom.app b ≫
        (L.pullbackComp' f g (f ≫ g) rfl).hom.app ((toFiber F T).obj b) =
      (toFiber F R).map ((F.mapComp' g.op.toLoc f.op.toLoc (f ≫ g).op.toLoc).hom.toNatTrans.app
          b) ≫
        (toFiberPullbackIso L f).hom.app ((F.map g.op.toLoc).toFunctor.obj b) ≫
          (L.pullback f).map ((toFiberPullbackIso L g).hom.app b) := by
  have := L.isCartesian_hom_comp_hom f g (f ≫ g) rfl ((toFiber F T).obj b)
  apply hom_ext_of_isCartesian (f ≫ g) (L.hom f (L.obj g ((toFiber F T).obj b)) ≫
    L.hom g ((toFiber F T).obj b))
  simp only [Functor.map_comp, Category.assoc, Cleavage.pullbackComp'_hom_app_fac,
    toFiberPullbackIso_hom_app_fac]
  erw [Cleavage.pullback_map_fac_assoc, toFiberPullbackIso_hom_app_fac_assoc,
    toFiberPullbackIso_hom_app_fac]
  ext
  · -- The bases are `f ≫ g` and `𝟙 R ≫ f ≫ g`, by the composition in `∫ᶜ F`.
    exact (show f ≫ g = 𝟙 R ≫ f ≫ g by simp)
  · -- Unfold the fibre components of `ι`, `cartesianLift` and the composition of `∫ᶜ F`.
    change 𝟙 _ = (((F.mapComp' g.op.toLoc f.op.toLoc (g.op.toLoc ≫ f.op.toLoc)).hom.toNatTrans.app
        b ≫
        (F.mapId ⟨op R⟩).inv.toNatTrans.app _) ≫
        (F.map (𝟙 R).op.toLoc).toFunctor.map (𝟙 _ ≫
          (F.map f.op.toLoc).toFunctor.map (𝟙 _) ≫
          (F.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app b) ≫
        (F.mapComp (g.op.toLoc ≫ f.op.toLoc) (𝟙 R).op.toLoc).inv.toNatTrans.app b) ≫ eqToHom _
    rw [mapComp'_eq_mapComp]
    simp [F.mapComp_id_right_inv_app, Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]

/-- The strong transformation from `F` to the pseudofunctor of a cleavage of `forget F`, with
components `toFiber F S` and naturality isomorphisms `toFiberPullbackIso`. -/
-- The body is exposed so that the naturality isomorphisms can be stated: their endpoints are the
-- components only by definition.
@[expose]
noncomputable def toPseudofunctorStrongTrans : F ⟶ L.pseudofunctor where
  app S := (toFiber F S.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (toFiberPullbackIso L f.as.unop)
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete F L.pseudofunctor
      (fun S ↦ (toFiber F S.as.unop).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (toFiberPullbackIso L f.as.unop)) η
  naturality_id S := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (b : F.obj S) ↦ ?_))
    -- Componentwise: whiskerings, unitors and associators of `Cat` are images, components and
    -- identities, and the values of `L.pseudofunctor` are fibres only after unfolding.
    change (toFiberPullbackIso L (𝟙 S.as.unop)).hom.app b ≫
        (L.pullbackId S.as.unop).hom.app ((toFiber F S.as.unop).obj b) =
      (toFiber F S.as.unop).map ((F.mapId S).hom.toNatTrans.app b) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    apply Fiber.hom_ext
    rw [Functor.map_comp, Cleavage.fiberInclusion_map_pullbackId_hom_app,
      toFiberPullbackIso_hom_app_fac]
    ext
    · rfl
    · -- Unfold the fibre components of `ι` and of `toFiberLift`.
      change 𝟙 _ = ((F.mapId S).hom.toNatTrans.app b ≫
        (F.mapId ⟨op S.as.unop⟩).inv.toNatTrans.app b) ≫ eqToHom _
      simp
  naturality_comp f g := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (b : F.obj _) ↦ ?_))
    -- Componentwise, as in `naturality_id`.
    change (toFiberPullbackIso L (f ≫ g).as.unop).hom.app b ≫
        (L.pullbackComp' g.as.unop f.as.unop _ rfl).hom.app ((toFiber F _).obj b) =
      (toFiber F _).map ((F.mapComp f g).hom.toNatTrans.app b) ≫ 𝟙 _ ≫
        (toFiberPullbackIso L g.as.unop).hom.app ((F.map f).toFunctor.obj b) ≫ 𝟙 _ ≫
          (L.pullback g.as.unop).map ((toFiberPullbackIso L f.as.unop).hom.app b) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rw [← mapComp'_eq_mapComp]
    exact toFiberPullbackIso_hom_app_pullbackComp'_hom_app L g.as.unop f.as.unop b

/-- The components of `toPseudofunctorStrongTrans`. -/
@[simp]
lemma toPseudofunctorStrongTrans_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    (toPseudofunctorStrongTrans L).app S = (toFiber F S.as.unop).toCatHom :=
  (rfl)

/-- The naturality isomorphisms of `toPseudofunctorStrongTrans`. -/
@[simp]
lemma toPseudofunctorStrongTrans_naturality {S T : LocallyDiscrete 𝒮ᵒᵖ} (f : S ⟶ T) :
    (toPseudofunctorStrongTrans L).naturality f = Cat.Hom.isoMk (toFiberPullbackIso L f.as.unop) :=
  (rfl)

/-- The components of `toPseudofunctorStrongTrans L` are equivalences. -/
lemma isEquivalence_toPseudofunctorStrongTrans_app (U : 𝒮) :
    ((toPseudofunctorStrongTrans L).app (.mk (op U))).toFunctor.IsEquivalence :=
  inferInstanceAs (toFiber F U).IsEquivalence

instance (a : LocallyDiscrete 𝒮ᵒᵖ) :
    ((toPseudofunctorStrongTrans L).app a).toFunctor.IsEquivalence :=
  isEquivalence_toPseudofunctorStrongTrans_app L a.as.unop

/-- `F` is equivalent to the pseudofunctor of any cleavage of `forget F`, through
`toPseudofunctorStrongTrans`. -/
noncomputable def toPseudofunctorEquivalence : Bicategory.Equivalence F L.pseudofunctor :=
  (toPseudofunctorStrongTrans L).equivalenceOfIsEquivalence

/-- The forward transformation of `toPseudofunctorEquivalence`. -/
@[simp]
lemma toPseudofunctorEquivalence_hom :
    (toPseudofunctorEquivalence L).hom = toPseudofunctorStrongTrans L :=
  (rfl)

variable (J : GrothendieckTopology 𝒮)

/-- `F` is a prestack iff the pseudofunctor of a cleavage of `forget F` is. -/
lemma isPrestack_iff_isPrestack_pseudofunctor : F.IsPrestack J ↔ L.pseudofunctor.IsPrestack J :=
  isPrestack_iff_of_isEquivalence _ (isEquivalence_toPseudofunctorStrongTrans_app L)

/-- `F` is a stack iff the pseudofunctor of a cleavage of `forget F` is. -/
lemma isStack_iff_isStack_pseudofunctor : F.IsStack J ↔ L.pseudofunctor.IsStack J :=
  isStack_iff_of_isEquivalence _ (isEquivalence_toPseudofunctorStrongTrans_app L)

end CategoryTheory.Pseudofunctor.CoGrothendieck
