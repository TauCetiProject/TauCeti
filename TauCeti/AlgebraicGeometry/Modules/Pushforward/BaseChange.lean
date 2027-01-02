/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# The base change morphism for the pushforward of modules

Consider a commutative square of schemes `g' ≫ f = f' ≫ g`, with `g' : X' ⟶ X`, `f : X ⟶ S`,
`f' : X' ⟶ S'` and `g : S' ⟶ S`. The base change morphism `g^* f_* M ⟶ f'_* g'^* M` of sheaves of
modules (`Scheme.Modules.pushforwardBaseChange`) is the mate, under the pullback-pushforward
adjunctions of `g` and `g'`, of the identification `g_* f'_* = (f' ≫ g)_* = (g' ≫ f)_* = f_* g'_*`.
On sections it sends the pullback along `g` of a section `s` of `f_* M` over an open `W` of `S`,
restricted to an open `W' ⊆ g⁻¹ W`, to the pullback of `s` along `g'` restricted to `f'⁻¹ W'`
(`Scheme.Modules.pushforwardBaseChange_app_app_pullbackSectionsLE`).

That the base change morphism is an isomorphism for quasi-coherent sheaves, a cartesian square,
quasi-compact quasi-separated `f` and flat `g` is
`Scheme.Modules.isIso_pushforwardBaseChange_app`, in
`TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange`. When `g` is an open
immersion, no hypothesis on `f` or on the sheaf is needed
(`Scheme.Modules.isIso_pushforwardBaseChange_app_of_isOpenImmersion`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange`: the base change morphism
  `g^* f_* ⟶ f'_* g'^*` of a commutative square;
* `AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange_eq_mate`: the same morphism as the mate
  of the square of pullback functors;
* `pushforwardBaseChange_id_app_comp_pushforward_map_pullbackId_hom_app`: comparison with the
  identity pullback isomorphisms;
* `AlgebraicGeometry.Scheme.Modules.pullback_map_pushforwardBaseChange_app_comp_counit` and
  `AlgebraicGeometry.Scheme.Modules.pullbackCounitArrowIso`: compatibility with evaluation and
  the isomorphism of evaluation arrows when the base change map is invertible;
* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pushforward_of_isIso_pushforwardBaseChange`:
  quasi-coherence of the changed direct image under an invertible comparison;
* `AlgebraicGeometry.Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app`: its
  characterization through the units of the adjunctions, and
  `AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange_app_app_pullbackSectionsLE`, its effect on
  pulled-back sections;
* `AlgebraicGeometry.Scheme.Modules.pullbackSections_pushforward_eq_zero_iff`: when the base
  change morphism is an isomorphism at `M`, a section of `f_* M` pulls back to zero along `g`
  exactly when it pulls back to zero along `g'`;
* `CategoryTheory.CommSq.pullback_map_unitToPushforwardObjUnit_comp_pushforwardBaseChange`:
  the comparison respects the maps from the structure sheaves.
* `AlgebraicGeometry.Scheme.Modules.pullback_map_unit_comp_pushforwardBaseChange_app`: on a pullback
  `f^* N`, it turns the pullback of the unit of `f^* ⊣ f_*` into the unit of `f'^* ⊣ f'_*` followed
  by the identification `f'^* g^* N ≅ g'^* f^* N`. This is how it enters descent theory.
* `AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange_horiz_comp`: the base change morphism of
  two squares placed side by side is the composite of their base change morphisms, and
  `AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange_congr` compares the base change morphisms
  of squares with equal sides;
* `pullback_map_pushforward_map_unit_comp_pushforwardBaseChange_app`: compatibility of restriction
  to a family with base change, through the comparison of pullback functors;
* `AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange_app_comp_pushforwardToPullback_app`: on a
  square `p₁ ≫ f = p₂ ≫ f` with a common section `s` of `p₁` and `p₂`, such as the diagonal of
  `X ×_S X`, the morphism `p₂_* ⟶ s^*` of `AlgebraicGeometry.Scheme.Modules.pushforwardToPullback`
  turns the base change morphism into the counit of `f^* ⊣ f_*`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open CategoryTheory.Adjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The **base change morphism** `g^* f_* M ⟶ f'_* g'^* M` of a commutative square of schemes
`g' ≫ f = f' ≫ g`: the mate, under the pullback-pushforward adjunctions of `g` and `g'`, of the
identification `f_* g'_* = (g' ≫ f)_* = (f' ≫ g)_* = g_* f'_*`. It is an isomorphism on
quasi-coherent sheaves when the square is cartesian, `f` is quasi-compact and quasi-separated and
`g` is flat (`Scheme.Modules.isIso_pushforwardBaseChange_app`). -/
def pushforwardBaseChange (w : CommSq g' f' f g) :
    pushforward f ⋙ pullback g ⟶ pullback g' ⋙ pushforward f' :=
  (mateEquiv (pullbackPushforwardAdjunction g') (pullbackPushforwardAdjunction g)).symm
    ((pushforwardComp g' f).hom ≫ (pushforwardCongr w.w).hom ≫ (pushforwardComp f' g).inv)

/-- The base change morphism for direct image is also the mate of the square of pullback
functors, taken under the pullback–pushforward adjunctions of `f` and `f'`. -/
theorem pushforwardBaseChange_eq_mate (w : CommSq g' f' f g) :
    pushforwardBaseChange w =
      mateEquiv (G := pullback g) (H := pullback g')
        (pullbackPushforwardAdjunction f) (pullbackPushforwardAdjunction f')
        (pullbackCompIsoOfCommSq w).inv := by
  let α := (pullbackCompIsoOfCommSq w).inv
  let β := mateEquiv (G := pullback g) (H := pullback g')
    (pullbackPushforwardAdjunction f) (pullbackPushforwardAdjunction f') α
  have hα : α = (pullbackComp f' g).hom ≫
      ((pullbackCongr w.w).inv ≫ (pullbackComp g' f).inv) := by
    apply NatTrans.ext
    funext M
    simp only [α, pullbackCompIsoOfCommSq_inv_app, NatTrans.comp_app]
  have hβ : mateEquiv (G := pushforward f) (H := pushforward f')
      (pullbackPushforwardAdjunction g') (pullbackPushforwardAdjunction g) β =
      (pushforwardComp g' f).hom ≫ (pushforwardCongr w.w).hom ≫ (pushforwardComp f' g).inv := by
    refine (iterated_mateEquiv_conjugateEquiv (pullbackPushforwardAdjunction f)
      (pullbackPushforwardAdjunction f') (pullbackPushforwardAdjunction g)
      (pullbackPushforwardAdjunction g') α).trans ?_
    rw [hα]
    have H := conjugateEquiv_comp
      ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction g'))
      (pullbackPushforwardAdjunction (g' ≫ f))
      (pullbackPushforwardAdjunction (f' ≫ g))
      (pullbackComp g' f).inv (pullbackCongr w.w).inv
    have H' := conjugateEquiv_comp
      ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction g'))
      (pullbackPushforwardAdjunction (f' ≫ g))
      ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f'))
      ((pullbackCongr w.w).inv ≫ (pullbackComp g' f).inv) (pullbackComp f' g).hom
    rw [← H', ← H, conjugateEquiv_pullbackComp_inv, conjugateEquiv_pullbackCongr_inv,
      conjugateEquiv_pullbackComp_hom, Category.assoc]
  exact (congrArg (mateEquiv (G := pushforward f) (H := pushforward f')
    (pullbackPushforwardAdjunction g') (pullbackPushforwardAdjunction g)).symm hβ.symm).trans
    (Equiv.symm_apply_apply _ β)

/-- The base change morphism is characterized by its adjunct: the unit of `g^* ⊣ g_*` followed by
`g_*` of the base change morphism is `f_*` of the unit of `g'^* ⊣ g'_*`, followed by the
identification `f_* g'_* = g_* f'_*`. -/
@[reassoc]
lemma unit_comp_pushforward_map_pushforwardBaseChange_app (w : CommSq g' f' f g) (M : X.Modules) :
    (pullbackPushforwardAdjunction g).unit.app ((pushforward f).obj M) ≫
      (pushforward g).map ((pushforwardBaseChange w).app M) =
    (pushforward f).map ((pullbackPushforwardAdjunction g').unit.app M) ≫
      ((pushforwardComp g' f).hom ≫ (pushforwardCongr w.w).hom ≫
        (pushforwardComp f' g).inv).app ((pullback g').obj M) :=
  (unit_mateEquiv_symm (G := pushforward f) (H := pushforward f')
    (pullbackPushforwardAdjunction g') (pullbackPushforwardAdjunction g)
    ((pushforwardComp g' f).hom ≫ (pushforwardCongr w.w).hom ≫ (pushforwardComp f' g).inv) M).symm

/-- Evaluation on the changed scheme after the base change map is the pullback of evaluation
on the original scheme, under the comparison of the two composite pullback functors. -/
@[reassoc]
theorem pullback_map_pushforwardBaseChange_app_comp_counit (w : CommSq g' f' f g) (M : X.Modules) :
    (pullback f').map ((pushforwardBaseChange w).app M) ≫
      (pullbackPushforwardAdjunction f').counit.app ((pullback g').obj M) =
    (pullbackCompIsoOfCommSq w).inv.app ((pushforward f).obj M) ≫
      (pullback g').map ((pullbackPushforwardAdjunction f).counit.app M) := by
  rw [pushforwardBaseChange_eq_mate]
  exact mateEquiv_counit _ _ _ _

/-- If the direct-image comparison is invertible, the evaluation arrow for the pulled-back
module identifies canonically with the pullback of the original evaluation arrow. -/
def pullbackCounitArrowIso (w : CommSq g' f' f g) (M : X.Modules)
    [IsIso ((pushforwardBaseChange w).app M)] :
    Arrow.mk ((pullback g').map ((pullbackPushforwardAdjunction f).counit.app M)) ≅
      Arrow.mk ((pullbackPushforwardAdjunction f').counit.app ((pullback g').obj M)) :=
  Arrow.isoMk ((pullbackCompIsoOfCommSq w).app ((pushforward f).obj M) ≪≫
      (pullback f').mapIso (asIso ((pushforwardBaseChange w).app M))) (Iso.refl _) (by
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, asIso_hom, Arrow.mk_hom,
      Iso.refl_hom, Category.comp_id, Category.assoc]
    rw [pullback_map_pushforwardBaseChange_app_comp_counit, Iso.hom_inv_id_app_assoc])

/-- On domains, the evaluation comparison composes the pullback comparison with the
pullback of the direct-image base change map. -/
@[simp]
lemma pullbackCounitArrowIso_hom_left (w : CommSq g' f' f g) (M : X.Modules)
    [IsIso ((pushforwardBaseChange w).app M)] :
    (pullbackCounitArrowIso w M).hom.left =
      (pullbackCompIsoOfCommSq w).hom.app ((pushforward f).obj M) ≫
        (pullback f').map ((pushforwardBaseChange w).app M) := by
  simp only [pullbackCounitArrowIso, Arrow.Hom.left, Arrow.isoMk_hom_left, Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom, asIso_hom]

/-- On codomains, the evaluation comparison is the identity of the pulled-back module. -/
@[simp]
lemma pullbackCounitArrowIso_hom_right (w : CommSq g' f' f g) (M : X.Modules)
    [IsIso ((pushforwardBaseChange w).app M)] :
    (pullbackCounitArrowIso w M).hom.right = 𝟙 ((pullback g').obj M) := by
  simp only [pullbackCounitArrowIso, Arrow.Hom.right, Arrow.isoMk_hom_right, Iso.refl_hom,
    Arrow.mk_right, Functor.id_obj]

/-- On domains, the inverse evaluation comparison reverses the two pullback maps. -/
@[simp]
lemma pullbackCounitArrowIso_inv_left (w : CommSq g' f' f g) (M : X.Modules)
    [IsIso ((pushforwardBaseChange w).app M)] :
    (pullbackCounitArrowIso w M).inv.left =
      (pullback f').map (inv ((pushforwardBaseChange w).app M)) ≫
        (pullbackCompIsoOfCommSq w).inv.app ((pushforward f).obj M) := by
  simp only [pullbackCounitArrowIso, Arrow.Hom.left, Arrow.isoMk_inv_left, Iso.trans_inv,
    Iso.app_inv, Functor.mapIso_inv, asIso_inv]

/-- The inverse evaluation comparison is also the identity on the pulled-back module. -/
@[simp]
lemma pullbackCounitArrowIso_inv_right (w : CommSq g' f' f g) (M : X.Modules)
    [IsIso ((pushforwardBaseChange w).app M)] :
    (pullbackCounitArrowIso w M).inv.right = 𝟙 ((pullback g').obj M) := by
  simp only [pullbackCounitArrowIso, Arrow.Hom.right, Arrow.isoMk_inv_right, Iso.refl_inv,
    Arrow.mk_right, Functor.id_obj]

/-- An invertible direct-image comparison transports quasi-coherence of the original
direct image to the changed direct image. -/
theorem isQuasicoherent_pushforward_of_isIso_pushforwardBaseChange
    (w : CommSq g' f' f g) (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    [IsIso ((pushforwardBaseChange w).app M)] :
    ((pushforward f').obj ((pullback g').obj M)).IsQuasicoherent := by
  let e := asIso ((pushforwardBaseChange w).app M)
  exact (SheafOfModules.isQuasicoherent S'.ringCatSheaf).prop_of_iso
    e (isQuasicoherent_pullback g ((pushforward f).obj M))

/-- On sections over the preimage of an open `W` of `S`, the base change morphism sends the
pullback along `g` of a section `s` of `f_* M` over `W` to the pullback of `s` along `g'`, read
over `(f' ≫ g)⁻¹ W = (g' ≫ f)⁻¹ W`. -/
lemma pushforwardBaseChange_app_app_pullbackSections (w : CommSq g' f' f g) (M : X.Modules)
    (W : S.Opens) (s : Γ((pushforward f).obj M, W)) :
    ((pushforwardBaseChange w).app M).app (g ⁻¹ᵁ W)
        (g.pullbackSections ((pushforward f).obj M) W s) =
      ((pullback g').obj M).presheaf.map (eqToHom (by rw [← Scheme.Hom.comp_preimage, ← w.w,
        Scheme.Hom.comp_preimage])).op (g'.pullbackSections M (f ⁻¹ᵁ W) s) := by
  have h := congr($(unit_comp_pushforward_map_pushforwardBaseChange_app w M).app W s)
  simp only [Functor.comp_obj, pushforward_obj_obj, Hom.comp_app, pushforward_map_app,
    NatTrans.comp_app, pushforwardComp_hom_app_app, pushforwardCongr_hom_app_app,
    pushforwardComp_inv_app_app] at h
  -- `h` evaluates composites of morphisms of abelian groups, some of them identities, at `s`;
  -- the pushforward types block rewriting with `comp_apply`, and `h` is the goal after unfolding
  -- the composites and `pullbackSections`.
  exact (congrArg _ (Scheme.Hom.pullbackSections_apply g _ W s)).trans
    (h.trans (congrArg _ (Scheme.Hom.pullbackSections_apply g' M (f ⁻¹ᵁ W) s).symm))

/-- **Pullbacks of sections of a direct image under an isomorphic base change.** For a
commutative square `g' : X' ⟶ X`, `f' : X' ⟶ S'` over `f : X ⟶ S`, `g : S' ⟶ S` whose base change
morphism `g^* f_* M ⟶ f'_* g'^* M` is an isomorphism, a global section `σ` of `M`, viewed as a
section of `f_* M`, pulls back to zero along `g` exactly when it pulls back to zero along `g'`. -/
theorem pullbackSections_pushforward_eq_zero_iff (w : CommSq g' f' f g) (M : X.Modules)
    [IsIso ((pushforwardBaseChange w).app M)] (σ : Γ(M, ⊤)) :
    g.pullbackSections ((pushforward f).obj M) ⊤ σ = 0 ↔ g'.pullbackSections M ⊤ σ = 0 := by
  have hinj : Function.Injective
      (((pushforwardBaseChange w).app M).app (g ⁻¹ᵁ ⊤)) :=
    (ConcreteCategory.bijective_of_isIso _).1
  rw [← hinj.eq_iff, pushforwardBaseChange_app_app_pullbackSections w M ⊤ σ, map_zero]
  -- The remaining restriction is along an equality of opens, so it is injective; the two
  -- pullbacks of `σ` along `g'`, over `f⁻¹ ⊤` and over `⊤`, are the same section.
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1

/-- Base change along the identity commutes with the canonical identity pullback isomorphisms. -/
@[reassoc (attr := simp)]
theorem pushforwardBaseChange_id_app_comp_pushforward_map_pullbackId_hom_app
    {P S : Scheme.{u}} (p : P ⟶ S) (M : P.Modules) :
    (pushforwardBaseChange (IsPullback.of_id_fst (f := p)).toCommSq).app M ≫
        (pushforward p).map ((pullbackId P).hom.app M) =
      (pullbackId S).hom.app ((pushforward p).obj M) := by
  refine pullback_hom_ext fun U s ↦ ?_
  rw [Hom.comp_app, ConcreteCategory.comp_apply, pushforwardBaseChange_app_app_pullbackSections]
  -- Both composite preimages reduce to `p ⁻¹ᵁ U`, so the restriction is the identity.
  let F := ((pullback (𝟙 P)).obj M).presheaf
  let t : Γ(M, p ⁻¹ᵁ U) := s
  let V := Opposite.op (p ⁻¹ᵁ U)
  let a : F.obj V := Scheme.Hom.pullbackSections (𝟙 P) M (p ⁻¹ᵁ U) t
  have ha : F.map (𝟙 V) a = a := congrArg (fun k : F.obj V ⟶ F.obj V ↦ k a) (F.map_id V)
  exact (congrArg (((pullbackId P).hom.app M).app (p ⁻¹ᵁ U)) ha).trans
    ((Scheme.Hom.pullbackSections_id M (p ⁻¹ᵁ U) t).trans
      (Scheme.Hom.pullbackSections_id ((pushforward p).obj M) U s).symm)

/-- The base change morphism sends the pullback along `g` of a section `s` of `f_* M` over an open
`W` of `S`, restricted to an open `W' ⊆ g⁻¹ W` of `S'`, to the pullback of `s` along `g'` restricted
to `f'⁻¹ W'`. -/
lemma pushforwardBaseChange_app_app_pullbackSectionsLE (w : CommSq g' f' f g) (M : X.Modules)
    (W : S.Opens) (W' : S'.Opens) (h : W' ≤ g ⁻¹ᵁ W) (s : Γ((pushforward f).obj M, W)) :
    ((pushforwardBaseChange w).app M).app W'
        (g.pullbackSectionsLE ((pushforward f).obj M) W W' h s) =
      g'.pullbackSectionsLE M (f ⁻¹ᵁ W) (f' ⁻¹ᵁ W')
        (by rw [← Scheme.Hom.comp_preimage, w.w, Scheme.Hom.comp_preimage];
            exact f'.preimage_mono h) s := by
  have hn := PresheafOfModules.naturality_apply ((pushforwardBaseChange w).app M).val
    (homOfLE h).op (g.pullbackSections ((pushforward f).obj M) W s)
  refine ((congrArg _ (Scheme.Hom.pullbackSectionsLE_apply g _ W W' h s)).trans hn).trans ?_
  refine (congrArg _ (pushforwardBaseChange_app_app_pullbackSections w M W s)).trans ?_
  refine Eq.trans ?_ (Scheme.Hom.pullbackSectionsLE_apply g' M _ _ _ s).symm
  exact (((pullback g').obj M).presheaf.map_comp_apply _ _ _).symm

/-- **Direct images commute with restriction to an open subscheme.** For a cartesian square
`g' ≫ f = f' ≫ g` in which `g` is an open immersion, the base change morphism
`g^* f_* M ⟶ f'_* g'^* M` is an isomorphism for every sheaf of modules `M` on `X`. -/
theorem isIso_pushforwardBaseChange_app_of_isOpenImmersion (H : IsPullback g' f' f g)
    [IsOpenImmersion g] (M : X.Modules) :
    IsIso ((pushforwardBaseChange H.toCommSq).app M) := by
  have : IsOpenImmersion g' := MorphismProperty.of_isPullback H.flip ‹_›
  -- Every open of `S'` is the preimage of its image, an open contained in the image of `g`.
  refine Hom.isIso_of_isBasis (B := fun V : S'.Opens ↦ g ⁻¹ᵁ (g ''ᵁ V)) _ ?_ fun V ↦ ?_
  · exact TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {V x} hx ↦
      ⟨V, ⟨V, g.preimage_image_eq V⟩, hx, le_rfl⟩
  have hV : g ''ᵁ V ≤ g.opensRange := g.image_le_opensRange V
  have hV' : f ⁻¹ᵁ g ''ᵁ V ≤ g'.opensRange :=
    (f.preimage_mono hV).trans (preimage_opensRange_of_isPullback H.flip).le
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  refine (Function.Bijective.of_comp_iff _
    (g.bijective_pullbackSections_of_le_opensRange ((pushforward f).obj M) _ hV)).mp ?_
  rw [Function.comp_def,
    funext (pushforwardBaseChange_app_app_pullbackSections H.toCommSq M (g ''ᵁ V))]
  exact (ConcreteCategory.bijective_of_isIso _).comp
    (g'.bijective_pullbackSections_of_le_opensRange M _ hV')

/-- Transposing base change for the structure sheaf, followed by the canonical
identification of its pullback, gives pushforward of pullback of regular functions. -/
lemma homEquiv_pushforwardBaseChange_comp_pullbackObjUnitIso (w : CommSq g' f' f g) :
    (pullbackPushforwardAdjunction g).homEquiv _ _
        ((pushforwardBaseChange w).app (𝟙_ X.Modules) ≫
          (pushforward f').map (pullbackObjUnitIso g').hom) =
      (pushforward f).map (SheafOfModules.unitToPushforwardObjUnit g'.toRingCatSheafHom) ≫
        ((pushforwardComp g' f).hom ≫ (pushforwardCongr w.w).hom ≫
          (pushforwardComp f' g).inv).app (𝟙_ X'.Modules) := by
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
    unit_comp_pushforward_map_pushforwardBaseChange_app]
  let τ := (pushforwardComp g' f).hom ≫ (pushforwardCongr w.w).hom ≫
    (pushforwardComp f' g).inv
  have hn := τ.naturality (pullbackObjUnitIso g').hom
  dsimp only [Functor.comp_map] at hn
  rw [Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp]
  -- The unit is stated in the unfolded sheaf category, so use its adjunction equation
  -- as a term rather than rewriting through the two module-category instances.
  exact congrArg (fun k ↦ (pushforward f).map k ≫ τ.app (𝟙_ X'.Modules))
    ((Adjunction.homEquiv_unit (pullbackPushforwardAdjunction g') _ _
      (pullbackObjUnitIso g').hom).symm.trans
      (pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom g'))

/-- The comparison of direct images under base change takes the pullback of the
structure map to the structure map of the new direct image. -/
@[reassoc (attr := simp↓), simp↓]
lemma _root_.CategoryTheory.CommSq.pullback_map_unitToPushforwardObjUnit_comp_pushforwardBaseChange
    (w : CommSq g' f' f g) :
    (pullback g).map (Y := (pushforward f).obj (𝟙_ X.Modules))
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
      (pushforwardBaseChange w).app (𝟙_ X.Modules) ≫
        (pushforward f').map (pullbackObjUnitIso g').hom = (pullbackObjUnitIso g).hom ≫
          SheafOfModules.unitToPushforwardObjUnit f'.toRingCatSheafHom := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  -- The unit maps live in the underlying sheaf category of the scheme modules.
  erw [Adjunction.homEquiv_naturality_left, homEquiv_pushforwardBaseChange_comp_pullbackObjUnitIso,
    Adjunction.homEquiv_naturality_right,
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
  have hu := NatTrans.IsMonoidal.unit (τ := (pushforwardComp g' f).hom ≫
    (pushforwardCongr w.w).hom ≫ (pushforwardComp f' g).inv)
  simp only [Functor.LaxMonoidal.comp_ε, pushforward_ε] at hu
  exact (Category.assoc _ _ _).symm.trans hu

/-- The base change morphism on a pullback `f^* N` of a module on `S`: the pullback along `g` of the
unit `N ⟶ f_* f^* N`, followed by the base change morphism, is the unit `g^* N ⟶ f'_* f'^* g^* N`
followed by `f'_*` of the identification `f'^* g^* N ≅ (f' ≫ g)^* N = (g' ≫ f)^* N ≅ g'^* f^* N`. -/
lemma pullback_map_unit_comp_pushforwardBaseChange_app (w : CommSq g' f' f g) (N : S.Modules) :
    (pullback g).map ((pullbackPushforwardAdjunction f).unit.app N) ≫
      (pushforwardBaseChange w).app ((pullback f).obj N) =
    (pullbackPushforwardAdjunction f').unit.app ((pullback g).obj N) ≫
      (pushforward f').map ((pullbackComp f' g).hom.app N ≫
        (pullbackCongr w.w.symm).hom.app N ≫ (pullbackComp g' f).inv.app N) := by
  -- Both sides send the pullback of a section `s` of `N` over `U` to `g'^* f^* s`.
  refine pullback_hom_ext fun U s ↦ ?_
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← Scheme.Hom.pullbackSectionsLE_self g, Scheme.Hom.pullbackSectionsLE_naturality,
    ← Scheme.Hom.pullbackSections_apply, ← Scheme.Hom.pullbackSectionsLE_self f]
  -- The sections of `f_* f^* N` over `U` are those of `f^* N` over `f⁻¹ U`; `rw` does not see
  -- this, so the base change formula is applied by `Eq.trans`.
  refine (pushforwardBaseChange_app_app_pullbackSectionsLE w ((pullback f).obj N) U (g ⁻¹ᵁ U)
    le_rfl (f.pullbackSectionsLE N U (f ⁻¹ᵁ U) le_rfl s)).trans ?_
  rw [pushforward_map_app, ← Scheme.Hom.pullbackSections_apply,
    ← Scheme.Hom.pullbackSectionsLE_self f', Hom.comp_app, Hom.comp_app]
  have h₁ := Scheme.Hom.pullbackSectionsLE_comp_hom g N U f' (g ⁻¹ᵁ U) le_rfl
    (W := f' ⁻¹ᵁ g ⁻¹ᵁ U) le_rfl s
  have h₂ := Scheme.Hom.pullbackSectionsLE_congr (f' ≫ g) N U (f' ⁻¹ᵁ g ⁻¹ᵁ U) le_rfl
    w.w.symm s
  have h₃ := Scheme.Hom.pullbackSectionsLE_comp f N U g' (f ⁻¹ᵁ U) le_rfl (W := f' ⁻¹ᵁ g ⁻¹ᵁ U)
    (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, w.w]) s
  -- The goal is typed by sections of `f'_* g'^* f^* N` over `g⁻¹ U`, while `h₁`, `h₂` and `h₃` are
  -- stated for sections of `g'^* f^* N` over `f'⁻¹ g⁻¹ U`. They agree only up to unfolding, so
  -- `rw` and `simp` do not see the composites, and the chain is closed by `Eq.trans` instead.
  refine Eq.symm ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  refine (congrArg _ h₁).trans ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  exact (congrArg _ h₂).trans h₃

/-- The adjunct of the pullback of a morphism `f^* N ⟶ M` is the pullback of its
adjunct followed by the base change morphism for `M`. -/
@[simp↓]
lemma _root_.CategoryTheory.CommSq.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map
    (w : CommSq f' g' g f)
    {N : S.Modules} {M : X.Modules} (a : (pullback f).obj N ⟶ M) :
    (pullbackPushforwardAdjunction f').homEquiv _ _
        ((pullbackCompIsoOfCommSq w).hom.app N ≫ (pullback g').map a) =
      (pullback g).map ((pullbackPushforwardAdjunction f).homEquiv _ _ a) ≫
        (pushforwardBaseChange w.flip).app M := by
  have ha := (pushforwardBaseChange w.flip).naturality a
  simp only [Functor.comp_map] at ha
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [ha, ← Category.assoc ((pullback g).map ((pullbackPushforwardAdjunction f).unit.app N)),
    pullback_map_unit_comp_pushforwardBaseChange_app]
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]

/-- On a commutative square `p₁ ≫ f = p₂ ≫ f` with a common section `s` of `p₁` and `p₂` (such as
the diagonal of `X ×_S X`), the base change morphism `f^* f_* M ⟶ p₂_* p₁^* M` followed by
`pushforwardToPullback : p₂_* p₁^* M ⟶ s^* p₁^* M` is the counit `f^* f_* M ⟶ M` followed by the
identification `M ≅ (s ≫ p₁)^* M ≅ s^* p₁^* M`. -/
lemma pushforwardBaseChange_app_comp_pushforwardToPullback_app {Y : Scheme.{u}} {p₁ p₂ : Y ⟶ X}
    (w : CommSq p₁ p₂ f f) {s : X ⟶ Y} (h₁ : s ≫ p₁ = 𝟙 X) (h₂ : s ≫ p₂ = 𝟙 X) (M : X.Modules) :
    (pushforwardBaseChange w).app M ≫ (pushforwardToPullback h₂).app ((pullback p₁).obj M) =
      (pullbackPushforwardAdjunction f).counit.app M ≫ (pullbackId X).inv.app M ≫
        (pullbackCongr h₁.symm).hom.app M ≫ (pullbackComp s p₁).inv.app M := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, pushforwardToPullback_app]
  rw [unit_comp_pushforward_map_pushforwardBaseChange_app_assoc,
    Adjunction.right_triangle_components_assoc]
  have hs := congrArg (pushforward f).map (unit_comp_pushforwardToPullback_app h₁ M)
  simp only [Functor.map_comp, pushforwardToPullback_app] at hs
  rw [← hs]
  -- Move `p₂_*` of the unit of `s` across the identification `f_* p₁_* = f_* p₂_*`; what remains
  -- compares the identifications `p₁_* s_* = 𝟭` and `p₂_* s_* = 𝟭`, which act on sections by
  -- restriction maps.
  have hτ := ((pushforwardComp p₁ f).hom ≫ (pushforwardCongr w.w).hom ≫
    (pushforwardComp p₂ f).inv).naturality
    ((pullbackPushforwardAdjunction s).unit.app ((pullback p₁).obj M))
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hτ
  rw [← reassoc_of% hτ]
  congr 2
  refine hom_ext _ _ fun U ↦ ?_
  simp only [pushforward_obj_obj, NatTrans.comp_app, Functor.comp_obj, Category.assoc,
    Hom.comp_app, Hom.comp_base, TopologicalSpace.Opens.map_comp_obj, pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app, pushforward_obj_presheaf_map, pushforwardComp_inv_app_app,
    pushforward_map_app, Hom.id_base, pushforwardId_hom_app_app, Category.id_comp]
  exact (((pullback s).obj ((pullback p₁).obj M)).presheaf.map_comp_assoc _ _ _).symm

/-- The base change morphisms of two commutative squares with the same right and left sides and
equal top and bottom sides agree, through the identifications `g₁^* = g₂^*` and `g₁'^* = g₂'^*`. -/
lemma pushforwardBaseChange_congr {f' : X' ⟶ S'} {g₁ g₂ : S' ⟶ S} {g₁' g₂' : X' ⟶ X}
    (w₁ : CommSq g₁' f' f g₁) (w₂ : CommSq g₂' f' f g₂) (hg : g₁ = g₂) (hg' : g₁' = g₂')
    (M : X.Modules) :
    (pullbackCongr hg).hom.app _ ≫ (pushforwardBaseChange w₂).app M =
      (pushforwardBaseChange w₁).app M ≫ (pushforward f').map ((pullbackCongr hg').hom.app M) := by
  subst hg hg'
  simp [pullbackCongr]

section Paste

variable {X'' S'' : Scheme.{u}} {f'' : X'' ⟶ S''} {k : S'' ⟶ S'} {g'' : X'' ⟶ X'}

/-- **Base change along composite squares.** For squares `g' ≫ f = f' ≫ g` and
`g'' ≫ f' = f'' ≫ k` placed side by side, the base change morphism of the composite square
`(g'' ≫ g') ≫ f = f'' ≫ (k ≫ g)` is `k^*` of the base change morphism of the first square followed
by the base change morphism of the second, read through `(k ≫ g)^* ≅ k^* g^*` and
`g''^* g'^* ≅ (g'' ≫ g')^*`. -/
lemma pushforwardBaseChange_horiz_comp (w₁ : CommSq g' f' f g) (w₂ : CommSq g'' f'' f' k)
    (M : X.Modules) :
    (pushforwardBaseChange (w₂.horiz_comp w₁)).app M =
      (pullbackComp k g).inv.app _ ≫ (pullback k).map ((pushforwardBaseChange w₁).app M) ≫
        (pushforwardBaseChange w₂).app ((pullback g').obj M) ≫
          (pushforward f'').map ((pullbackComp g'' g').hom.app M) := by
  -- Compare adjuncts under `(k ≫ g)^* ⊣ (k ≫ g)_*`, splitting the unit of `k ≫ g` into the units
  -- of `g` and `k`.
  apply ((pullbackPushforwardAdjunction (k ≫ g)).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  rw [unit_comp_pushforward_map_pushforwardBaseChange_app,
    unit_comp_pushforward_map_pullbackComp_inv_app_assoc]
  -- Move the units of `k` and of `g` past the two base change morphisms.
  have n1 := (pushforwardComp k g).hom.naturality
  simp only [Functor.comp_map] at n1
  rw [← Functor.map_comp, ← Functor.map_comp, ← n1]
  have h1 := (pullbackPushforwardAdjunction k).unit_naturality ((pushforwardBaseChange w₁).app M)
  have h2 := unit_comp_pushforward_map_pushforwardBaseChange_app w₂ ((pullback g').obj M)
  have h3 := unit_comp_pushforward_map_pushforwardBaseChange_app w₁ M
  dsimp only [Functor.comp_obj] at h1 h2 h3
  simp only [Functor.map_comp, Category.assoc]
  rw [← (pushforward g).map_comp_assoc, ← (pushforward g).map_comp_assoc, h1]
  simp only [Category.assoc]
  rw [h2, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h3]
  -- Split the unit of `g'' ≫ g'` likewise; what remains compares identifications of iterated
  -- pushforwards, which act on sections by restriction maps.
  have h4 := unit_comp_pushforward_map_pullbackComp_inv_app g'' g' M
  rw [← Iso.app_inv, ← Functor.mapIso_inv, Iso.comp_inv_eq] at h4
  simp only [Functor.mapIso_hom, Iso.app_hom] at h4
  rw [h4]
  have n2 := ((pushforwardComp g' f).hom ≫ (pushforwardCongr w₁.w).hom ≫
    (pushforwardComp f' g).inv).naturality
  simp only [Functor.comp_map] at n2
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% n2]
  congr 2
  refine hom_ext _ _ fun U ↦ ?_
  have := ((pullbackComp g'' g').hom.app M).mapPresheaf.naturality
  dsimp only [mapPresheaf_app, Functor.comp_obj] at this
  simp only [Functor.comp_obj, pushforward_obj_obj, Hom.comp_base,
    TopologicalSpace.Opens.map_comp_obj, NatTrans.comp_app, Hom.comp_app, pushforward_map_app,
    pushforwardComp_hom_app_app, pushforwardCongr_hom_app_app, pushforwardComp_inv_app_app,
    Category.comp_id, Category.id_comp, Functor.map_comp, Category.assoc,
    pushforward_obj_presheaf_map]
  rw [← Functor.map_comp_assoc]
  exact (this _).symm

/-- The two base-change maps compose to the base change of the pasted square after
identifying the iterated pullbacks. -/
lemma _root_.CategoryTheory.CommSq.pullback_map_pushforwardBaseChange_app_comp
    (w₁ : CommSq g' f' f g)
    (w₂ : CommSq g'' f'' f' k) (M : X.Modules) :
    (pullback k).map ((pushforwardBaseChange w₁).app M) ≫
        (pushforwardBaseChange w₂).app ((pullback g').obj M) ≫
        (pushforward f'').map ((pullbackComp g'' g').hom.app M) =
      (pullbackComp k g).hom.app _ ≫ (pushforwardBaseChange (w₂.horiz_comp w₁)).app M := by
  rw [pushforwardBaseChange_horiz_comp, Iso.hom_inv_id_app_assoc]

end Paste

section Restriction

variable {X P S : Scheme.{u}} (i : X ⟶ P) (p : P ⟶ S) (M : P.Modules)

variable {X' P' T : Scheme.{u}} {i' : X' ⟶ P'} {p' : P' ⟶ T} {g : T ⟶ S}
  {a : P' ⟶ P} {b : X' ⟶ X} (w : CommSq b i' i a) (v : CommSq a p' p g)

include w v in
private theorem restriction_comparison :
    (pullbackCompIsoOfCommSq (w.vert_comp v)).inv.app ((pushforward p).obj M) ≫
      (pullback b).map ((pullbackComp i p).inv.app _ ≫
        (pullback i).map ((pullbackPushforwardAdjunction p).counit.app M)) ≫
      (pullbackCompIsoOfCommSq w).hom.app M =
    (pullback (i' ≫ p')).map ((pushforwardBaseChange v).app M) ≫
      (pullbackComp i' p').inv.app _ ≫
      (pullback i').map ((pullbackPushforwardAdjunction p').counit.app ((pullback a).obj M)) := by
  -- Replace evaluation after the base change map by the pulled-back counit.
  have hn := (pullbackComp i' p').hom.naturality ((pushforwardBaseChange v).app M)
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [Functor.comp_obj, Functor.id_obj]
  rw [← cancel_epi ((pullbackComp i' p').hom.app _), ← reassoc_of% hn,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp,
    pullback_map_pushforwardBaseChange_app_comp_counit]
  -- Flipping the vertical paste gives the horizontal composition formula.
  simp only [Functor.map_comp, Category.assoc]
  rw [pullbackCompIsoOfCommSq_inv_app_eq_flip (w.vert_comp v),
    pullbackCompIsoOfCommSq_horiz_comp_hom_app_assoc w.flip v.flip,
    Iso.hom_inv_id_app_assoc,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip w,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip v]
  have h := (pullbackCompIsoOfCommSq w).hom.naturality
    ((pullbackPushforwardAdjunction p).counit.app M)
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h
  rw [h, Iso.inv_hom_id_app_assoc]

include w v in
/-- Restricting after base change agrees with base change of the restriction, under the
canonical pullback comparison of the two restricted module sheaves. -/
theorem pullback_map_pushforward_map_unit_comp_pushforwardBaseChange_app :
    (pullback g).map ((pushforward p).map ((pullbackPushforwardAdjunction i).unit.app M) ≫
      (pushforwardComp i p).hom.app _) ≫
      (pushforwardBaseChange (w.vert_comp v)).app ((pullback i).obj M) ≫
      (pushforward (i' ≫ p')).map ((pullbackCompIsoOfCommSq w).hom.app M) =
    (pushforwardBaseChange v).app M ≫
      (pushforward p').map ((pullbackPushforwardAdjunction i').unit.app ((pullback a).obj M)) ≫
      (pushforwardComp i' p').hom.app _ := by
  rw [← homEquiv_pullbackComp_inv_app_comp_map_counit,
    ← homEquiv_pullbackComp_inv_app_comp_map_counit, ← Category.assoc]
  simp only [Functor.id_obj]
  rw [← (w.vert_comp v).flip.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map,
    ← Adjunction.homEquiv_naturality_right]
  simp only [Functor.comp_obj, Category.assoc]
  rw [← Adjunction.homEquiv_naturality_left,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip (w.vert_comp v) ((pushforward p).obj M)]
  exact congrArg ((pullbackPushforwardAdjunction (i' ≫ p')).homEquiv _ _)
    (restriction_comparison i p M w v)

end Restriction

end AlgebraicGeometry.Scheme.Modules
