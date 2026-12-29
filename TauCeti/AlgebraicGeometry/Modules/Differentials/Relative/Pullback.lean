/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Pullback of the relative differentials of a morphism

For a commutative square of schemes
```
X' --g'-→ X
|         |
f'        f
↓         ↓
Y' --g--→ Y
```
differentiating pulled-back functions gives a canonical morphism
`g'^* Ω_{X/Y} ⟶ Ω_{X'/Y'}`, which sends the pullback of `d a` to `d (g'^♯ a)`. It is functorial in
the square. It is an isomorphism if `g'` is an open immersion and `Ω_{Y'/Y}` vanishes.

## Main declarations

* `CategoryTheory.CommSq.relativeDifferentialsPullbackHom`: the canonical morphism
  `g'^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` of a commutative square.
* `CategoryTheory.CommSq.relativeDifferentialsPullbackHom_comp`: its compatibility with
  composition of squares.
* `CategoryTheory.CommSq.relativeDifferentialsPullbackHom_baseChange`: naturality of the canonical
  morphism with respect to base change along the total spaces.
* `CategoryTheory.CommSq.relativeDifferentialsPullbackHom_eq_of_app_d`: for an open immersion
  `g'`, its expression through any morphism `Ω_{X'/Y} ⟶ Ω_{X'/Y'}` with `d a ↦ d a`.
* `CategoryTheory.CommSq.isIso_relativeDifferentialsPullbackHom_of_isOpenImmersion`: it is an
  isomorphism if `g'` is an open immersion and `Ω_{Y'/Y}` vanishes.

## References

* [The Stacks Project, Tag 01UV](https://stacks.math.columbia.edu/tag/01UV) (Morphisms,
  Lemma 29.33.8, the morphism of a commutative square).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace PresheafOfModulesOfCommRing
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {g : Y' ⟶ Y}

namespace CategoryTheory.CommSq

/-- In a commutative square, a derivation of `𝒪_{X'}` over `Y'` into `M` induces a derivation of
`𝒪_X` over `Y` into `g'_* M`, by differentiating pulled-back functions. -/
def relativePushforwardDerivationOfCommSq (sq : CommSq g' f' f g) {M : X'.Modules}
    (D : Derivation' (R := X'.presheaf) M.val f'.inverseImageStructurePresheafHom) :
    Derivation' (R := X.presheaf) ((Modules.pushforward g').obj M).val
      f.inverseImageStructurePresheafHom :=
  f.relativePushforwardDerivation g' <|
    (g' ≫ f).derivationMk D.d D.d_mul D.d_map fun V a ↦ by
      have h := ConcreteCategory.congr_hom (sq.app_comp_app_eq_app_comp_appLE V) a
      rw [← Scheme.Hom.comp_app, CommRingCat.comp_apply] at h
      exact (congrArg D.d h).trans (D.d_hom_appLE _ _ _ _)

/-- The induced derivation differentiates the pullback of each local function. -/
@[simp]
lemma relativePushforwardDerivationOfCommSq_d (sq : CommSq g' f' f g) {M : X'.Modules}
    (D : Derivation' (R := X'.presheaf) M.val f'.inverseImageStructurePresheafHom)
    (U : X.Opens) (a : Γ(X, U)) :
    (sq.relativePushforwardDerivationOfCommSq D).d a = D.d (g'.app U a) := by
  unfold relativePushforwardDerivationOfCommSq
  exact (f.relativePushforwardDerivation_d g' _ U a).trans
    ((g' ≫ f).derivationMk_d D.d D.d_mul D.d_map _ _)

/-- The canonical morphism `g'^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` of a commutative square, which sends the
pullback of the differential of a function on `X` to the differential of its pullback. -/
def relativeDifferentialsPullbackHom (sq : CommSq g' f' f g) :
    (Modules.pullback g').obj f.relativeDifferentials ⟶ f'.relativeDifferentials :=
  ((Modules.pullbackPushforwardAdjunction g').homEquiv _ _).symm
    ((f.relativeDifferentialsHomEquiv _).symm
      (sq.relativePushforwardDerivationOfCommSq f'.universalDerivation))

/-- The adjunction transpose of the canonical morphism of a commutative square is the morphism
induced by the derivation `a ↦ d (g'^♯ a)`. -/
@[simp]
lemma pullbackPushforwardAdjunction_homEquiv_relativeDifferentialsPullbackHom
    (sq : CommSq g' f' f g) :
    (Modules.pullbackPushforwardAdjunction g').homEquiv _ _ sq.relativeDifferentialsPullbackHom =
      (f.relativeDifferentialsHomEquiv _).symm
        (sq.relativePushforwardDerivationOfCommSq f'.universalDerivation) :=
  Equiv.apply_symm_apply _ _

/-- Over an open `V ≤ g'⁻¹ U`, the canonical morphism of a commutative square sends the pullback of
`d a` to the differential of the pullback of `a` to `V`. -/
@[simp]
theorem relativeDifferentialsPullbackHom_app_pullbackSectionsLE_d (sq : CommSq g' f' f g)
    (U : X.Opens) (V : X'.Opens) (hV : V ≤ g' ⁻¹ᵁ U) (a : Γ(X, U)) :
    sq.relativeDifferentialsPullbackHom.app V
        (g'.pullbackSectionsLE f.relativeDifferentials U V hV
          (f.universalDerivation.d (X := .op U) a)) =
      f'.universalDerivation.d (X := .op V) (g'.appLE U V hV a) := by
  unfold relativeDifferentialsPullbackHom
  refine (Modules.pullbackPushforwardAdjunction_homEquiv_symm_app_pullbackSectionsLE g' _ U V hV
    _).trans ?_
  refine (congrArg (f'.relativeDifferentials.presheaf.map (homOfLE hV).op)
    ((Modules.Hom.app_apply _ U _).trans ((f.relativeDifferentialsHomEquiv_symm_app_d _ a).trans
      (sq.relativePushforwardDerivationOfCommSq_d _ U a)))).trans ?_
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
  -- Restriction in `f'.relativeDifferentials.presheaf` is by definition restriction in `.val`.
  exact (f'.universalDerivation.d_map (homOfLE hV).op (g'.app U a)).symm

/-- The canonical morphism of a commutative square sends the pullback of `d a` to `d (g'^♯ a)`. -/
@[simp]
theorem relativeDifferentialsPullbackHom_app_pullbackSections_d (sq : CommSq g' f' f g)
    (U : X.Opens) (a : Γ(X, U)) :
    sq.relativeDifferentialsPullbackHom.app (g' ⁻¹ᵁ U)
        (g'.pullbackSections f.relativeDifferentials U (f.universalDerivation.d (X := .op U) a)) =
      f'.universalDerivation.d (X := .op (g' ⁻¹ᵁ U)) (g'.app U a) := by
  -- `simp` cannot use `pullbackSectionsLE_self`, since `d a` is typed as a section of `.val`.
  simpa only [Scheme.Hom.appLE_eq_app] using
    (congrArg (sq.relativeDifferentialsPullbackHom.app (g' ⁻¹ᵁ U))
      (g'.pullbackSectionsLE_self f.relativeDifferentials U _)).symm.trans
        (sq.relativeDifferentialsPullbackHom_app_pullbackSectionsLE_d U (g' ⁻¹ᵁ U) le_rfl a)

/-- Two morphisms out of `g'^* Ω_{X/Y}` are equal if they agree on the pullbacks of the
differentials of all local functions on `X`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.pullback_relativeDifferentials_hom_ext (f : X ⟶ Y)
    {g' : X' ⟶ X} {M : X'.Modules}
    {φ ψ : (Modules.pullback g').obj f.relativeDifferentials ⟶ M}
    (h : ∀ (U : X.Opens) (a : Γ(X, U)),
      φ.app (g' ⁻¹ᵁ U) (g'.pullbackSections f.relativeDifferentials U
        (f.universalDerivation.d (X := .op U) a)) =
      ψ.app (g' ⁻¹ᵁ U) (g'.pullbackSections f.relativeDifferentials U
        (f.universalDerivation.d (X := .op U) a))) : φ = ψ := by
  apply ((Modules.pullbackPushforwardAdjunction g').homEquiv _ _).injective
  apply f.relativeDifferentials_hom_ext
  intro U a
  refine (Modules.Hom.app_apply _ U.unop _).symm.trans
    (Eq.trans ?_ (Modules.Hom.app_apply _ U.unop _))
  exact (Modules.pullbackPushforwardAdjunction_homEquiv_app_apply g' φ U.unop _).trans
    ((h U.unop a).trans
      (Modules.pullbackPushforwardAdjunction_homEquiv_app_apply g' ψ U.unop _).symm)

/-- For a square whose upper side is the identity of `X` and whose vertical sides are both `f`,
the canonical morphism is the identification `(𝟙 X)^* Ω_{X/Y} ≅ Ω_{X/Y}`. -/
@[simp]
theorem relativeDifferentialsPullbackHom_id {g : Y ⟶ Y} (sq : CommSq (𝟙 X) f f g) :
    sq.relativeDifferentialsPullbackHom =
      (Modules.pullbackId X).hom.app f.relativeDifferentials := by
  apply f.pullback_relativeDifferentials_hom_ext
  intro U a
  refine (sq.relativeDifferentialsPullbackHom_app_pullbackSections_d U a).trans ?_
  refine Eq.trans ?_ (Scheme.Hom.pullbackSections_id f.relativeDifferentials U _).symm
  -- `(𝟙 X) ⁻¹ᵁ U` is by definition `U`.
  exact congrArg f.universalDerivation.d
    ((congrArg (fun φ : Γ(X, U) ⟶ Γ(X, U) ↦ φ a) (Scheme.Hom.id_app U)).trans
      (ConcreteCategory.id_apply a))

/-- The canonical morphism of a commutative square depends only on its upper side: for squares with
equal upper sides and the same vertical sides, the canonical morphisms correspond under the
identification of the two pullbacks. -/
@[reassoc]
theorem relativeDifferentialsPullbackHom_congr {g₁' g₂' : X' ⟶ X} {g₁ g₂ : Y' ⟶ Y}
    (sq₁ : CommSq g₁' f' f g₁) (sq₂ : CommSq g₂' f' f g₂) (h : g₁' = g₂') :
    (Modules.pullbackCongr h).hom.app f.relativeDifferentials ≫
        sq₂.relativeDifferentialsPullbackHom = sq₁.relativeDifferentialsPullbackHom := by
  subst h
  rw [Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  apply f.pullback_relativeDifferentials_hom_ext
  intro U a
  exact (sq₂.relativeDifferentialsPullbackHom_app_pullbackSections_d U a).trans
    (sq₁.relativeDifferentialsPullbackHom_app_pullbackSections_d U a).symm

/-- The canonical morphism of a composite of two commutative squares is the composite of the
pullback of the canonical morphism of the second with that of the first. -/
@[reassoc]
theorem relativeDifferentialsPullbackHom_comp {X'' Y'' : Scheme.{u}} {f'' : X'' ⟶ Y''}
    {h' : X'' ⟶ X'} {h : Y'' ⟶ Y'} (sq₁ : CommSq h' f'' f' h) (sq₂ : CommSq g' f' f g) :
    (sq₁.horiz_comp sq₂).relativeDifferentialsPullbackHom =
      (Modules.pullbackComp h' g').inv.app f.relativeDifferentials ≫
        (Modules.pullback h').map sq₂.relativeDifferentialsPullbackHom ≫
          sq₁.relativeDifferentialsPullbackHom := by
  apply f.pullback_relativeDifferentials_hom_ext
  intro U a
  refine (relativeDifferentialsPullbackHom_app_pullbackSections_d _ U a).trans ?_
  refine Eq.trans ?_ (Modules.pullbackComp_inv_comp_app_pullbackSections h' g'
    sq₂.relativeDifferentialsPullbackHom sq₁.relativeDifferentialsPullbackHom U _).symm
  refine Eq.trans ?_ (congrArg (fun x ↦ sq₁.relativeDifferentialsPullbackHom.app
    (h' ⁻¹ᵁ (g' ⁻¹ᵁ U)) (h'.pullbackSections _ (g' ⁻¹ᵁ U) x))
      (sq₂.relativeDifferentialsPullbackHom_app_pullbackSections_d U a)).symm
  -- `(h' ≫ g') ⁻¹ᵁ U` is by definition `h' ⁻¹ᵁ (g' ⁻¹ᵁ U)`.
  have happ : (h' ≫ g').app U a = h'.app (g' ⁻¹ᵁ U) (g'.app U a) :=
    (congrArg (fun φ : Γ(X, U) ⟶ Γ(X'', h' ⁻¹ᵁ g' ⁻¹ᵁ U) ↦ φ a) (Scheme.Hom.comp_app h' g' U)).trans
      (CommRingCat.comp_apply _ _ a)
  exact (congrArg f''.universalDerivation.d happ).trans
    (sq₁.relativeDifferentialsPullbackHom_app_pullbackSections_d (g' ⁻¹ᵁ U) (g'.app U a)).symm

/-- If the upper side `g'` of a commutative square is an open immersion and
`ψ : Ω_{X'/Y} ⟶ Ω_{X'/Y'}` sends `d a` to `d a` for every local function `a` on `X'`, the canonical
morphism is, with `g'^*` read as restriction to `X'`, the isomorphism `Ω_{X/Y}|_{X'} ≅ Ω_{X'/Y}`
followed by `ψ`. -/
theorem relativeDifferentialsPullbackHom_eq_of_app_d [IsOpenImmersion g']
    (sq : CommSq g' f' f g) (ψ : (g' ≫ f).relativeDifferentials ⟶ f'.relativeDifferentials)
    (hψ : ∀ (U : X'.Opens) (a : Γ(X', U)), ψ.val.app (.op U) ((g' ≫ f).universalDerivation.d a) =
      f'.universalDerivation.d a) :
    sq.relativeDifferentialsPullbackHom =
      (Modules.restrictFunctorIsoPullback g').inv.app f.relativeDifferentials ≫
        (f.relativeDifferentialsRestrictIso g').hom ≫ ψ := by
  rw [← cancel_epi ((Modules.restrictFunctorIsoPullback g').hom.app f.relativeDifferentials),
    Iso.hom_inv_id_app_assoc, ← cancel_epi (f.relativeDifferentialsRestrictIso g').inv,
    Iso.inv_hom_id_assoc]
  refine (g' ≫ f).relativeDifferentials_hom_ext fun ⟨U⟩ a ↦ ?_
  have hs : g'.appLE (g' ''ᵁ U) U (g'.preimage_image_eq U).ge ((g'.appIso U).inv a) = a := by
    simp [← Scheme.Hom.appIso_hom']
  exact (Modules.Hom.comp_val_app_apply_of_eq U
    ((f.relativeDifferentialsRestrictIso_inv_app_d g' U a).trans
      (Modules.restrictAppIso_inv_apply g' f.relativeDifferentials U _).symm)
    (Modules.Hom.comp_val_app_apply_of_eq U
      ((Modules.Hom.app_apply _ U _).symm.trans
        (Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv _ g' U _))
      ((Modules.Hom.app_apply _ U _).symm.trans
        ((sq.relativeDifferentialsPullbackHom_app_pullbackSectionsLE_d _ U _ _).trans
          (congrArg f'.universalDerivation.d hs))))).trans (hψ U a).symm

/-- If the upper side `g'` of a commutative square is an open immersion and `Ω_{Y'/Y}` vanishes,
the canonical morphism is the composite of the restriction of differentials to an open subscheme of
the source with the comparison of differentials over `Y` and over `Y'`. -/
theorem relativeDifferentialsPullbackHom_of_isOpenImmersion [IsOpenImmersion g']
    (sq : CommSq g' f' f g) (hg : IsZero g.relativeDifferentials) :
    sq.relativeDifferentialsPullbackHom =
      (Modules.restrictFunctorIsoPullback g').inv.app f.relativeDifferentials ≫
        (f.relativeDifferentialsRestrictIso g').hom ≫
          (eqToIso (congrArg Scheme.Hom.relativeDifferentials sq.w)).hom ≫
            (f'.relativeDifferentialsCompIso g hg).hom :=
  sq.relativeDifferentialsPullbackHom_eq_of_app_d _ fun U a ↦ Modules.Hom.comp_val_app_apply_of_eq U
    (Scheme.Hom.relativeDifferentials_congr_hom_app_d _ sq.w a)
    (f'.relativeDifferentialsCompIso_hom_app_d g _ a)

/-- The canonical morphism of a commutative square whose upper side is an open immersion is an
isomorphism if the relative differentials of the lower side vanish. -/
theorem isIso_relativeDifferentialsPullbackHom_of_isOpenImmersion [IsOpenImmersion g']
    (sq : CommSq g' f' f g) (hg : IsZero g.relativeDifferentials) :
    IsIso sq.relativeDifferentialsPullbackHom := by
  rw [sq.relativeDifferentialsPullbackHom_of_isOpenImmersion hg]
  infer_instance

/-- The canonical map on relative differentials is natural with respect to base change along a
morphism of the total spaces, for two commutative squares over arbitrary base squares. -/
theorem relativeDifferentialsPullbackHom_baseChange
    {S S' T T' X X' Y Y' : Scheme.{u}} {g : S' ⟶ S} {b : S ⟶ T} {b' : S' ⟶ T'}
    {h : T' ⟶ T}
    {qX : X ⟶ S} {qX' : X' ⟶ S'} {p : X' ⟶ X} (hp : CommSq p qX' qX g)
    {qY : Y ⟶ T} {qY' : Y' ⟶ T'} {q : Y' ⟶ Y} (hq : CommSq q qY' qY h)
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : p ≫ f = f' ≫ q)
    (hleft : CommSq f qX qY b) (hleft' : CommSq f' qX' qY' b') :
    (Scheme.Modules.pullback p).map hleft.relativeDifferentialsPullbackHom ≫
        hp.relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackComp p f).hom.app qY.relativeDifferentials ≫
        ((Scheme.Modules.pullbackCongr hf).hom.app qY.relativeDifferentials ≫
          (Scheme.Modules.pullbackComp f' q).inv.app qY.relativeDifferentials ≫
          (Scheme.Modules.pullback f').map hq.relativeDifferentialsPullbackHom ≫
          hleft'.relativeDifferentialsPullbackHom) := by
  have hL := relativeDifferentialsPullbackHom_comp (sq₁ := hp) (sq₂ := hleft)
  have hR := relativeDifferentialsPullbackHom_comp (sq₁ := hleft') (sq₂ := hq)
  have hc := relativeDifferentialsPullbackHom_congr
    (sq₁ := hp.horiz_comp hleft) (sq₂ := hleft'.horiz_comp hq) hf
  calc (Scheme.Modules.pullback p).map hleft.relativeDifferentialsPullbackHom ≫
        hp.relativeDifferentialsPullbackHom
      = (Scheme.Modules.pullbackComp p f).hom.app qY.relativeDifferentials ≫
          ((Scheme.Modules.pullbackComp p f).inv.app qY.relativeDifferentials ≫
            (Scheme.Modules.pullback p).map hleft.relativeDifferentialsPullbackHom ≫
            hp.relativeDifferentialsPullbackHom) := by
          simp only [Iso.hom_inv_id_app_assoc]
    _ = (Scheme.Modules.pullbackComp p f).hom.app qY.relativeDifferentials ≫
          (hp.horiz_comp hleft).relativeDifferentialsPullbackHom := by rw [hL]
    _ = (Scheme.Modules.pullbackComp p f).hom.app qY.relativeDifferentials ≫
          ((Scheme.Modules.pullbackCongr hf).hom.app qY.relativeDifferentials ≫
            (hleft'.horiz_comp hq).relativeDifferentialsPullbackHom) := by rw [hc]
    _ = _ := by rw [hR]

end CategoryTheory.CommSq

end
