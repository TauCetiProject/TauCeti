/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.Localization
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.StructureSheaf

/-!
# Direct images on small étale sites of algebraic spaces

Let `f : F ⟶ G` be a morphism of algebraic spaces. The direct image of a sheaf `A` on the small
étale site of `F` is the sheaf `f_* A` on the small étale site of `G` with
`(f_* A)(V) = A(V ×_G F)`; this is `Spaces.AlgSpace.pushforward f`, precomposition with base change
along `f` (Stacks, Lemma 66.18.8 (03G2)). Pulling back functions defines a morphism of sheaves of
rings `𝒪_G ⟶ f_* 𝒪_F`, `Spaces.AlgSpace.structureSheafMap f`. Only the functor `f_*` and this
morphism are constructed here: for `f` not étale the inverse image functor is not, so neither is a
morphism of ringed sites. The morphism `𝒪_G ⟶ f_* 𝒪_F` is characterized by its effect on functions
(`Spaces.AlgSpace.structureSheafMap_app_comp_structureSheafPullback` and
`Spaces.AlgSpace.eq_structureSheafMap`) and is compatible with identities and composition.

If `f` is étale, then `f_*` has a left adjoint for every category of coefficients, the restriction
of sheaves along composition with `f` (Stacks, Lemma 66.18.11 (03LP)), and the restriction of `𝒪_G`
is `𝒪_F`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.pushforward`: the direct image functor, with
  `pushforwardId` and `pushforwardComp`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.restrictPushforwardAdj`: restriction along an étale
  morphism is left adjoint to direct image.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheafMap`: the morphism `𝒪_G ⟶ f_* 𝒪_F`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheafMap_id` and
  `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheafMap_comp`: its functoriality.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheafRestrictEtaleIso`: the structure sheaf
  of `G` restricts to that of `F` along an étale morphism.

## References

* [Stacks Project, Lemma 66.18.8](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Lemma 66.18.11](https://stacks.math.columbia.edu/tag/03LP)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.Spaces.AlgSpace

open _root_.AlgebraicGeometry SmallEtale SmallEtaleScheme

universe v w u

variable {F G H : AlgSpace.{u}}

/-! ### Direct image of sheaves -/

section Pushforward

variable (f : F ⟶ G) (g : G ⟶ H) (A : Type v) [Category.{w} A]

/-- The **direct image** `f_*` of sheaves on small étale sites along a morphism `f : F ⟶ G` of
algebraic spaces: `(f_* P)(V) = P(V ×_G F)`. -/
noncomputable abbrev pushforward :
    Sheaf (smallEtaleTopology F) A ⥤ Sheaf (smallEtaleTopology G) A :=
  (baseChange f).sheafPushforwardContinuous A (smallEtaleTopology G) (smallEtaleTopology F)

variable (F) in
/-- Direct image along the identity of `F` is isomorphic to the identity. -/
noncomputable abbrev pushforwardId :
    pushforward (𝟙 F) A ≅ 𝟭 (Sheaf (smallEtaleTopology F) A) :=
  Functor.sheafPushforwardContinuousId' (baseChangeId F) A (smallEtaleTopology F)

/-- Direct image along `f ≫ g` is direct image along `f` followed by direct image along `g`. -/
noncomputable abbrev pushforwardComp :
    pushforward (f ≫ g) A ≅ pushforward f A ⋙ pushforward g A :=
  (Functor.sheafPushforwardContinuousComp' (baseChangeComp f g).symm A (smallEtaleTopology H)
    (smallEtaleTopology G) (smallEtaleTopology F)).symm

/-- On sections over `V`, the comparison `(f ≫ g)_* P ≅ g_* f_* P` is restriction along the
isomorphism `(V ×_H G) ×_G F ≅ V ×_H F`. -/
theorem pushforwardComp_hom_app_hom_app (P : Sheaf (smallEtaleTopology F) A) (V : SmallEtale H) :
    dsimp% ((pushforwardComp f g A).hom.app P).hom.app (op V) =
      P.obj.map ((baseChangeComp f g).inv.app V).op :=
  Functor.sheafPushforwardContinuousComp'_inv_app_hom_app ..

/-- On sections over `V`, the comparison `g_* f_* P ≅ (f ≫ g)_* P` is restriction along the
isomorphism `V ×_H F ≅ (V ×_H G) ×_G F`. -/
theorem pushforwardComp_inv_app_hom_app (P : Sheaf (smallEtaleTopology F) A) (V : SmallEtale H) :
    dsimp% ((pushforwardComp f g A).inv.app P).hom.app (op V) =
      P.obj.map ((baseChangeComp f g).hom.app V).op :=
  Functor.sheafPushforwardContinuousComp'_hom_app_hom_app ..

/-- For an étale morphism `f : F ⟶ G`, the restriction of sheaves from `G` to `F` along
composition with `f` is left adjoint to direct image along `f` (Stacks, Lemma 66.18.11 (03LP)). -/
@[stacks 03LP]
noncomputable abbrev restrictPushforwardAdj (hf : IsEtaleSpace f.hom) :
    (map f hf).sheafPushforwardContinuous A (smallEtaleTopology F) (smallEtaleTopology G) ⊣
      pushforward f A :=
  (mapBaseChangeAdj f hf).sheafPushforwardContinuous _ _

end Pushforward

/-! ### The morphism of structure sheaves -/

section StructureSheafMap

variable (f : F ⟶ G)

variable {f} in
/-- The morphism of schemes `W ⟶ U` underlying a morphism `W ⟶ U ×_G F` over `F`, for schemes
`U` étale over `G` and `W` étale over `F`. -/
noncomputable def toBaseChangeFst {U : SmallEtaleScheme G} {W : SmallEtaleScheme F}
    (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U)) :
    W.left ⟶ U.left :=
  ofScheme.preimage (c.left ≫ baseChangeFst f ((toSmallEtale G).obj U))

variable {f} in
@[simp]
theorem ofScheme_map_toBaseChangeFst {U : SmallEtaleScheme G} {W : SmallEtaleScheme F}
    (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U)) :
    ofScheme.map (toBaseChangeFst c) = c.left ≫ baseChangeFst f ((toSmallEtale G).obj U) :=
  ofScheme.map_preimage _

variable {f} in
/-- `toBaseChangeFst c` is the only morphism of schemes inducing the first component of `c`. -/
theorem eq_toBaseChangeFst {U : SmallEtaleScheme G} {W : SmallEtaleScheme F}
    {c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U)}
    {t : W.left ⟶ U.left}
    (ht : ofScheme.map t = c.left ≫ baseChangeFst f ((toSmallEtale G).obj U)) :
    t = toBaseChangeFst c :=
  ofScheme.map_injective (ht.trans (ofScheme_map_toBaseChangeFst c).symm)

variable {f} in
theorem toBaseChangeFst_map_comp {U : SmallEtaleScheme G} {W W' : SmallEtaleScheme F}
    (h : W' ⟶ W) (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U)) :
    toBaseChangeFst ((toSmallEtale F).map h ≫ c) = h.left ≫ toBaseChangeFst c :=
  (eq_toBaseChangeFst <| by
    rw [Functor.map_comp, ofScheme_map_toBaseChangeFst]
    -- The goal is associativity, with `((toSmallEtale F).map h).left` in place of
    -- `ofScheme.map h.left`; these agree by `toSmallEtale_map_left`.
    exact (Category.assoc _ _ _).symm).symm

variable {f} in
/-- The square of schemes and algebraic spaces formed by a morphism `c : W ⟶ U ×_G F` over `F`, with
`U` and `W` schemes, and a morphism `a : U ⟶ V` over `G` commutes. -/
@[reassoc]
theorem ofScheme_map_toBaseChangeFst_comp_left {V : SmallEtale G} {U : SmallEtaleScheme G}
    {W : SmallEtaleScheme F}
    (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U))
    (a : (toSmallEtale G).obj U ⟶ V) :
    ofScheme.map (toBaseChangeFst c) ≫ a.left =
      (c ≫ (baseChange f).map a).left ≫ baseChangeFst f V := by
  rw [ofScheme_map_toBaseChangeFst, comp_baseChange_map_left_fst]
  -- The two sides differ only in the source of `c.left`, written as `ofScheme.obj W.left` on the
  -- left and as `((toSmallEtale F).obj W).left` on the right.
  rfl

variable {f} in
theorem toBaseChangeFst_comp_map {U U' : SmallEtaleScheme G} {W : SmallEtaleScheme F}
    (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U')) (h : U' ⟶ U) :
    toBaseChangeFst (c ≫ (baseChange f).map ((toSmallEtale G).map h)) =
      toBaseChangeFst c ≫ h.left :=
  (eq_toBaseChangeFst <| (ofScheme.map_comp _ _).trans <|
    ofScheme_map_toBaseChangeFst_comp_left c ((toSmallEtale G).map h)).symm

/-- A function on a scheme `U` étale over `G`, pulled back to `U ×_G F`. -/
private noncomputable def functionsPullback (U : SmallEtaleScheme G) :
    Γ(U.left, ⊤) ⟶
      (structureSheaf F).obj.obj (op ((baseChange f).obj ((toSmallEtale G).obj U))) :=
  structureSheafLift (fun _ c ↦ (toBaseChangeFst c).appTop) fun _ _ h c ↦ by
    rw [toBaseChangeFst_map_comp, Scheme.Hom.comp_appTop]

@[reassoc]
private theorem functionsPullback_comp_structureSheafPullback {U : SmallEtaleScheme G}
    {W : SmallEtaleScheme F}
    (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U)) :
    functionsPullback f U ≫ structureSheafPullback c = (toBaseChangeFst c).appTop :=
  structureSheafLift_comp_structureSheafPullback _ _ c

private theorem functionsPullback_naturality {U U' : SmallEtaleScheme G} (h : U' ⟶ U) :
    (structureSheaf G).obj.map ((toSmallEtale G).map h).op ≫
        (structureSheafObjIso U').hom ≫ functionsPullback f U' =
      ((structureSheafObjIso U).hom ≫ functionsPullback f U) ≫
        (structureSheaf F).obj.map ((baseChange f).map ((toSmallEtale G).map h)).op := by
  obtain ⟨W, c, hc⟩ :=
    exists_surjectiveOnPoints ((baseChange f).obj ((toSmallEtale G).obj U'))
  refine structureSheaf_hom_ext hc ?_
  simp only [Category.assoc, structureSheaf_map_comp_structureSheafPullback,
    functionsPullback_comp_structureSheafPullback]
  rw [structureSheaf_map_toSmallEtale_map_op_assoc, toBaseChangeFst_comp_map,
    Scheme.Hom.comp_appTop]

/-- The morphism `𝒪_G ⟶ f_* 𝒪_F` on schemes étale over `G`. -/
private noncomputable def structureSheafMapRestrict :
    (toSmallEtale G).op ⋙ (structureSheaf G).obj ⟶
      (toSmallEtale G).op ⋙ (baseChange f).op ⋙ (structureSheaf F).obj where
  app U := (structureSheafObjIso U.unop).hom ≫ functionsPullback f U.unop
  naturality _ _ h := functionsPullback_naturality f h.unop

/-- **The morphism of structure sheaves** `𝒪_G ⟶ f_* 𝒪_F` of a morphism `f : F ⟶ G` of algebraic
spaces. It pulls back a function on a scheme `U` étale over `G` to all schemes étale over `U ×_G F`,
and it is characterized by this: see `structureSheafMap_app_comp_structureSheafPullback` and
`eq_structureSheafMap`. -/
noncomputable def structureSheafMap :
    structureSheaf G ⟶ (pushforward f CommRingCat.{u}).obj (structureSheaf F) where
  hom := Functor.IsCoverDense.restrictHomEquivHom (G := toSmallEtale G) (K := smallEtaleTopology G)
    (ℱ' := (pushforward f CommRingCat.{u}).obj (structureSheaf F)) (structureSheafMapRestrict f)

/-- The component of `structureSheafMap f` over `V`, with the sections of `f_* 𝒪_F` over `V` written
as the sections of `𝒪_F` over `V ×_G F`. The two agree by the definition of `pushforward`; with this
target the component composes with homomorphisms out of the sections of `𝒪_F`. -/
private noncomputable def structureSheafMapApp (V : SmallEtale G) :
    (structureSheaf G).obj.obj (op V) ⟶ (structureSheaf F).obj.obj (op ((baseChange f).obj V)) :=
  (structureSheafMap f).hom.app (op V)

private theorem structureSheafMapApp_toSmallEtale (U : SmallEtaleScheme G) :
    structureSheafMapApp f ((toSmallEtale G).obj U) =
      (structureSheafObjIso U).hom ≫ functionsPullback f U :=
  congr($((Functor.IsCoverDense.restrictHomEquivHom (G := toSmallEtale G)
    (K := smallEtaleTopology G)
    (ℱ' := (pushforward f CommRingCat.{u}).obj (structureSheaf F))).symm_apply_apply
      (structureSheafMapRestrict f)).app (op U))

@[reassoc]
private theorem structureSheafMapApp_naturality {U V : SmallEtale G} (a : U ⟶ V) :
    (structureSheaf G).obj.map a.op ≫ structureSheafMapApp f U =
      structureSheafMapApp f V ≫ (structureSheaf F).obj.map ((baseChange f).map a).op :=
  (structureSheafMap f).hom.naturality a.op

variable {f} in
/-- **The morphism `𝒪_G ⟶ f_* 𝒪_F` pulls back functions.** Let `V` be étale over `G`, and let `t` be
a morphism of schemes fitting in a commutative square
```
W ---> V ×_G F
|         |
t         |
v         v
U ------> V
```
with `U ⟶ V` a morphism over `G` and `W ⟶ V ×_G F` a morphism over `F`. Then the image in
`𝒪_F(V ×_G F)` of a section over `V`, pulled back to `W`, is the pullback along `t` of its pullback
to `U`. -/
theorem structureSheafMap_app_comp_structureSheafPullback {V : SmallEtale G}
    {U : SmallEtaleScheme G} {W : SmallEtaleScheme F} (a : (toSmallEtale G).obj U ⟶ V)
    (b : (toSmallEtale F).obj W ⟶ (baseChange f).obj V) (t : W.left ⟶ U.left)
    (ht : ofScheme.map t ≫ a.left = b.left ≫ baseChangeFst f V) :
    dsimp% (structureSheafMap f).hom.app (op V) ≫ structureSheafPullback b =
      structureSheafPullback a ≫ t.appTop := by
  let c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U) :=
    baseChangeLift (ofScheme.map t) (comp_hom_eq_of_comp_left_eq ht)
  have hct : t = toBaseChangeFst c :=
    eq_toBaseChangeFst (baseChangeLift_left_fst (W := (toSmallEtale F).obj W)
      (V := (toSmallEtale G).obj U) (ofScheme.map t) _).symm
  have hcb : c ≫ (baseChange f).map a = b := baseChangeLift_comp_baseChange_map ht
  change structureSheafMapApp f V ≫ structureSheafPullback b = _
  rw [← hcb, ← structureSheaf_map_comp_structureSheafPullback, hct,
    ← functionsPullback_comp_structureSheafPullback, ← structureSheafMapApp_naturality_assoc,
    structureSheafMapApp_toSmallEtale, Category.assoc,
    structureSheaf_map_comp_structureSheafObjIso_hom_assoc]

variable {f} in
/-- The case of `structureSheafMap_app_comp_structureSheafPullback` in which `W ⟶ V ×_G F` is the
composite of a morphism `c : W ⟶ U ×_G F` and the base change of `a : U ⟶ V`. -/
theorem structureSheafMap_app_comp_structureSheafPullback_toBaseChangeFst {V : SmallEtale G}
    {U : SmallEtaleScheme G} {W : SmallEtaleScheme F}
    (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U))
    (a : (toSmallEtale G).obj U ⟶ V) :
    dsimp% (structureSheafMap f).hom.app (op V) ≫
        structureSheafPullback (c ≫ (baseChange f).map a) =
      structureSheafPullback a ≫ (toBaseChangeFst c).appTop :=
  structureSheafMap_app_comp_structureSheafPullback a _ _
    (ofScheme_map_toBaseChangeFst_comp_left c a)

/-- `structureSheafMap f` is the only morphism `𝒪_G ⟶ f_* 𝒪_F` that pulls back functions, in the
sense of `structureSheafMap_app_comp_structureSheafPullback`. -/
theorem eq_structureSheafMap
    {φ : structureSheaf G ⟶ (pushforward f CommRingCat.{u}).obj (structureSheaf F)}
    (hφ : ∀ {V : SmallEtale G} {U : SmallEtaleScheme G} {W : SmallEtaleScheme F}
      (a : (toSmallEtale G).obj U ⟶ V) (b : (toSmallEtale F).obj W ⟶ (baseChange f).obj V)
      (t : W.left ⟶ U.left), ofScheme.map t ≫ a.left = b.left ≫ baseChangeFst f V →
        dsimp% φ.hom.app (op V) ≫ structureSheafPullback b =
          structureSheafPullback a ≫ t.appTop) :
    φ = structureSheafMap f := by
  ext V : 3
  obtain ⟨U, a, ha⟩ := exists_surjectiveOnPoints V.unop
  obtain ⟨W, c, hc⟩ := exists_surjectiveOnPoints ((baseChange f).obj ((toSmallEtale G).obj U))
  exact structureSheaf_hom_ext (surjectiveOnPoints_comp_baseChange_map hc ha) <|
    (hφ a _ _ (ofScheme_map_toBaseChangeFst_comp_left c a)).trans
      (structureSheafMap_app_comp_structureSheafPullback_toBaseChangeFst c a).symm

/-- **Compatibility with identities**: the morphism `𝒪_F ⟶ (𝟙 F)_* 𝒪_F` is the identity. -/
@[reassoc (attr := simp)]
theorem structureSheafMap_id (F : AlgSpace.{u}) :
    structureSheafMap (𝟙 F) ≫ (pushforwardId F CommRingCat.{u}).hom.app (structureSheaf F) =
      𝟙 (structureSheaf F) := by
  ext V : 3
  obtain ⟨U, a, ha⟩ := exists_surjectiveOnPoints V.unop
  have h := structureSheafMap_app_comp_structureSheafPullback (f := 𝟙 F) a
    (a ≫ (baseChangeId F).inv.app V.unop) (𝟙 U.left) (by
      rw [ofScheme.map_id, MorphismProperty.Comma.comp_left, Category.assoc,
        baseChangeId_inv_app_left_fst]
      -- Both sides are `a.left`, with the identity of `U` written as `𝟙 (ofScheme.obj U.left)` on
      -- the left.
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  rw [Scheme.Hom.id_appTop, Category.comp_id,
    ← structureSheaf_map_comp_structureSheafPullback] at h
  refine structureSheaf_hom_ext ha ?_
  -- By the definition of `pushforwardId`, its component is restriction along `baseChangeId`.
  change (structureSheafMapApp (𝟙 F) V.unop ≫
    (structureSheaf F).obj.map ((baseChangeId F).inv.app V.unop).op) ≫ structureSheafPullback a =
      𝟙 _ ≫ structureSheafPullback a
  rw [Category.assoc, Category.id_comp]
  exact h

variable (g : G ⟶ H)

/-- **Compatibility with composition**: the morphism of structure sheaves of `f ≫ g` is the
composite `𝒪_H ⟶ g_* 𝒪_G ⟶ g_* f_* 𝒪_F`. -/
@[reassoc]
theorem structureSheafMap_comp :
    structureSheafMap (f ≫ g) ≫ (pushforwardComp f g CommRingCat.{u}).hom.app (structureSheaf F) =
      structureSheafMap g ≫ (pushforward g CommRingCat.{u}).map (structureSheafMap f) := by
  ext V : 3
  -- Choose a cover `U` of `V`, a cover `U'` of `U ×_H G`, and a cover `W` of `U' ×_G F`.
  obtain ⟨U, a, ha⟩ := exists_surjectiveOnPoints V.unop
  obtain ⟨U', c, hc⟩ := exists_surjectiveOnPoints ((baseChange g).obj ((toSmallEtale H).obj U))
  obtain ⟨W, d, hd⟩ := exists_surjectiveOnPoints ((baseChange f).obj ((toSmallEtale G).obj U'))
  let b := c ≫ (baseChange g).map a
  have hb : SurjectiveOnPoints b.left.hom := surjectiveOnPoints_comp_baseChange_map hc ha
  have h₁ : structureSheafMapApp g V.unop ≫ structureSheafPullback b =
      structureSheafPullback a ≫ (toBaseChangeFst c).appTop :=
    structureSheafMap_app_comp_structureSheafPullback_toBaseChangeFst c a
  have h₂ : structureSheafMapApp f ((baseChange g).obj V.unop) ≫
        structureSheafPullback (d ≫ (baseChange f).map b) =
      structureSheafPullback b ≫ (toBaseChangeFst d).appTop :=
    structureSheafMap_app_comp_structureSheafPullback_toBaseChangeFst d b
  have h₃ := structureSheafMap_app_comp_structureSheafPullback a
    ((d ≫ (baseChange f).map b) ≫ (baseChangeComp f g).inv.app V.unop)
    (toBaseChangeFst d ≫ toBaseChangeFst c) (by
      rw [MorphismProperty.Comma.comp_left, Category.assoc, baseChangeComp_inv_app_left_fst]
      -- `ofScheme.obj U'.left` is `((toSmallEtale G).obj U').left`, by `toSmallEtale_obj_left`.
      calc ofScheme.map (toBaseChangeFst d ≫ toBaseChangeFst c) ≫ a.left
        _ = ofScheme.map (toBaseChangeFst d) ≫ ofScheme.map (toBaseChangeFst c) ≫ a.left := by
          rw [ofScheme.map_comp]
          exact Category.assoc _ _ _
        _ = ofScheme.map (toBaseChangeFst d) ≫ b.left ≫ baseChangeFst g V.unop :=
          congrArg (_ ≫ ·) (ofScheme_map_toBaseChangeFst_comp_left c a)
        _ = _ := ofScheme_map_toBaseChangeFst_comp_left_assoc d b _)
  rw [← structureSheaf_map_comp_structureSheafPullback, Scheme.Hom.comp_appTop] at h₃
  refine structureSheaf_hom_ext (surjectiveOnPoints_comp_baseChange_map hd hb) ?_
  -- By the definition of `pushforwardComp`, its component is restriction along `baseChangeComp`.
  change (structureSheafMapApp (f ≫ g) V.unop ≫
      (structureSheaf F).obj.map ((baseChangeComp f g).inv.app V.unop).op) ≫
        structureSheafPullback (d ≫ (baseChange f).map b) =
    (structureSheafMapApp g V.unop ≫ structureSheafMapApp f ((baseChange g).obj V.unop)) ≫
      structureSheafPullback (d ≫ (baseChange f).map b)
  rw [Category.assoc, Category.assoc, h₂, reassoc_of% h₁]
  exact h₃

end StructureSheafMap

/-! ### Restriction of the structure sheaf along an étale morphism -/

section Map

variable (f : F ⟶ G) (hf : IsEtaleSpace f.hom)

/-- A scheme étale over `F`, regarded as a scheme étale over `G` by composition with the étale
morphism `f : F ⟶ G`. -/
private abbrev mapScheme (U : SmallEtaleScheme F) : SmallEtaleScheme G :=
  .mk (U.hom ≫ f) (U.prop.comp hf)

private theorem structureSheafObjIso_mapScheme_naturality {U U' : SmallEtaleScheme F}
    (h : U' ⟶ U) :
    (structureSheaf G).obj.map ((map f hf).map ((toSmallEtale F).map h)).op ≫
        (structureSheafObjIso (mapScheme f hf U')).hom =
      (structureSheafObjIso (mapScheme f hf U)).hom ≫ h.left.appTop :=
  structureSheaf_map_toSmallEtale_map_op (U := mapScheme f hf U) (W := mapScheme f hf U')
    (MorphismProperty.CostructuredArrow.homMk h.left trivial
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f) (h.w.trans (Category.comp_id _)))))

/-- On schemes étale over `F`, the restriction of the structure sheaf of `G` is the structure sheaf
of `F`: both are the functions. -/
private noncomputable def structureSheafRestrictEtaleSchemeIso :
    (toSmallEtale F).op ⋙ (map f hf).op ⋙ (structureSheaf G).obj ≅
      (toSmallEtale F).op ⋙ (structureSheaf F).obj :=
  (NatIso.ofComponents (fun U ↦ structureSheafObjIso (mapScheme f hf U.unop))
    (fun h ↦ structureSheafObjIso_mapScheme_naturality f hf h.unop) :
      (toSmallEtale F).op ⋙ (map f hf).op ⋙ (structureSheaf G).obj ≅
        (SmallEtaleScheme.forget F).op ⋙ Scheme.Γ) ≪≫ (structureSheafRestrictIso F).symm

/-- The isomorphism `structureSheafRestrictEtaleSchemeIso` as an isomorphism of sheaves on the
schemes étale over `F`. -/
private noncomputable def structureSheafRestrictEtaleSchemeSheafIso :
    ((toSmallEtale F).sheafPushforwardContinuous CommRingCat.{u} (smallEtaleSchemeTopology F)
      (smallEtaleTopology F)).obj (((map f hf).sheafPushforwardContinuous CommRingCat.{u}
        (smallEtaleTopology F) (smallEtaleTopology G)).obj (structureSheaf G)) ≅
      ((toSmallEtale F).sheafPushforwardContinuous CommRingCat.{u} (smallEtaleSchemeTopology F)
        (smallEtaleTopology F)).obj (structureSheaf F) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (structureSheafRestrictEtaleSchemeIso f hf)

/-- **The structure sheaf of `G` restricts to that of `F`** along an étale morphism `f : F ⟶ G`. On
a scheme `U` étale over `F` both are the ring of functions on `U`; the isomorphism is described
by `structureSheafRestrictEtaleIso_hom_app_comp_structureSheafPullback`. -/
noncomputable def structureSheafRestrictEtaleIso :
    ((map f hf).sheafPushforwardContinuous CommRingCat.{u} (smallEtaleTopology F)
      (smallEtaleTopology G)).obj (structureSheaf G) ≅ structureSheaf F :=
  ((toSmallEtale F).sheafPushforwardContinuous CommRingCat.{u} (smallEtaleSchemeTopology F)
    (smallEtaleTopology F)).preimageIso (structureSheafRestrictEtaleSchemeSheafIso f hf)

/-- The component of `structureSheafRestrictEtaleIso f hf` over `V`, with the sections of the
restriction of `𝒪_G` over `V` written as the sections of `𝒪_G` over `V ⟶ F ⟶ G`, which they are
by definition. -/
private noncomputable def structureSheafRestrictEtaleIsoApp (V : SmallEtale F) :
    (structureSheaf G).obj.obj (op ((map f hf).obj V)) ⟶ (structureSheaf F).obj.obj (op V) :=
  (structureSheafRestrictEtaleIso f hf).hom.hom.app (op V)

@[reassoc]
private theorem structureSheafRestrictEtaleIsoApp_naturality {U V : SmallEtale F} (a : U ⟶ V) :
    (structureSheaf G).obj.map ((map f hf).map a).op ≫ structureSheafRestrictEtaleIsoApp f hf U =
      structureSheafRestrictEtaleIsoApp f hf V ≫ (structureSheaf F).obj.map a.op :=
  (structureSheafRestrictEtaleIso f hf).hom.hom.naturality a.op

/-- The isomorphism `structureSheafRestrictEtaleIso` between the restriction of `𝒪_G` and `𝒪_F` is
compatible with pulling back sections to functions on a scheme `U` étale over `F`, which on the left
is regarded as a scheme étale over `G`. -/
@[reassoc (attr := simp)]
theorem structureSheafRestrictEtaleIso_hom_app_comp_structureSheafPullback {V : SmallEtale F}
    {U : SmallEtaleScheme F} (a : (toSmallEtale F).obj U ⟶ V) :
    dsimp% (structureSheafRestrictEtaleIso f hf).hom.hom.app (op V) ≫ structureSheafPullback a =
      structureSheafPullback (U := .mk (U.hom ≫ f) (U.prop.comp hf)) ((map f hf).map a) := by
  have hU : structureSheafRestrictEtaleIsoApp f hf ((toSmallEtale F).obj U) =
      (structureSheafObjIso (mapScheme f hf U)).hom ≫ (structureSheafObjIso U).inv :=
    congr($(((toSmallEtale F).sheafPushforwardContinuous CommRingCat.{u}
      (smallEtaleSchemeTopology F) (smallEtaleTopology F)).map_preimage
        (structureSheafRestrictEtaleSchemeSheafIso f hf).hom).hom.app (op U)).trans
      (congrArg ((structureSheafObjIso (mapScheme f hf U)).hom ≫ ·)
        (structureSheafRestrictIso_inv_app U))
  rw [← structureSheaf_map_comp_structureSheafObjIso_hom a]
  change structureSheafRestrictEtaleIsoApp f hf V ≫ _ = _
  rw [← structureSheafRestrictEtaleIsoApp_naturality_assoc, (Iso.eq_comp_inv _).1 hU]
  exact structureSheaf_map_comp_structureSheafObjIso_hom (U := mapScheme f hf U)
    ((map f hf).map a)

end Map

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
