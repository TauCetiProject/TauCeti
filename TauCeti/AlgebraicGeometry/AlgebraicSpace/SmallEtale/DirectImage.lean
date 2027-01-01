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
along `f`. Pulling back functions defines a morphism of sheaves of rings `𝒪_G ⟶ f_* 𝒪_F`,
`Spaces.AlgSpace.structureSheafMap f`, which makes `f_*` the direct image of the morphism of ringed
sites `(F_ét, 𝒪_F) ⟶ (G_ét, 𝒪_G)` (Stacks, Lemma 66.18.8 (03G2)). It is characterized by its effect
on functions (`Spaces.AlgSpace.structureSheafMap_app_comp_structureSheafPullback` and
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
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheafComposeIso`: the structure sheaf of `G`
  restricts to that of `F` along an étale morphism.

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
composition with `f` is left adjoint to direct image along `f`. So composition with `f` and base
change along `f` define the same geometric morphism (Stacks, Lemma 66.18.11 (03LP)). -/
@[stacks 03LP]
noncomputable abbrev restrictPushforwardAdj (hf : IsEtaleSpace f.hom) :
    (compose f hf).sheafPushforwardContinuous A (smallEtaleTopology F) (smallEtaleTopology G) ⊣
      pushforward f A :=
  (composeBaseChangeAdj f hf).sheafPushforwardContinuous _ _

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
  ofScheme.preimage (c.left ≫ pullback.fst U.hom f)

variable {f} in
@[simp]
theorem ofScheme_map_toBaseChangeFst {U : SmallEtaleScheme G} {W : SmallEtaleScheme F}
    (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U)) :
    ofScheme.map (toBaseChangeFst c) = c.left ≫ pullback.fst U.hom f :=
  ofScheme.map_preimage _

variable {f} in
/-- `toBaseChangeFst c` is the only morphism of schemes inducing the first component of `c`. -/
theorem eq_toBaseChangeFst {U : SmallEtaleScheme G} {W : SmallEtaleScheme F}
    {c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U)}
    {t : W.left ⟶ U.left} (ht : ofScheme.map t = c.left ≫ pullback.fst U.hom f) :
    t = toBaseChangeFst c :=
  ofScheme.map_injective (ht.trans (ofScheme_map_toBaseChangeFst c).symm)

variable {f} in
theorem toBaseChangeFst_map_comp {U : SmallEtaleScheme G} {W W' : SmallEtaleScheme F}
    (h : W' ⟶ W) (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U)) :
    toBaseChangeFst ((toSmallEtale F).map h ≫ c) = h.left ≫ toBaseChangeFst c :=
  (eq_toBaseChangeFst <| by
    rw [Functor.map_comp, ofScheme_map_toBaseChangeFst]
    exact (Category.assoc _ _ _).symm).symm

variable {f} in
theorem toBaseChangeFst_comp_map {U U' : SmallEtaleScheme G} {W : SmallEtaleScheme F}
    (c : (toSmallEtale F).obj W ⟶ (baseChange f).obj ((toSmallEtale G).obj U')) (h : U' ⟶ U) :
    toBaseChangeFst (c ≫ (baseChange f).map ((toSmallEtale G).map h)) =
      toBaseChangeFst c ≫ h.left :=
  (eq_toBaseChangeFst <| by
    rw [Functor.map_comp, ofScheme_map_toBaseChangeFst]
    exact (Category.assoc _ _ _).trans <| (congrArg (c.left ≫ ·)
      (baseChange_map_left_fst f ((toSmallEtale G).map h)).symm).trans
        (Category.assoc _ _ _).symm).symm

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

private theorem structureSheafMap_app_toSmallEtale (U : SmallEtaleScheme G) :
    (structureSheafMap f).hom.app (op ((toSmallEtale G).obj U)) =
      (structureSheafObjIso U).hom ≫ functionsPullback f U :=
  congr($((Functor.IsCoverDense.restrictHomEquivHom (G := toSmallEtale G)
    (K := smallEtaleTopology G)
    (ℱ' := (pushforward f CommRingCat.{u}).obj (structureSheaf F))).symm_apply_apply
      (structureSheafMapRestrict f)).app (op U))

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
    (ht : ofScheme.map t ≫ a.left = b.left ≫ pullback.fst V.hom f) :
    dsimp% (structureSheafMap f).hom.app (op V) ≫ structureSheafPullback b =
      structureSheafPullback a ≫ t.appTop := by
  let c := baseChangeLift (W := (toSmallEtale F).obj W) (V := (toSmallEtale G).obj U)
    (ofScheme.map t) (comp_hom_eq_of_comp_left_eq ht)
  have hct : t = toBaseChangeFst c :=
    eq_toBaseChangeFst (baseChangeLift_left_fst (W := (toSmallEtale F).obj W)
      (V := (toSmallEtale G).obj U) (ofScheme.map t) _).symm
  have hc : functionsPullback f U ≫ structureSheafPullback c = t.appTop :=
    (functionsPullback_comp_structureSheafPullback f c).trans (congrArg _ hct.symm)
  have hnat : (structureSheafMap f).hom.app (op V) ≫
      (structureSheaf F).obj.map ((baseChange f).map a).op =
        structureSheafPullback a ≫ functionsPullback f U := by
    refine ((structureSheafMap f).hom.naturality a.op).symm.trans ?_
    rw [structureSheafMap_app_toSmallEtale, ← structureSheaf_map_comp_structureSheafObjIso_hom a]
    exact (Category.assoc _ _ _).symm
  rw [← baseChangeLift_comp_baseChange_map (W := (toSmallEtale F).obj W) ht,
    ← structureSheaf_map_comp_structureSheafPullback, ← hc]
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ structureSheafPullback c) hnat).trans (Category.assoc _ _ _)

/-- `structureSheafMap f` is the only morphism `𝒪_G ⟶ f_* 𝒪_F` that pulls back functions, in the
sense of `structureSheafMap_app_comp_structureSheafPullback`. -/
theorem eq_structureSheafMap
    {φ : structureSheaf G ⟶ (pushforward f CommRingCat.{u}).obj (structureSheaf F)}
    (hφ : ∀ {V : SmallEtale G} {U : SmallEtaleScheme G} {W : SmallEtaleScheme F}
      (a : (toSmallEtale G).obj U ⟶ V) (b : (toSmallEtale F).obj W ⟶ (baseChange f).obj V)
      (t : W.left ⟶ U.left), ofScheme.map t ≫ a.left = b.left ≫ pullback.fst V.hom f →
        dsimp% φ.hom.app (op V) ≫ structureSheafPullback b =
          structureSheafPullback a ≫ t.appTop) :
    φ = structureSheafMap f := by
  ext V : 3
  obtain ⟨U, a, ha⟩ := exists_surjectiveOnPoints V.unop
  obtain ⟨W, c, hc⟩ := exists_surjectiveOnPoints ((baseChange f).obj ((toSmallEtale G).obj U))
  have hb : SurjectiveOnPoints (c ≫ (baseChange f).map a).left.hom :=
    SurjectiveOnPoints.comp_mem _ _ hc (surjectiveOnPoints_baseChange_map f ha)
  have ht := (congrArg (· ≫ a.left) (ofScheme_map_toBaseChangeFst c)).trans
    (comp_baseChange_map_left_fst c a).symm
  exact structureSheaf_hom_ext hb <|
    (hφ a _ _ ht).trans (structureSheafMap_app_comp_structureSheafPullback a _ _ ht).symm

/-- **Compatibility with identities**: the morphism `𝒪_F ⟶ (𝟙 F)_* 𝒪_F` is the identity. -/
@[reassoc (attr := simp)]
theorem structureSheafMap_id (F : AlgSpace.{u}) :
    structureSheafMap (𝟙 F) ≫ (pushforwardId F CommRingCat.{u}).hom.app (structureSheaf F) =
      𝟙 (structureSheaf F) := by
  ext V : 3
  obtain ⟨U, a, ha⟩ := exists_surjectiveOnPoints V.unop
  have h := structureSheafMap_app_comp_structureSheafPullback (f := 𝟙 F) a
    (a ≫ (baseChangeId F).inv.app V.unop) (𝟙 U.left) <|
      (congrArg (· ≫ a.left) (ofScheme.map_id _)).trans <| (Category.id_comp _).trans <|
        ((Category.assoc _ _ _).trans <| (congrArg (a.left ≫ ·)
          (baseChangeId_inv_app_left_fst V.unop)).trans (Category.comp_id _)).symm
  rw [Scheme.Hom.id_appTop, Category.comp_id,
    ← structureSheaf_map_comp_structureSheafPullback] at h
  refine structureSheaf_hom_ext ha ?_
  simpa using! (Category.assoc _ _ _).trans h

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
  have hb : SurjectiveOnPoints b.left.hom :=
    SurjectiveOnPoints.comp_mem _ _ hc (surjectiveOnPoints_baseChange_map g ha)
  have hdb : SurjectiveOnPoints (d ≫ (baseChange f).map b).left.hom :=
    SurjectiveOnPoints.comp_mem _ _ hd (surjectiveOnPoints_baseChange_map f hb)
  have hc' : ofScheme.map (toBaseChangeFst c) ≫ a.left = b.left ≫ pullback.fst V.unop.hom g :=
    (congrArg (· ≫ a.left) (ofScheme_map_toBaseChangeFst c)).trans
      (comp_baseChange_map_left_fst c a).symm
  have hd' : ofScheme.map (toBaseChangeFst d) ≫ b.left =
      (d ≫ (baseChange f).map b).left ≫ pullback.fst (pullback.snd V.unop.hom g) f :=
    (congrArg (· ≫ b.left) (ofScheme_map_toBaseChangeFst d)).trans
      (comp_baseChange_map_left_fst d b).symm
  have h₁ := structureSheafMap_app_comp_structureSheafPullback a b _ hc'
  have h₂ := structureSheafMap_app_comp_structureSheafPullback b (d ≫ (baseChange f).map b) _ hd'
  have h₃ := structureSheafMap_app_comp_structureSheafPullback a
    ((d ≫ (baseChange f).map b) ≫ (baseChangeComp f g).inv.app V.unop)
    (toBaseChangeFst d ≫ toBaseChangeFst c) <|
      (congrArg (· ≫ a.left) (ofScheme.map_comp _ _)).trans <| (Category.assoc _ _ _).trans <|
        (congrArg (ofScheme.map (toBaseChangeFst d) ≫ ·) hc').trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ pullback.fst V.unop.hom g) hd').trans <| (Category.assoc _ _ _).trans <|
        (congrArg ((d ≫ (baseChange f).map b).left ≫ ·)
          (baseChangeComp_inv_app_left_fst f g V.unop).symm).trans (Category.assoc _ _ _).symm
  rw [← structureSheaf_map_comp_structureSheafPullback, Scheme.Hom.comp_appTop] at h₃
  refine structureSheaf_hom_ext hdb ?_
  refine ((Category.assoc _ _ _).trans h₃).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ (toBaseChangeFst d).appTop)
    h₁.symm).trans <| (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂.symm)

end StructureSheafMap

/-! ### Restriction of the structure sheaf along an étale morphism -/

section Compose

variable (f : F ⟶ G) (hf : IsEtaleSpace f.hom)

/-- A scheme étale over `F`, regarded as a scheme étale over `G` by composition with the étale
morphism `f : F ⟶ G`. -/
private abbrev composeScheme (U : SmallEtaleScheme F) : SmallEtaleScheme G :=
  .mk (U.hom ≫ f) (U.prop.comp hf)

private theorem structureSheafObjIso_composeScheme_naturality {U U' : SmallEtaleScheme F}
    (h : U' ⟶ U) :
    (structureSheaf G).obj.map ((compose f hf).map ((toSmallEtale F).map h)).op ≫
        (structureSheafObjIso (composeScheme f hf U')).hom =
      (structureSheafObjIso (composeScheme f hf U)).hom ≫ h.left.appTop :=
  structureSheaf_map_toSmallEtale_map_op (U := composeScheme f hf U) (W := composeScheme f hf U')
    (MorphismProperty.CostructuredArrow.homMk h.left trivial
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f) (h.w.trans (Category.comp_id _)))))

/-- On schemes étale over `F`, the restriction of the structure sheaf of `G` is the structure sheaf
of `F`: both are the functions. -/
private noncomputable def structureSheafComposeRestrictIso :
    (toSmallEtale F).op ⋙ (compose f hf).op ⋙ (structureSheaf G).obj ≅
      (toSmallEtale F).op ⋙ (structureSheaf F).obj :=
  (NatIso.ofComponents (fun U ↦ structureSheafObjIso (composeScheme f hf U.unop))
    (fun h ↦ structureSheafObjIso_composeScheme_naturality f hf h.unop) :
      (toSmallEtale F).op ⋙ (compose f hf).op ⋙ (structureSheaf G).obj ≅
        (SmallEtaleScheme.forget F).op ⋙ Scheme.Γ) ≪≫ (structureSheafRestrictIso F).symm

/-- The isomorphism `structureSheafComposeRestrictIso` as an isomorphism of sheaves on the schemes
étale over `F`. -/
private noncomputable def structureSheafComposeRestrictSheafIso :
    ((toSmallEtale F).sheafPushforwardContinuous CommRingCat.{u} (smallEtaleSchemeTopology F)
      (smallEtaleTopology F)).obj (((compose f hf).sheafPushforwardContinuous CommRingCat.{u}
        (smallEtaleTopology F) (smallEtaleTopology G)).obj (structureSheaf G)) ≅
      ((toSmallEtale F).sheafPushforwardContinuous CommRingCat.{u} (smallEtaleSchemeTopology F)
        (smallEtaleTopology F)).obj (structureSheaf F) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (structureSheafComposeRestrictIso f hf)

/-- **The structure sheaf of `G` restricts to that of `F`** along an étale morphism `f : F ⟶ G`. On
a scheme `U` étale over `F` both are the ring of functions on `U`; the isomorphism is described
by `structureSheafComposeIso_hom_app_comp_structureSheafPullback`. -/
noncomputable def structureSheafComposeIso :
    ((compose f hf).sheafPushforwardContinuous CommRingCat.{u} (smallEtaleTopology F)
      (smallEtaleTopology G)).obj (structureSheaf G) ≅ structureSheaf F :=
  ((toSmallEtale F).sheafPushforwardContinuous CommRingCat.{u} (smallEtaleSchemeTopology F)
    (smallEtaleTopology F)).preimageIso (structureSheafComposeRestrictSheafIso f hf)

/-- The isomorphism `structureSheafComposeIso` between the restriction of `𝒪_G` and `𝒪_F` is
compatible with pulling back sections to functions on a scheme `U` étale over `F`, which on the left
is regarded as a scheme étale over `G`. -/
theorem structureSheafComposeIso_hom_app_comp_structureSheafPullback {V : SmallEtale F}
    {U : SmallEtaleScheme F} (a : (toSmallEtale F).obj U ⟶ V) :
    dsimp% (structureSheafComposeIso f hf).hom.hom.app (op V) ≫ structureSheafPullback a =
      structureSheafPullback (U := .mk (U.hom ≫ f) (U.prop.comp hf)) ((compose f hf).map a) := by
  have hU : (structureSheafComposeIso f hf).hom.hom.app (op ((toSmallEtale F).obj U)) =
      (structureSheafObjIso (composeScheme f hf U)).hom ≫ (structureSheafObjIso U).inv :=
    congr($(((toSmallEtale F).sheafPushforwardContinuous CommRingCat.{u}
      (smallEtaleSchemeTopology F) (smallEtaleTopology F)).map_preimage
        (structureSheafComposeRestrictSheafIso f hf).hom).hom.app (op U)).trans
      (congrArg ((structureSheafObjIso (composeScheme f hf U)).hom ≫ ·)
        (structureSheafRestrictIso_inv_app U))
  have hnat := (structureSheafComposeIso f hf).hom.hom.naturality a.op
  rw [hU] at hnat
  rw [← structureSheaf_map_comp_structureSheafObjIso_hom a]
  refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ (structureSheafObjIso U).hom)
    hnat.symm).trans <| (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
    (structureSheafObjIso U).inv_hom_id).trans (Category.comp_id _))).trans ?_
  exact structureSheaf_map_comp_structureSheafObjIso_hom (U := composeScheme f hf U)
    ((compose f hf).map a)

end Compose

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
