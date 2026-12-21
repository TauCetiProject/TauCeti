/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Restriction maps of pushforwards of module sheaves

For open immersions `i : W ⟶ U` and `j : U ⟶ X` with composite `k`, this file constructs the
restriction map `j_* M ⟶ k_* (M|_W)` of module sheaves on `X`
(`AlgebraicGeometry.Scheme.Modules.pushforwardRestriction`), which on sections restricts sections
of `M` from `j⁻¹ T` to the image of `k⁻¹ T`.

* `Scheme.Modules.restrictFunctorComp_inv_app_comp_restrictFunctor_map_pushforwardRestriction_app`:
  restricted to `W`, the restriction map followed by the counit of `k` is the restriction of the
  counit of `j`.
* `Scheme.Modules.isIso_restrictFunctor_map_pushforwardRestriction_app`: for
  opens `W ≤ V` and `U` of `X` with `U ⊓ V ≤ W`, the restriction map
  `(V.ι)_* M ⟶ (W.ι)_* (M|_W)` becomes an isomorphism after restriction to `U`.

These are the termwise inputs of the restriction maps of total direct images in
`TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion`.

The presheaf of endofunctors `V ↦ (V.ι)_* (M|_V)` assigns restriction followed by
direct image to each open. Evaluating it at a module supplies the coefficients of the
sheaf-valued Čech complex.
-/

public section

noncomputable section

open CategoryTheory Limits Functor Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- If a module vanishes on a source open, its pushforward vanishes on every target open
whose inverse image is contained in that source open. -/
theorem isZero_restrict_pushforward_of_preimage_le (i : Z ⟶ X) (M : Z.Modules)
    {U : X.Opens} {W : Z.Opens} (hUW : i ⁻¹ᵁ U ≤ W) (hW : IsZero (M.restrict W.ι)) :
    IsZero (((pushforward i).obj M).restrict U.ι) := by
  rw [isZero_restrict_iff]
  intro V hV
  rw [pushforward_obj_obj]
  exact (isZero_restrict_iff M W).mp hW (i ⁻¹ᵁ V) ((i.preimage_mono hV).trans hUW)

section Restriction

variable {W U X : Scheme.{u}} (i : W ⟶ U) (j : U ⟶ X) (k : W ⟶ X) (w : i ≫ j = k)
  [IsOpenImmersion i]

/-- For open immersions `i : W ⟶ U` and `j : U ⟶ X` with composite `k`, the restriction map
`j_* M ⟶ k_* (M|_W)` of module sheaves on `X`: the pushforward along `j` of the unit
`M ⟶ i_* (M|_W)` of the adjunction between restriction and pushforward along `i`, followed by
the identification `j_* i_* = k_*`. On sections over an open `T` of `X` it restricts sections of
`M` over `j⁻¹ T` to the image under `i` of `k⁻¹ T`. -/
def pushforwardRestriction : pushforward j ⟶ restrictFunctor i ⋙ pushforward k :=
  whiskerRight (restrictAdjunction i).unit (pushforward j) ≫
    whiskerLeft (restrictFunctor i) ((pushforwardComp i j).hom ≫ (pushforwardCongr w).hom)

@[simp]
lemma pushforwardRestriction_app_app (M : U.Modules) (T : X.Opens) :
    ((pushforwardRestriction i j k w).app M).app T =
      M.presheaf.map (homOfLE (show i ''ᵁ (k ⁻¹ᵁ T) ≤ j ⁻¹ᵁ T by
        subst w; exact i.image_preimage_le (j ⁻¹ᵁ T))).op := by
  subst w
  simp only [pushforwardRestriction, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Hom.comp_app, pushforward_map_app, restrictAdjunction_unit_app_app, pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app]
  -- Both sides restrict sections of `M`. The sections of `k_* (M|_W)` are sections of `M` only
  -- after unfolding `pushforward` and `restrict`, hence `erw`; morphisms of opens are unique.
  erw [← Functor.map_comp]
  exact congrArg M.presheaf.map (Subsingleton.elim _ _)

/-- Restricted to `W` along `k`, the restriction map `j_* M ⟶ k_* (M|_W)` followed by the counit of
`k` is the restriction to `W` of the counit `(j_* M)|_U ⟶ M` of `j`, up to the comparison
`((j_* M)|_U)|_W ≅ (j_* M)|_W`. -/
lemma restrictFunctorComp_inv_app_comp_restrictFunctor_map_pushforwardRestriction_app
    [IsOpenImmersion j] [IsOpenImmersion k] (M : U.Modules) :
    ((restrictFunctorComp i j).inv.app _ ≫ (restrictFunctorCongr w).hom.app _) ≫
      (restrictFunctor k).map ((pushforwardRestriction i j k w).app M) ≫
        (restrictAdjunction k).counit.app ((restrictFunctor i).obj M) =
      (restrictFunctor i).map ((restrictAdjunction j).counit.app M) := by
  refine hom_ext _ _ fun T ↦ ?_
  -- On sections, restriction acts on a morphism as the morphism over the image.
  have h₁ : ((restrictFunctor k).map ((pushforwardRestriction i j k w).app M)).app T =
      ((pushforwardRestriction i j k w).app M).app (k ''ᵁ T) := rfl
  have h₂ : ((restrictFunctor i).map ((restrictAdjunction j).counit.app M)).app T =
      ((restrictAdjunction j).counit.app M).app (i ''ᵁ T) := rfl
  simp only [Hom.comp_app, h₁, h₂, restrictFunctorComp_inv_app_app,
    restrictFunctorCongr_hom_app_app, restrictAdjunction_counit_app_app,
    pushforwardRestriction_app_app, restrict_map, eqToHom_map]
  -- The sections of `j_* M` and of `M|_W` are sections of `M`, and their restriction maps are
  -- those of `M`, but only after unfolding `pushforward` and `restrict`, hence `erw`. Merge the
  -- two pairs of restriction maps, write the first as a restriction map of `M` and merge again;
  -- the composite restriction maps agree since morphisms of opens are unique.
  erw [← Functor.map_comp, ← Functor.map_comp]
  simp only [← op_comp]
  erw [pushforward_obj_presheaf_map, ← Functor.map_comp]
  exact congrArg M.presheaf.map (Subsingleton.elim _ _)

/-- Transposing a composite through two open charts agrees with transposing along the chart
inclusion of their composite, using the canonical identifications of the restrictions. -/
theorem restrictAdjunction_homEquiv_symm_comp_pushforward_map
    {W U X : Scheme.{u}} {i : W ⟶ U} {j : U ⟶ X} {k : W ⟶ X} (w : i ≫ j = k)
    [IsOpenImmersion i] [IsOpenImmersion j]
    {L : X.Modules} {M : U.Modules} {N : W.Modules}
    (x : L ⟶ (pushforward j).obj M) (y : M ⟶ (pushforward i).obj N) :
    letI : IsOpenImmersion k := w ▸ inferInstanceAs (IsOpenImmersion (i ≫ j))
    (restrictFunctorCongr w).hom.app L ≫
        ((restrictAdjunction k).homEquiv _ _).symm
          (x ≫ (pushforward j).map y ≫
            (pushforwardComp i j).hom.app N ≫ (pushforwardCongr w).hom.app N) =
      (restrictFunctorComp i j).hom.app L ≫
        (restrictFunctor i).map (((restrictAdjunction j).homEquiv _ _).symm x) ≫
          ((restrictAdjunction i).homEquiv _ _).symm y := by
  have : IsOpenImmersion k := w ▸ inferInstanceAs (IsOpenImmersion (i ≫ j))
  let y' := ((restrictAdjunction i).homEquiv _ _).symm y
  let e := (pushforwardComp i j).hom ≫ (pushforwardCongr w).hom
  have hy : y = (restrictAdjunction i).homEquiv _ _ y' := (Equiv.apply_symm_apply _ _).symm
  have hfactor : (pushforward j).map y ≫ e.app N =
      (pushforwardRestriction i j k w).app M ≫ (pushforward k).map y' := by
    conv_lhs => rw [hy, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    have hnat := e.naturality y'
    simp only [Functor.comp_map] at hnat
    rw [hnat]
    simp only [pushforwardRestriction, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app,
      Category.assoc, e]
  rw [← NatTrans.comp_app, hfactor, ← Category.assoc x, Adjunction.homEquiv_naturality_right_symm,
    ← cancel_epi ((restrictFunctorComp i j).inv.app L)]
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  have hnat := ((restrictFunctorComp i j).inv ≫ (restrictFunctorCongr w).hom).naturality x
  simp only [NatTrans.comp_app, Functor.comp_map] at hnat
  rw [← reassoc_of% hnat,
    reassoc_of% (restrictFunctorComp_inv_app_comp_restrictFunctor_map_pushforwardRestriction_app
      i j k w M)]
  simp only [y', Adjunction.homEquiv_counit]

/-- For opens `W ≤ V` and `U` of `X` with `U ⊓ V ≤ W`, the restriction map
`(V.ι)_* M ⟶ (W.ι)_* (M|_W)` becomes an isomorphism after restriction to `U`: over an open
contained in `U`, both sides are the sections of `M` over its intersection with `V`. -/
lemma isIso_restrictFunctor_map_pushforwardRestriction_app {X : Scheme.{u}} {U V W : X.Opens}
    (hWV : W ≤ V) (hUVW : U ⊓ V ≤ W) (M : V.toScheme.Modules) :
    IsIso ((restrictFunctor U.ι).map
      ((pushforwardRestriction (X.homOfLE hWV) V.ι W.ι (X.homOfLE_ι hWV)).app M)) := by
  refine isIso_restrictFunctor_map_of_isIso_app _ U fun T hT ↦ ?_
  rw [pushforwardRestriction_app_app]
  have e : (X.homOfLE hWV) ''ᵁ (W.ι ⁻¹ᵁ T) = V.ι ⁻¹ᵁ T := by
    rw [← X.homOfLE_ι hWV, Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.opensRange_homOfLE, inf_eq_right]
    intro x hx
    exact hUVW ⟨hT hx, x.property⟩
  -- Morphisms of opens are unique, so the restriction is along the equality `e`.
  rw [show homOfLE _ = eqToHom e from rfl]
  exact (M.presheaf.mapIso (eqToIso e).op).isIso_hom

end Restriction

section NestedOpens

variable {X : Scheme.{u}}

/-- Restriction to an open subscheme followed by direct image to the ambient scheme. -/
abbrev _root_.AlgebraicGeometry.Scheme.Opens.restrictPushforward (V : X.Opens) :
    X.Modules ⥤ X.Modules :=
  restrictFunctor V.ι ⋙ pushforward V.ι

/-- The restriction between direct images of the module on two nested opens. -/
def restrictPushforwardMap {V W : X.Opens} (h : W ≤ V) :
    V.restrictPushforward ⟶ W.restrictPushforward :=
  let j := X.homOfLE h
  Functor.whiskerLeft (restrictFunctor V.ι)
      (pushforwardRestriction j V.ι W.ι (X.homOfLE_ι h)) ≫
    Functor.whiskerRight ((restrictFunctorComp j V.ι).inv ≫
      (restrictFunctorCongr (X.homOfLE_ι h)).hom) (pushforward W.ι)

/-- The direct-image restriction acts by restriction of sections. -/
@[simp]
theorem restrictPushforwardMap_app_app {V W : X.Opens} (h : W ≤ V)
    (M : X.Modules) (T : X.Opens) :
    ((restrictPushforwardMap h).app M).app T =
      M.presheaf.map (homOfLE (Scheme.Opens.ι_image_preimage_mono h T)).op := by
  simp only [restrictPushforwardMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Hom.comp_app, pushforward_map_app, pushforwardRestriction_app_app,
    restrictFunctorComp_inv_app_app, restrictFunctorCongr_hom_app_app, restrict_map]
  -- The restricted and pushed-forward section objects have the same carrier.
  erw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg M.presheaf.map (Subsingleton.elim _ _)

/-- The presheaf of endofunctors assigning to an open the direct image of restriction to it. -/
def _root_.AlgebraicGeometry.Scheme.restrictPushforwardPresheaf (X : Scheme.{u}) :
    X.Opensᵒᵖ ⥤ X.Modules ⥤ X.Modules where
  obj V := V.unop.restrictPushforward
  map f := restrictPushforwardMap (leOfHom f.unop)
  map_id V := NatTrans.ext (funext fun M ↦ hom_ext _ _ fun T ↦ by
    rw [restrictPushforwardMap_app_app]
    exact M.presheaf.map_id _)
  map_comp f g := NatTrans.ext (funext fun M ↦ hom_ext _ _ fun T ↦ by
    rw [NatTrans.comp_app, Hom.comp_app, restrictPushforwardMap_app_app,
      restrictPushforwardMap_app_app, restrictPushforwardMap_app_app]
    -- Composition uses the section maps of the original module.
    erw [← Functor.map_comp]
    rfl)

/-- Restricting the direct image on an open along the identity inclusion is the identity. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Opens.restrictPushforwardMap_refl (V : X.Opens) :
    restrictPushforwardMap (le_refl V) = 𝟙 (V.restrictPushforward) :=
  X.restrictPushforwardPresheaf.map_id (op V)

/-- Restriction maps of restricted direct images compose along nested opens. -/
@[simp, reassoc]
theorem restrictPushforwardMap_comp {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) :
    restrictPushforwardMap h ≫ restrictPushforwardMap h' = restrictPushforwardMap (h'.trans h) :=
  (X.restrictPushforwardPresheaf.map_comp (homOfLE h).op (homOfLE h').op).symm

/-- At an open, the endofunctor restricts to the open and pushes forward. -/
@[simp]
theorem restrictPushforwardPresheaf_obj (V : X.Opensᵒᵖ) :
    X.restrictPushforwardPresheaf.obj V = V.unop.restrictPushforward :=
  (rfl)

/-- Evaluating the presheaf at a module and an open gives its restricted direct image. -/
def restrictPushforwardPresheafObjIso (M : X.Modules) (V : X.Opensᵒᵖ) :
    (X.restrictPushforwardPresheaf.flip.obj M).obj V ≅ V.unop.restrictPushforward.obj M :=
  Iso.refl _

/-- The chart identification is the isomorphism induced by the equality of the two
evaluated objects. -/
@[simp]
theorem restrictPushforwardPresheafObjIso_eq (M : X.Modules) (V : X.Opensᵒᵖ) :
    restrictPushforwardPresheafObjIso M V =
      eqToIso (congrArg (fun F : X.Modules ⥤ X.Modules ↦ F.obj M)
        (restrictPushforwardPresheaf_obj V)) := by
  unfold restrictPushforwardPresheafObjIso
  rfl

/-- The identification of chart objects commutes with maps of coefficient modules. -/
@[reassoc]
theorem restrictPushforwardPresheafObjIso_naturality {M N : X.Modules} (f : M ⟶ N)
    (V : X.Opensᵒᵖ) :
    (X.restrictPushforwardPresheaf.flip.map f).app V ≫
        (restrictPushforwardPresheafObjIso N V).hom =
      (restrictPushforwardPresheafObjIso M V).hom ≫ V.unop.restrictPushforward.map f := by
  -- Evaluation at `V` makes both identification maps identities on the chart objects.
  change V.unop.restrictPushforward.map f ≫ 𝟙 _ = 𝟙 _ ≫ V.unop.restrictPushforward.map f
  simp only [Category.comp_id, Category.id_comp]

/-- The evaluated presheaf map is the chart restriction under the object identifications. -/
@[reassoc]
theorem restrictPushforwardPresheaf_map_comp_objIso (M : X.Modules) {V W : X.Opensᵒᵖ} (i : V ⟶ W) :
    (X.restrictPushforwardPresheaf.map i).app M ≫
        (restrictPushforwardPresheafObjIso M W).hom =
      (restrictPushforwardPresheafObjIso M V).hom ≫
        (restrictPushforwardMap (leOfHom i.unop)).app M := by
  -- Write the identity maps at the chart objects used by `restrictPushforwardMap`.
  change (restrictPushforwardMap (leOfHom i.unop)).app M ≫
      𝟙 (W.unop.restrictPushforward.obj M) =
    𝟙 (V.unop.restrictPushforward.obj M) ≫ (restrictPushforwardMap (leOfHom i.unop)).app M
  simp only [Category.comp_id, Category.id_comp]

/-- After applying an arbitrary functor, chart restrictions commute with the chart
identifications of the evaluated restriction-pushforward presheaf. -/
@[reassoc]
theorem map_restrictPushforwardPresheaf_map_comp_objIso {C : Type*} [Category* C]
    (M : X.Modules) (F : X.Modules ⥤ C) {V W : X.Opensᵒᵖ} (i : V ⟶ W) :
    F.map ((X.restrictPushforwardPresheaf.flip.obj M).map i) ≫
        (F.mapIso (restrictPushforwardPresheafObjIso M W)).hom =
      (F.mapIso (restrictPushforwardPresheafObjIso M V)).hom ≫
        F.map ((restrictPushforwardMap (leOfHom i.unop)).app M) := by
  simpa only [Functor.flip_obj_map, Functor.map_comp, Functor.mapIso_hom] using
    congrArg F.map (restrictPushforwardPresheaf_map_comp_objIso M i)

/-- Assemble a map out of the evaluated restriction-pushforward presheaf from chart
components that commute with the restriction maps between direct images. -/
def restrictPushforwardPresheafNatTrans {C : Type*} [Category* C]
    (M : X.Modules) (F : X.Modules ⥤ C) (Q : X.Opensᵒᵖ ⥤ C)
    (φ : ∀ V : X.Opensᵒᵖ, F.obj (V.unop.restrictPushforward.obj M) ⟶ Q.obj V)
    (hφ : ∀ {V W : X.Opensᵒᵖ} (i : V ⟶ W),
      F.map ((restrictPushforwardMap (leOfHom i.unop)).app M) ≫ φ W = φ V ≫ Q.map i) :
    X.restrictPushforwardPresheaf.flip.obj M ⋙ F ⟶ Q where
  app V := F.map (restrictPushforwardPresheafObjIso M V).hom ≫ φ V
  naturality V W i := by
    have h := map_restrictPushforwardPresheaf_map_comp_objIso_assoc M F i (φ W)
    simp only [Functor.mapIso_hom] at h
    rw [Functor.comp_map, h, hφ i, Category.assoc]

/-- The assembled map is the chart identification followed by the given component. -/
@[simp]
theorem restrictPushforwardPresheafNatTrans_app {C : Type*} [Category* C]
    (M : X.Modules) (F : X.Modules ⥤ C) (Q : X.Opensᵒᵖ ⥤ C)
    (φ : ∀ V : X.Opensᵒᵖ, F.obj (V.unop.restrictPushforward.obj M) ⟶ Q.obj V)
    (hφ) (V : X.Opensᵒᵖ) :
    (restrictPushforwardPresheafNatTrans M F Q φ hφ).app V =
      F.map (restrictPushforwardPresheafObjIso M V).hom ≫ φ V :=
  (rfl)

/-- Assemble natural chart isomorphisms out of the evaluated restriction-pushforward presheaf. -/
def restrictPushforwardPresheafNatIso {C : Type*} [Category* C]
    (M : X.Modules) (F : X.Modules ⥤ C) (Q : X.Opensᵒᵖ ⥤ C)
    (e : ∀ V : X.Opensᵒᵖ, F.obj (V.unop.restrictPushforward.obj M) ≅ Q.obj V)
    (he : ∀ {V W : X.Opensᵒᵖ} (i : V ⟶ W),
      F.map ((restrictPushforwardMap (leOfHom i.unop)).app M) ≫ (e W).hom =
        (e V).hom ≫ Q.map i) :
    X.restrictPushforwardPresheaf.flip.obj M ⋙ F ≅ Q :=
  let φ := restrictPushforwardPresheafNatTrans M F Q (fun V ↦ (e V).hom) he
  NatIso.ofComponents (fun V ↦ F.mapIso (restrictPushforwardPresheafObjIso M V) ≪≫ e V)
    (fun i ↦ by
      simpa only [φ, restrictPushforwardPresheafNatTrans_app, Iso.trans_hom, Functor.mapIso_hom]
        using φ.naturality i)

/-- The assembled isomorphism evaluates to the given chart isomorphism after identification
of the source chart. -/
@[simp]
theorem restrictPushforwardPresheafNatIso_hom_app {C : Type*} [Category* C]
    (M : X.Modules) (F : X.Modules ⥤ C) (Q : X.Opensᵒᵖ ⥤ C)
    (e : ∀ V : X.Opensᵒᵖ, F.obj (V.unop.restrictPushforward.obj M) ≅ Q.obj V)
    (he) (V : X.Opensᵒᵖ) :
    (restrictPushforwardPresheafNatIso M F Q e he).hom.app V =
      F.map (restrictPushforwardPresheafObjIso M V).hom ≫ (e V).hom := by
  unfold restrictPushforwardPresheafNatIso
  rfl

/-- The inverse chart isomorphism is followed by the inverse identification of the source chart. -/
@[simp]
theorem restrictPushforwardPresheafNatIso_inv_app {C : Type*} [Category* C]
    (M : X.Modules) (F : X.Modules ⥤ C) (Q : X.Opensᵒᵖ ⥤ C)
    (e : ∀ V : X.Opensᵒᵖ, F.obj (V.unop.restrictPushforward.obj M) ≅ Q.obj V)
    (he) (V : X.Opensᵒᵖ) :
    (restrictPushforwardPresheafNatIso M F Q e he).inv.app V =
      (e V).inv ≫ F.map (restrictPushforwardPresheafObjIso M V).inv := by
  unfold restrictPushforwardPresheafNatIso
  rfl

end NestedOpens

end AlgebraicGeometry.Scheme.Modules
