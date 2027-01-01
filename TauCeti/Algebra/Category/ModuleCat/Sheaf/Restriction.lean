/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import TauCeti.CategoryTheory.Sites.CoverLifting

/-!
# Restriction and sheafification for sheaves of modules

For a continuous and cocontinuous functor between sites, this file identifies pushforward of the
sheafification of a presheaf of modules with sheafification after pushforward. Restriction to a
slice site is the special case given by `Over.forget X`.

Pushforward of sheaves of modules is additive, as is its specialization to restriction to a slice
site.

The comparison is obtained from the unit of Mathlib's sheafification adjunction. Its underlying
morphism of presheaves of abelian groups is the sheafification map whiskered by the functor between
sites. By `GrothendieckTopology.W.whiskerLeft_op`, cocontinuity ensures that sheafification
still inverts this map after whiskering. Mathlib's localization result
`PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms` transfers this
conclusion to presheaves of modules.

The iterated-slice comparison `Sheaf.iteratedSliceEquivalence` identifies two successive
restrictions with restriction to the underlying object; its unit-sheaf and restricted-object
isomorphisms make that identification usable for transporting local bases. The construction is
adapted from
[Brian Nugent's implementation](https://github.com/leanprover-community/mathlib4/blob/d58ff62e7a9df910516798545083fcd91b20dda6/Mathlib/Algebra/Category/ModuleCat/Sheaf/Generators.lean).

## Main declarations

* `SheafOfModules.isIso_sheafification_map_pushforward_map_sheafificationAdjunction_unit_app`
  shows that sheafification inverts the pushforward of the unit along a cocontinuous functor
  for arbitrary coefficients;
* `SheafOfModules.pushforwardSheafificationIso` is the sheafification-pushforward comparison for
  a continuous and cocontinuous functor, natural in the presheaf as
  `SheafOfModules.pushforwardSheafificationNatIso`;
* `SheafOfModules.pushforwardSheafificationIso_inv_comp_map_counit` and
  `SheafOfModules.sheafification_map_pushforward_map_comp_counit` describe the comparison through
  the counits of the sheafification adjunctions;
* `SheafOfModules.overSheafificationIso` is its specialization to a slice site;
* `CategoryTheory.Sheaf.overMapIteratedSliceIso` compares restriction along a map with
  restriction through the iterated slice.
* `Sheaf.iteratedSliceEquivalence` identifies restriction to an iterated slice
  with restriction to the underlying object, with
  `Sheaf.iteratedSliceEquivalenceUnitSheafIso` and
  `Sheaf.iteratedSliceEquivalenceInverseObjIso` as the two comparisons it
  provides on unit sheaves and on restrictions of a sheaf of modules;
* `SheafOfModules.pushforward`, `SheafOfModules.overFunctor` and `SheafOfModules.overMap`
  are additive.

These restriction compatibilities are what is needed to compare local trivializations of sheaves
of modules on refinements of a cover.
-/

public section

open CategoryTheory Category Opposite

namespace TauCeti

universe u v v₁ v₂ u₁ u₂

noncomputable section

namespace SheafOfModules

open _root_.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

variable (R : Sheaf J RingCat.{u}) in
/-- Restriction along `Over.iteratedSliceEquiv Y`, as an equivalence between sheaves of modules on
the slice over `Y.left` and sheaves of modules on the iterated slice over `Y`. -/
noncomputable def _root_.Sheaf.iteratedSliceEquivalence {Z : C} (Y : Over Z) :
    SheafOfModules.{v} (R.over Y.left) ≌ SheafOfModules.{v} ((R.over Z).over Y) :=
  pushforwardPushforwardEquivalence (Over.iteratedSliceEquiv Y)
    (S := (R.over Z).over Y) (R := R.over Y.left) (𝟙 _) (𝟙 _)
    (by ext : 3; exact R.obj.map_id _) (by ext : 3; exact R.obj.map_id _)

/-- The forward direction of `iteratedSliceEquivalence` is restriction along
`(Over.iteratedSliceEquiv Y).functor`. -/
@[simp]
theorem _root_.Sheaf.iteratedSliceEquivalence_functor
    (R : Sheaf J RingCat.{u}) {Z : C} (Y : Over Z) :
    (Sheaf.iteratedSliceEquivalence R Y).functor =
      _root_.SheafOfModules.pushforward.{v} (F := (Over.iteratedSliceEquiv Y).functor) (𝟙 _) :=
  (rfl)

/-- The backward direction of `iteratedSliceEquivalence` is restriction along
`(Over.iteratedSliceEquiv Y).inverse`. -/
@[simp]
theorem _root_.Sheaf.iteratedSliceEquivalence_inverse
    (R : Sheaf J RingCat.{u}) {Z : C} (Y : Over Z) :
    (Sheaf.iteratedSliceEquivalence R Y).inverse =
      _root_.SheafOfModules.pushforward.{v} (F := (Over.iteratedSliceEquiv Y).inverse) (𝟙 _) :=
  (rfl)

section OverMap

variable (R : Sheaf J RingCat.{u}) {X Y : C} (i : X ⟶ Y)

/-- Restriction to the iterated slice followed by transport back to the slice over
`X` agrees with restriction along `i`. -/
noncomputable def _root_.CategoryTheory.Sheaf.overMapIteratedSliceIso :
    _root_.SheafOfModules.pushforward.{v} (F := Over.forget (Over.mk i))
      (𝟙 ((R.over Y).over (Over.mk i))) ⋙
      (Sheaf.iteratedSliceEquivalence R (Over.mk i)).inverse ≅ overMap R i := by
  rw [Sheaf.iteratedSliceEquivalence_inverse]
  -- By Over.iteratedSliceBackward_forget the composite site functor is definitionally
  -- Over.map i. Both coefficient maps are the identity on sections.
  exact pushforwardComp (F := (Over.iteratedSliceEquiv (Over.mk i)).inverse)
    (G := Over.forget (Over.mk i)) (S := R.over (Over.mk i).left)
    (R := (R.over Y).over (Over.mk i)) (R' := R.over Y) (𝟙 _) (𝟙 _) ≪≫
    pushforwardCongr (F := Over.map i) (ψ := (Sheaf.pushforwardOverMapIso R i).inv)
      (by
        ext : 3
        rename_i x
        exact Category.id_comp (𝟙 (R.obj.obj (Opposite.op x.unop.left))))

-- As for pushforwardComp, the component types simplify before these equations can apply.
/-- The comparison identifies sections by transport along the inverse functor equality. -/
lemma _root_.CategoryTheory.Sheaf.overMapIteratedSliceIso_hom_app_val_app
    (M : SheafOfModules.{v} (R.over Y)) (U x) :
    ((R.overMapIteratedSliceIso i).hom.app M).val.app U x =
      cast (by rw [Sheaf.iteratedSliceEquivalence_inverse R (Over.mk i)]; rfl) x :=
  (rfl)

/-- The inverse comparison identifies sections by transport along the inverse functor equality. -/
lemma _root_.CategoryTheory.Sheaf.overMapIteratedSliceIso_inv_app_val_app
    (M : SheafOfModules.{v} (R.over Y)) (U x) :
    ((R.overMapIteratedSliceIso i).inv.app M).val.app U x =
      cast (by rw [Sheaf.iteratedSliceEquivalence_inverse R (Over.mk i)]; rfl) x :=
  (rfl)

end OverMap

/-- The comparison of *unit sheaves* (each structure sheaf as a module over itself) used when
transporting generating sections off an iterated slice: the unit sheaf on the slice over `Y.left`
and the restriction along `(Sheaf.iteratedSliceEquivalence R Y).inverse` of the unit sheaf on the
iterated slice over `Y` are definitionally equal. -/
noncomputable def _root_.Sheaf.iteratedSliceEquivalenceUnitSheafIso
    (R : Sheaf J RingCat.{u}) {Z : C}
    (Y : Over Z) :
    _root_.SheafOfModules.unit (R.over Y.left) ≅
      (Sheaf.iteratedSliceEquivalence R Y).inverse.obj
        (_root_.SheafOfModules.unit ((R.over Z).over Y)) :=
  eqToIso (show _root_.SheafOfModules.unit (R.over Y.left) =
    (Sheaf.iteratedSliceEquivalence R Y).inverse.obj
      (_root_.SheafOfModules.unit ((R.over Z).over Y)) by
    rw [Sheaf.iteratedSliceEquivalence_inverse R Y]
    rfl)

/-- The unit-sheaf comparison is the identity. -/
@[simp]
theorem _root_.Sheaf.iteratedSliceEquivalenceUnitSheafIso_hom
    (R : Sheaf J RingCat.{u}) {Z : C} (Y : Over Z) :
    (Sheaf.iteratedSliceEquivalenceUnitSheafIso R Y).hom =
      eqToHom (by rw [Sheaf.iteratedSliceEquivalence_inverse R Y]; rfl) :=
  (rfl)

/-- The inverse of the unit-sheaf comparison is the reverse equality morphism. -/
@[simp]
theorem _root_.Sheaf.iteratedSliceEquivalenceUnitSheafIso_inv
    (R : Sheaf J RingCat.{u}) {Z : C} (Y : Over Z) :
    (Sheaf.iteratedSliceEquivalenceUnitSheafIso R Y).inv =
      eqToHom (by rw [Sheaf.iteratedSliceEquivalence_inverse R Y]; rfl) :=
  (rfl)

/-- The inverse of the unit isomorphism of `Sheaf.iteratedSliceEquivalence` at `M.over Y.left`,
composed with the equality isomorphism that identifies
`(Sheaf.iteratedSliceEquivalence R Y).functor.obj (M.over Y.left)` with
`(M.over Z).over Y`. -/
noncomputable def _root_.Sheaf.iteratedSliceEquivalenceInverseObjIso
    (R : Sheaf J RingCat.{u}) {Z : C}
    (Y : Over Z) (M : SheafOfModules.{v} R) :
    (Sheaf.iteratedSliceEquivalence R Y).inverse.obj ((M.over Z).over Y) ≅ M.over Y.left :=
  -- Both objects restrict `M` along `Over.forget` twice; the equality is made explicit here
  -- because the equivalence is opaque outside its characteristic equations.
  (Sheaf.iteratedSliceEquivalence R Y).inverse.mapIso
      (eqToIso (show (M.over Z).over Y =
        (Sheaf.iteratedSliceEquivalence R Y).functor.obj (M.over Y.left) by
          rw [Sheaf.iteratedSliceEquivalence_functor R Y]
          rfl)) ≪≫
    (Sheaf.iteratedSliceEquivalence R Y).unitIso.symm.app (M.over Y.left)

/-- `Sheaf.iteratedSliceEquivalenceInverseObjIso` is the inverse unit isomorphism composed with the
equality isomorphism supplied by `Sheaf.iteratedSliceEquivalence_functor`. -/
theorem _root_.Sheaf.iteratedSliceEquivalenceInverseObjIso_def
    (R : Sheaf J RingCat.{u}) {Z : C} (Y : Over Z)
    (M : SheafOfModules.{v} R) :
    Sheaf.iteratedSliceEquivalenceInverseObjIso R Y M =
      (Sheaf.iteratedSliceEquivalence R Y).inverse.mapIso
          (eqToIso (show (M.over Z).over Y =
            (Sheaf.iteratedSliceEquivalence R Y).functor.obj (M.over Y.left) by
              rw [Sheaf.iteratedSliceEquivalence_functor R Y]
              rfl)) ≪≫
        (Sheaf.iteratedSliceEquivalence R Y).unitIso.symm.app (M.over Y.left) :=
  (rfl)

section Additive

variable {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- The pushforward of sheaves of modules is additive. -/
instance : (_root_.SheafOfModules.pushforward.{v} φ).Additive where
  map_add := rfl

/-- Restriction to a slice site is additive. -/
instance (R : Sheaf J RingCat.{u}) (X : C) :
    (_root_.SheafOfModules.overFunctor.{v} R X).Additive :=
  inferInstanceAs (_root_.SheafOfModules.pushforward _).Additive

/-- Restriction along a map of site objects is additive. -/
instance (R : Sheaf J RingCat.{u}) {X Y : C} (f : X ⟶ Y) :
    (_root_.SheafOfModules.overMap.{v} R f).Additive :=
  inferInstanceAs (_root_.SheafOfModules.pushforward.{v} (F := Over.map f)
    (Sheaf.pushforwardOverMapIso R f).inv).Additive

end Additive

section General

variable {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
variable (F : C ⥤ D) [F.IsContinuous J K]
variable (R : Sheaf K RingCat.{u})

private abbrev pushedRing : Sheaf J RingCat.{u} :=
  (F.sheafPushforwardContinuous RingCat.{u} J K).obj R

/-- The underlying presheaf of the continuous pushforward is precomposition by the functor
between sites. -/
abbrev pushforwardRingIso : F.op ⋙ R.obj ≅
    ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj :=
  Iso.refl _

private abbrev presheafPushforward :
    PresheafOfModules.{v} R.obj ⥤
      PresheafOfModules.{v} (pushedRing (J := J) (K := K) F R).obj :=
  PresheafOfModules.pushforward (F := F)
    (pushforwardRingIso (J := J) (K := K) F R).inv

private abbrev sheafPushforward :
    SheafOfModules.{v} R ⥤
      SheafOfModules.{v} (pushedRing (J := J) (K := K) F R) :=
  SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)

variable [HasWeakSheafify K AddCommGrpCat.{v}] [K.WEqualsLocallyBijective AddCommGrpCat.{v}]

section Coefficients

variable {F R} {A : Cᵒᵖ ⥤ RingCat.{u}} (α : A ⟶ F.op ⋙ R.obj)

omit [F.IsContinuous J K] in
/-- On additive presheaves, pushforward of the sheafification unit is whiskering of
the additive sheafification map by the functor between sites. -/
theorem toPresheaf_map_pushforward_map_sheafificationAdjunction_unit_app
    (P : PresheafOfModules.{v} R.obj) :
    (PresheafOfModules.toPresheaf _).map ((PresheafOfModules.pushforward α).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P)) =
      Functor.whiskerLeft F.op (CategoryTheory.toSheafify K P.presheaf) :=
  -- Forgetting the module structure removes restriction of scalars along α.
  -- The remaining pushforward is precomposition by F.op.
  congrArg (Functor.whiskerLeft F.op)
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (𝟙 R.obj) P)

variable [F.IsCocontinuous J K] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasWeakSheafify J AddCommGrpCat.{v}]

omit [F.IsContinuous J K] in
/-- For a cocontinuous functor and arbitrary coefficients, sheafification inverts the
pushforward of the sheafification unit. -/
instance isIso_sheafification_map_pushforward_map_sheafificationAdjunction_unit_app
    {S : Sheaf J RingCat.{u}}
    (α : S.obj ⟶ F.op ⋙ R.obj) (P : PresheafOfModules.{v} R.obj) :
    IsIso ((PresheafOfModules.sheafification (𝟙 S.obj)).map
      ((PresheafOfModules.pushforward α).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P))) := by
  -- Express inversion by sheafification as membership in the inverse image of isomorphisms.
  change ((MorphismProperty.isomorphisms _).inverseImage
    (PresheafOfModules.sheafification (𝟙 S.obj))) ((PresheafOfModules.pushforward α).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P))
  rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms,
    MorphismProperty.inverseImage_iff,
    toPresheaf_map_pushforward_map_sheafificationAdjunction_unit_app]
  exact (K.W_toSheafify P.presheaf).whiskerLeft_op F J

end Coefficients

/-- The pushforward of a sheafification unit, as a map of presheaves of modules. This is the
canonical comparison whose sheafification is inverted by `pushforwardSheafificationIso`. -/
def pushforwardToSheafify (P : PresheafOfModules.{v} R.obj) :
    (PresheafOfModules.pushforward (F := F)
        (pushforwardRingIso (J := J) (K := K) F R).inv).obj P ⟶
      ((SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).obj
        ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj P)).val :=
  (presheafPushforward F R).map
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P)

/-- The comparison before sheafification is the image of the unit under the presheaf
pushforward with coefficients identified by `pushforwardRingIso`. -/
theorem pushforwardToSheafify_def (P : PresheafOfModules.{v} R.obj) :
    pushforwardToSheafify (J := J) (K := K) F R P =
      (PresheafOfModules.pushforward (F := F)
        (pushforwardRingIso (J := J) (K := K) F R).inv).map
          ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P) :=
  (rfl)

/-- The comparison from pushforward to the underlying presheaf of the pushed-forward
sheafification is natural in the presheaf. -/
@[reassoc]
theorem pushforwardToSheafify_naturality {P Q : PresheafOfModules.{v} R.obj} (f : P ⟶ Q) :
    (PresheafOfModules.pushforward (F := F)
        (pushforwardRingIso (J := J) (K := K) F R).inv).map f ≫
        pushforwardToSheafify (J := J) (K := K) F R Q =
      pushforwardToSheafify (J := J) (K := K) F R P ≫
        ((SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).map
          ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map f)).val := by
  let a := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let G := PresheafOfModules.pushforward.{v} (F := F)
    (pushforwardRingIso (J := J) (K := K) F R).inv
  -- In `pushforwardToSheafify_def` the target is bundled as the underlying presheaf
  -- of a sheaf pushforward. By `SheafOfModules.pushforward_map_val`, its maps are given
  -- by G since the identity coefficient map is the inverse of `pushforwardRingIso`.
  -- Use the unit's targets throughout the square so `map_comp` matches. The extra
  -- restriction of scalars along the identity in the right adjoint leaves maps unchanged.
  change G.map f ≫ G.map (a.unit.app Q) =
    G.map (a.unit.app P) ≫ G.map ((SheafOfModules.forget R ⋙
      PresheafOfModules.restrictScalars (𝟙 R.obj)).map
        ((PresheafOfModules.sheafification (𝟙 R.obj)).map f))
  rw [← G.map_comp, ← a.unit_naturality f, G.map_comp]

/-- On underlying presheaves of abelian groups, `pushforwardToSheafify` is the canonical
sheafification map whiskered by the functor between sites. -/
theorem toPresheaf_map_pushforwardToSheafify
    (P : PresheafOfModules.{v} R.obj) :
    (PresheafOfModules.toPresheaf _).map
        (pushforwardToSheafify (J := J) (K := K) F R P) =
      Functor.whiskerLeft F.op (CategoryTheory.toSheafify K P.presheaf) := by
  rw [pushforwardToSheafify_def]
  exact toPresheaf_map_pushforward_map_sheafificationAdjunction_unit_app
    (R := R) (pushforwardRingIso F R).inv P

variable [F.IsCocontinuous J K] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasWeakSheafify J AddCommGrpCat.{v}]

/-- For each presheaf of modules, pushforward along a continuous and cocontinuous functor of its
sheafification is isomorphic to sheafification after pushforward. -/
def pushforwardSheafificationIso (P : PresheafOfModules.{v} R.obj) :
    (SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).obj
        ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj P) ≅
      (PresheafOfModules.sheafification
        (R := (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj)).obj
          ((PresheafOfModules.pushforward (F := F)
            (pushforwardRingIso (J := J) (K := K) F R).inv).obj P) :=
  have : IsIso ((PresheafOfModules.sheafification
      (𝟙 (pushedRing (J := J) (K := K) F R).obj)).map
        (pushforwardToSheafify (J := J) (K := K) F R P)) := by
    rw [pushforwardToSheafify_def]
    exact isIso_sheafification_map_pushforward_map_sheafificationAdjunction_unit_app
      (S := pushedRing F R) (R := R) (pushforwardRingIso F R).inv P
  (sheafificationIso (pushedRing (J := J) (K := K) F R)
      ((sheafPushforward (J := J) (K := K) F R).obj
        ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj P))).symm ≪≫
    (asIso ((PresheafOfModules.sheafification
      (R := pushedRing (J := J) (K := K) F R)
      (𝟙 (pushedRing (J := J) (K := K) F R).obj)).map
        (pushforwardToSheafify (J := J) (K := K) F R P))).symm

/-- The inverse of `pushforwardSheafificationIso` is the canonical comparison obtained from the
sheafification unit and counit. -/
@[simp]
theorem pushforwardSheafificationIso_inv (P : PresheafOfModules.{v} R.obj) :
    (pushforwardSheafificationIso F R P).inv =
      (PresheafOfModules.sheafification
        (R := (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj)).map
          (pushforwardToSheafify (J := J) (K := K) F R P) ≫
        (sheafificationIso ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
          ((SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).obj
            ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj P))).hom := by
  simp only [pushforwardSheafificationIso, Iso.trans_inv, Iso.symm_inv, asIso_hom]

/-- The inverse sheafification--pushforward comparison is natural in the presheaf. -/
@[reassoc]
theorem pushforwardSheafificationIso_inv_naturality
    {P Q : PresheafOfModules.{v} R.obj} (f : P ⟶ Q) :
    (PresheafOfModules.sheafification
          (R := (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
          (𝟙 ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj)).map
            ((PresheafOfModules.pushforward (F := F)
              (pushforwardRingIso (J := J) (K := K) F R).inv).map f) ≫
        (pushforwardSheafificationIso F R Q).inv =
      (pushforwardSheafificationIso F R P).inv ≫
        (SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).map
          ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map f) := by
  rw [pushforwardSheafificationIso_inv, pushforwardSheafificationIso_inv]
  rw [← Category.assoc, ← Functor.map_comp]
  rw [pushforwardToSheafify_naturality]
  simp only [Functor.map_comp]
  rw [Category.assoc, sheafificationIso_hom_naturality]
  rw [Category.assoc]

/-- `pushforwardSheafificationIso`, as a natural isomorphism of functors on presheaves of
modules: pushforward after sheafification is sheafification after pushforward. -/
def pushforwardSheafificationNatIso :
    PresheafOfModules.sheafification (R := R) (𝟙 R.obj) ⋙
        SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _) ≅
      PresheafOfModules.pushforward (F := F) (pushforwardRingIso (J := J) (K := K) F R).inv ⋙
        PresheafOfModules.sheafification
          (R := (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
          (𝟙 ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj) :=
  (NatIso.ofComponents (fun P ↦ (pushforwardSheafificationIso F R P).symm)
    (fun f ↦ pushforwardSheafificationIso_inv_naturality F R f)).symm

/-- The components of `pushforwardSheafificationNatIso` are `pushforwardSheafificationIso`. -/
@[simp]
theorem pushforwardSheafificationNatIso_hom_app (P : PresheafOfModules.{v} R.obj) :
    (pushforwardSheafificationNatIso (J := J) (K := K) F R).hom.app P =
      (pushforwardSheafificationIso F R P).hom :=
  (rfl)

/-- The inverse components of `pushforwardSheafificationNatIso` are the inverses of
`pushforwardSheafificationIso`. -/
@[simp]
theorem pushforwardSheafificationNatIso_inv_app (P : PresheafOfModules.{v} R.obj) :
    (pushforwardSheafificationNatIso (J := J) (K := K) F R).inv.app P =
      (pushforwardSheafificationIso F R P).inv :=
  (rfl)

/-- On the underlying presheaf of a sheaf of modules `M`, the inverse sheafification--pushforward
comparison followed by the pushforward of the counit of the sheafification adjunction at `M` is
the counit at the pushforward of `M`. -/
@[reassoc]
theorem pushforwardSheafificationIso_inv_comp_map_counit (M : SheafOfModules.{v} R) :
    (pushforwardSheafificationIso F R
        ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M)).inv ≫
        (SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).map
          ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app M) =
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj)).counit.app
        ((SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).obj M) := by
  -- The counits are the forward maps of `sheafificationIso`, in terms of which naturality of the
  -- counit is stated on underlying presheaves.
  have key : (pushforwardSheafificationIso F R M.val).inv ≫
        (SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).map
          (sheafificationIso R M).hom =
      (sheafificationIso _
        ((SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).obj M)).hom := by
    rw [pushforwardSheafificationIso_inv, Category.assoc, ← sheafificationIso_hom_naturality,
      ← Category.assoc, ← Functor.map_comp]
    -- By the triangle identity, the pushforward of the sheafification unit at `M.val` followed
    -- by the underlying map of the counit at `M` is the identity.
    have h : pushforwardToSheafify (J := J) (K := K) F R M.val ≫
        ((SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).map
          (sheafificationIso R M).hom).val =
          𝟙 ((SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).obj M).val := by
      rw [pushforwardToSheafify, SheafOfModules.pushforward_map_val, sheafificationIso_hom]
      exact ((presheafPushforward F R).map_comp _ _).symm.trans
        ((congrArg _ ((PresheafOfModules.sheafificationAdjunction
          (𝟙 R.obj)).right_triangle_components M)).trans (CategoryTheory.Functor.map_id _ _))
    have h' : (PresheafOfModules.sheafification
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj)).map
        (pushforwardToSheafify (J := J) (K := K) F R M.val ≫
          ((SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).map
            (sheafificationIso R M).hom).val) = 𝟙 _ := by
      rw [h]
      exact CategoryTheory.Functor.map_id _ _
    rw [h']
    exact Category.id_comp _
  rw [sheafificationIso_hom, sheafificationIso_hom] at key
  exact key

/-- The sheafification of the pushforward of a morphism `f : P ⟶ M` from a presheaf of modules
into (the underlying presheaf of) a sheaf of modules, followed by the counit for the pushforward
of `M`, is the inverse sheafification--pushforward comparison followed by the pushforward of the
adjoint morphism `P^# ⟶ M`. -/
theorem sheafification_map_pushforward_map_comp_counit
    {P : PresheafOfModules.{v} R.obj} {M : SheafOfModules.{v} R}
    (f : P ⟶ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M) :
    (PresheafOfModules.sheafification
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj)).map
        ((PresheafOfModules.pushforward (F := F)
          (pushforwardRingIso (J := J) (K := K) F R).inv).map f) ≫
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj)).counit.app
        ((SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).obj M) =
    (pushforwardSheafificationIso F R P).inv ≫
      (SheafOfModules.pushforward (J := J) (K := K) (F := F) (𝟙 _)).map
        (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv P M).symm f) := by
  rw [Adjunction.homEquiv_counit, Functor.map_comp, ← Category.assoc,
    ← pushforwardSheafificationIso_inv_naturality, Category.assoc,
    pushforwardSheafificationIso_inv_comp_map_counit]

end General

section Slice

variable [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- For each presheaf of modules and object of the site, restriction of its sheafification is
isomorphic to the sheafification of its restriction. -/
def overSheafificationIso (R : Sheaf J RingCat.{u})
    (P : PresheafOfModules.{v} R.obj) (X : C)
    [HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}] :
    ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj P).over X ≅
      (PresheafOfModules.sheafification (R := R.over X) (𝟙 (R.over X).obj)).obj
        ((PresheafOfModules.pushforward (F := Over.forget X)
          (pushforwardRingIso (J := J.over X) (K := J) (Over.forget X) R).inv).obj P) :=
  pushforwardSheafificationIso (J := J.over X) (K := J) (Over.forget X) R P

/-- The inverse of `overSheafificationIso` is the canonical comparison obtained from the
sheafification unit and counit, as in `pushforwardSheafificationIso_inv`. -/
@[simp]
theorem overSheafificationIso_inv (R : Sheaf J RingCat.{u})
    (P : PresheafOfModules.{v} R.obj) (X : C)
    [HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}] :
    (overSheafificationIso R P X).inv =
      (PresheafOfModules.sheafification (R := R.over X) (𝟙 (R.over X).obj)).map
          (pushforwardToSheafify (J := J.over X) (K := J) (Over.forget X) R P) ≫
        (sheafificationIso (R.over X)
          (((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj P).over X)).hom :=
  pushforwardSheafificationIso_inv (J := J.over X) (K := J) (Over.forget X) R P

/-- The inverse restriction--sheafification comparison is natural in the presheaf. -/
@[reassoc]
theorem overSheafificationIso_inv_naturality (R : Sheaf J RingCat.{u})
    {P Q : PresheafOfModules.{v} R.obj} (f : P ⟶ Q) (X : C)
    [HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}] :
    (PresheafOfModules.sheafification (R := R.over X) (𝟙 (R.over X).obj)).map
          ((PresheafOfModules.pushforward (F := Over.forget X)
            (pushforwardRingIso (J := J.over X) (K := J) (Over.forget X) R).inv).map f) ≫
        (overSheafificationIso R Q X).inv =
      (overSheafificationIso R P X).inv ≫
        (_root_.SheafOfModules.overFunctor R X).map
          ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map f) :=
  pushforwardSheafificationIso_inv_naturality
    (J := J.over X) (K := J) (Over.forget X) R f

/-- Restriction after sheafification is naturally isomorphic to sheafification after restriction
of presheaves. -/
def overSheafificationNatIso (R : Sheaf J RingCat.{u}) (X : C)
    [HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}] :
    PresheafOfModules.sheafification (R := R) (𝟙 R.obj) ⋙
        _root_.SheafOfModules.overFunctor R X ≅
      PresheafOfModules.pushforward (F := Over.forget X)
          (pushforwardRingIso (J := J.over X) (K := J) (Over.forget X) R).inv ⋙
        PresheafOfModules.sheafification (R := R.over X) (𝟙 (R.over X).obj) := by
  symm
  apply NatIso.ofComponents
  case app => exact fun P ↦ (overSheafificationIso R P X).symm
  case naturality => exact fun f ↦ overSheafificationIso_inv_naturality R f X

/-- The forward component of `overSheafificationNatIso` is the generic
pushforward--sheafification comparison. -/
@[simp]
theorem overSheafificationNatIso_hom_app (R : Sheaf J RingCat.{u}) (X : C)
    [HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (P : PresheafOfModules.{v} R.obj) :
    (overSheafificationNatIso R X).hom.app P =
      (pushforwardSheafificationIso (J := J.over X) (K := J) (Over.forget X) R P).hom :=
  (rfl)

/-- The inverse component of `overSheafificationNatIso` is the inverse generic
pushforward--sheafification comparison. -/
@[simp]
theorem overSheafificationNatIso_inv_app (R : Sheaf J RingCat.{u}) (X : C)
    [HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (P : PresheafOfModules.{v} R.obj) :
    (overSheafificationNatIso R X).inv.app P =
      (pushforwardSheafificationIso (J := J.over X) (K := J) (Over.forget X) R P).inv :=
  (rfl)

end Slice

end SheafOfModules

end

end TauCeti
