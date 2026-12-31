/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.CategoryTheory.CommSq

/-!
# Rigidified line bundles

Let `s : T ⟶ Y` be a morphism of schemes. A line bundle on `Y` *rigidified along `s`* is a line
bundle `L` on `Y` together with a trivialization `s^* L ≅ 𝒪_T` of its pullback along `s`. Two
rigidified line bundles represent the same class exactly when `Nonempty (RigidifiedIso P Q)`,
where `RigidifiedIso P Q` consists of line bundle isomorphisms that preserve the trivialization.

Rigidified line bundles pull back along commutative squares
```
T' --s'--> Y'
|          |
g          h
v          v
T  --s-->  Y
```
by pulling the line bundle back along `h` and the trivialization back along `g`. On isomorphism
classes this pullback is compatible with identity squares and with stacking squares. Taking for
`s` the base changes of a section of a morphism `X ⟶ S` to the schemes over `S`, the classes
therefore form a functor of the scheme over `S`: the rigidified Picard functor
(`TauCeti.AlgebraicGeometry.rigidifiedPicardFunctor`).

Unlike isomorphism classes of line bundles, isomorphism classes of rigidified line bundles remember
the trivialization up to the automorphisms of `L`; an automorphism of `L` given by a unit `u` of
`Γ(Y, 𝒪_Y)` rescales the trivialization by the pullback of `u` along `s`.

## Main declarations

* `TauCeti.AlgebraicGeometry.RigidifiedLineBundle s`: line bundles on `Y` rigidified along `s`;
* `RigidifiedLineBundle.trivial`: the canonically rigidified structure sheaf;
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullback`: pullback along a commutative square;
* `RigidifiedLineBundle.restrict`: a line bundle rigidified along `s` is rigidified along `g ≫ s`,
  functorially in `g` (`RigidifiedLineBundle.restrict_id`,
  `RigidifiedLineBundle.restrict_restrict`);
* `RigidifiedLineBundle.rigidificationIso`: the trivialization as an isomorphism of line
  bundles;
* `TauCeti.AlgebraicGeometry.RigidifiedIso`: rigidification-preserving isomorphisms, with
  pullback along a commutative square given by `RigidifiedIso.pullback`;
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass s`: isomorphism classes of rigidified line
  bundles, with `RigidifiedLineBundleClass.mk_eq_mk_iff` characterizing equality of classes;
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.pullback`, with the functoriality
  statements `RigidifiedLineBundleClass.pullback_id`, `RigidifiedLineBundleClass.pullback_comp`,
  and `RigidifiedLineBundleClass.pullback_trivial`;
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.toLineBundleClass`: forgetting the
  trivialization, compatibly with pullback (`toLineBundleClass_pullback`).

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.1 (rigidified line bundles).
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

noncomputable section

variable {T Y : Scheme.{u}}

/-- A line bundle on `Y` rigidified along a morphism `s : T ⟶ Y`: a line bundle `L` on `Y`
together with a trivialization `s^* L ≅ 𝒪_T` of its pullback along `s`. -/
structure RigidifiedLineBundle (s : T ⟶ Y) where
  /-- The underlying line bundle on `Y`. -/
  lineBundle : InvertibleSheaf Y
  /-- The trivialization of the pullback of the line bundle along `s`. -/
  rigidification : (Scheme.Modules.pullback s).obj lineBundle.obj ≅ 𝟙_ T.Modules

/-- An isomorphism of line bundles that preserves the trivializations along `s`. -/
@[ext]
structure RigidifiedIso {T Y : Scheme.{u}} {s : T ⟶ Y}
    (P Q : RigidifiedLineBundle s) where
  /-- The underlying isomorphism of line bundles. -/
  iso : P.lineBundle.obj ≅ Q.lineBundle.obj
  /-- The pullback of the isomorphism identifies the two rigidifications. -/
  comm : (Scheme.Modules.pullback s).map iso.hom ≫ Q.rigidification.hom = P.rigidification.hom

namespace RigidifiedIso

variable {T Y : Scheme.{u}} {s : T ⟶ Y} {P Q R : RigidifiedLineBundle s}

attribute [reassoc (attr := simp), simp] comm

/-- The identity isomorphism preserves the rigidification. -/
def refl (P : RigidifiedLineBundle s) : RigidifiedIso P P :=
  ⟨Iso.refl _, by simp⟩

@[simp]
lemma refl_iso (P : RigidifiedLineBundle s) : (refl P).iso = Iso.refl _ :=
  (rfl)

/-- The composite of two isomorphisms preserving the rigidifications. -/
def trans (e : RigidifiedIso P Q) (e' : RigidifiedIso Q R) : RigidifiedIso P R :=
  ⟨e.iso ≪≫ e'.iso, by simp⟩

@[simp]
lemma trans_iso (e : RigidifiedIso P Q) (e' : RigidifiedIso Q R) :
    (e.trans e').iso = e.iso ≪≫ e'.iso :=
  (rfl)

/-- The inverse of an isomorphism preserving the rigidification. -/
def symm (e : RigidifiedIso P Q) : RigidifiedIso Q P := by
  refine ⟨e.iso.symm, ?_⟩
  rw [Iso.symm_hom, ← e.comm, ← Functor.map_comp_assoc, e.iso.inv_hom_id]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]

@[simp]
lemma symm_iso (e : RigidifiedIso P Q) : e.symm.iso = e.iso.symm :=
  (rfl)

/-- The inverse of the identity is the identity. -/
@[simp]
lemma refl_symm : (refl P).symm = refl P :=
  RigidifiedIso.ext (Iso.refl_symm _)

/-- The inverse of a composite is the composite of the inverses, in the opposite order. -/
@[simp]
lemma trans_symm (e : RigidifiedIso P Q) (e' : RigidifiedIso Q R) :
    (e.trans e').symm = e'.symm.trans e.symm :=
  RigidifiedIso.ext (Iso.trans_symm _ _)

/-- Inverting twice gives back the isomorphism. -/
@[simp]
lemma symm_symm (e : RigidifiedIso P Q) : e.symm.symm = e :=
  RigidifiedIso.ext (Iso.symm_symm_eq _)

/-- The identity is a left unit for composition. -/
@[simp]
lemma refl_trans (e : RigidifiedIso P Q) : (refl P).trans e = e :=
  RigidifiedIso.ext (Iso.refl_trans _)

/-- The identity is a right unit for composition. -/
@[simp]
lemma trans_refl (e : RigidifiedIso P Q) : e.trans (refl Q) = e :=
  RigidifiedIso.ext (Iso.trans_refl _)

/-- Composition of rigidification-preserving isomorphisms is associative. -/
lemma trans_assoc {P' : RigidifiedLineBundle s} (e : RigidifiedIso P Q) (e' : RigidifiedIso Q R)
    (e'' : RigidifiedIso R P') : (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  RigidifiedIso.ext (Iso.trans_assoc _ _ _)

/-- An isomorphism followed by its inverse is the identity. -/
@[simp]
lemma self_trans_symm (e : RigidifiedIso P Q) : e.trans e.symm = refl P :=
  RigidifiedIso.ext e.iso.self_symm_id

/-- The inverse of an isomorphism followed by the isomorphism is the identity. -/
@[simp]
lemma symm_trans_self (e : RigidifiedIso P Q) : e.symm.trans e = refl Q :=
  RigidifiedIso.ext e.iso.symm_self_id

end RigidifiedIso

namespace RigidifiedLineBundle

variable {s : T ⟶ Y}

/-- The structure sheaf, with its canonical rigidification along `s`. -/
-- The underlying sheaf must reduce to the unit for pullback coherence isomorphisms.
@[expose]
def trivial (s : T ⟶ Y) : RigidifiedLineBundle s where
  lineBundle := ⟨SheafOfModules.unit Y.ringCatSheaf, inferInstance⟩
  rigidification := Scheme.Modules.pullbackObjUnitIso s

/-- The underlying sheaf of the canonical rigidified line bundle is the structure sheaf. -/
@[simp]
lemma trivial_lineBundle_obj (s : T ⟶ Y) :
    (trivial s).lineBundle.obj = 𝟙_ Y.Modules := rfl

/-- The rigidification of the trivial line bundle is the canonical pullback isomorphism. -/
@[simp]
lemma trivial_rigidification (s : T ⟶ Y) :
    (trivial s).rigidification = Scheme.Modules.pullbackObjUnitIso s := rfl

/-- Isomorphism of rigidified line bundles: an isomorphism of the underlying line bundles whose
pullback along `s` carries the first trivialization to the second. -/
def setoid (s : T ⟶ Y) : Setoid (RigidifiedLineBundle s) where
  r P Q := Nonempty (RigidifiedIso P Q)
  iseqv :=
    { refl _ := ⟨RigidifiedIso.refl _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩ }

section RestrictRigidification

variable {T' T'' : Scheme.{u}} {s' : T' ⟶ Y} {s'' : T'' ⟶ Y}

/-- For a morphism `s : T ⟶ Y`, the trivialization `(g ≫ s)^* L ≅ 𝒪_{T'}` obtained from a
trivialization `α : s^* L ≅ 𝒪_T` by pullback along `g : T' ⟶ T`. -/
def restrictRigidification (g : T' ⟶ T) (hs : g ≫ s = s') (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s').obj L ≅ 𝟙_ T'.Modules :=
  (Scheme.Modules.pullbackCongr hs.symm).app L ≪≫ ((Scheme.Modules.pullbackComp g s).app L).symm ≪≫
    (Scheme.Modules.pullback g).mapIso α ≪≫ Scheme.Modules.pullbackObjUnitIso g

/-- The restricted trivialization, as a composite of the composition isomorphism of pullback with
the pullback of `α` along `g`. -/
lemma restrictRigidification_hom (g : T' ⟶ T) (hs : g ≫ s = s') (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (restrictRigidification g hs L α).hom =
      (Scheme.Modules.pullbackCongr hs.symm).hom.app L ≫
        (Scheme.Modules.pullbackComp g s).inv.app L ≫ (Scheme.Modules.pullback g).map α.hom ≫
          (Scheme.Modules.pullbackObjUnitIso g).hom :=
  (rfl)

/-- Restricted trivializations are natural in the line bundle. -/
lemma restrictRigidification_naturality (g : T' ⟶ T) (hs : g ≫ s = s') {L M : Y.Modules} (e : L ⟶ M)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules)
    (β : (Scheme.Modules.pullback s).obj M ≅ 𝟙_ T.Modules)
    (he : (Scheme.Modules.pullback s).map e ≫ β.hom = α.hom) :
    (Scheme.Modules.pullback s').map e ≫ (restrictRigidification g hs M β).hom =
      (restrictRigidification g hs L α).hom := by
  rw [restrictRigidification_hom, restrictRigidification_hom, ← he, Functor.map_comp,
    NatTrans.naturality_assoc, NatTrans.naturality_assoc, Functor.comp_map, Category.assoc]

/-- Restricting a trivialization along the identity does not change it. -/
@[simp]
lemma restrictRigidification_id (hs : 𝟙 T ≫ s = s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    restrictRigidification (𝟙 T) hs L α = α := by
  ext1
  rw [restrictRigidification_hom, Scheme.Modules.pullbackObjUnitIso_id,
    (Scheme.Modules.pullbackId T).hom.naturality α.hom, Functor.id_map,
    Scheme.Modules.pseudofunctor_right_unitality_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

/-- Restricting a trivialization twice is restricting it along the composite. -/
@[simp]
lemma restrictRigidification_restrictRigidification (g : T' ⟶ T) (hs : g ≫ s = s') (g' : T'' ⟶ T')
    (hs' : g' ≫ s' = s'') (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    restrictRigidification g' hs' L (restrictRigidification g hs L α) =
      restrictRigidification (g' ≫ g) (by rw [Category.assoc, hs, hs']) L α := by
  subst hs hs'
  ext1
  simp only [restrictRigidification_hom, Functor.map_comp, Category.assoc,
    Scheme.Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  rw [← Scheme.Modules.pullbackObjUnitIso_comp g' g, ← Functor.comp_map,
    NatTrans.naturality_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

/-- The canonical trivialization `s^* 𝒪_Y ≅ 𝒪_T` restricts to the canonical trivialization. -/
@[simp]
lemma restrictRigidification_pullbackObjUnitIso (g : T' ⟶ T) (hs : g ≫ s = s') :
    restrictRigidification g hs (𝟙_ Y.Modules) (Scheme.Modules.pullbackObjUnitIso s) =
      Scheme.Modules.pullbackObjUnitIso s' := by
  ext1
  rw [restrictRigidification_hom, Scheme.Modules.pullbackObjUnitIso_comp,
    Scheme.Modules.pullbackObjUnitIso_congr]

end RestrictRigidification

variable {T' Y' : Scheme.{u}} {s' : T' ⟶ Y'} {h : Y' ⟶ Y} {g : T' ⟶ T}

/-- For a commutative square `s' ≫ h = g ≫ s`, the trivialization `s'^* h^* L ≅ 𝒪_{T'}` obtained
from a trivialization `α : s^* L ≅ 𝒪_T`: identify `s'^* h^* L` with `g^* s^* L` through the
composition isomorphisms of pullback, and pull `α` back along `g`. This is the restriction of `α`
along `g`, a trivialization of `(s' ≫ h)^* L`, read on `s'^* h^* L`. -/
def pullbackRigidification (w : s' ≫ h = g ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s').obj ((Scheme.Modules.pullback h).obj L) ≅ 𝟙_ T'.Modules :=
  (Scheme.Modules.pullbackComp s' h).app L ≪≫ restrictRigidification g w.symm L α

/-- The pulled-back trivialization is the restriction of `α` along `g`, through the composition
isomorphism `s'^* h^* L ≅ (s' ≫ h)^* L`. -/
lemma pullbackRigidification_hom_eq_restrictRigidification (w : s' ≫ h = g ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (pullbackRigidification w L α).hom =
      (Scheme.Modules.pullbackComp s' h).hom.app L ≫ (restrictRigidification g w.symm L α).hom :=
  (rfl)

/-- The pulled-back trivialization `pullbackRigidification w L α`, as a composite of the
composition isomorphisms of pullback with the pullback of `α` along `g`. -/
lemma pullbackRigidification_hom (w : s' ≫ h = g ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (pullbackRigidification w L α).hom =
      (Scheme.Modules.pullbackComp s' h).hom.app L ≫ (Scheme.Modules.pullbackCongr w).hom.app L ≫
        (Scheme.Modules.pullbackComp g s).inv.app L ≫ (Scheme.Modules.pullback g).map α.hom ≫
          (Scheme.Modules.pullbackObjUnitIso g).hom := by
  rw [pullbackRigidification_hom_eq_restrictRigidification, restrictRigidification_hom]

/-- The trivializations obtained by pullback are natural in the line bundle: a morphism `e`
carrying `α` to `β` pulls back to a morphism carrying the pulled-back trivializations to each
other. -/
lemma pullbackRigidification_naturality (w : s' ≫ h = g ≫ s) {L M : Y.Modules} (e : L ⟶ M)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules)
    (β : (Scheme.Modules.pullback s).obj M ≅ 𝟙_ T.Modules)
    (he : (Scheme.Modules.pullback s).map e ≫ β.hom = α.hom) :
    (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback h).map e) ≫
      (pullbackRigidification w M β).hom = (pullbackRigidification w L α).hom := by
  rw [pullbackRigidification_hom_eq_restrictRigidification,
    pullbackRigidification_hom_eq_restrictRigidification, ← Functor.comp_map,
    NatTrans.naturality_assoc, restrictRigidification_naturality g w.symm e α β he]

/-- For a square `s' ≫ 𝟙 = g ≫ s` whose lower side is an identity, `pullbackRigidification` is
`restrictRigidification`, through the isomorphism `𝟙^* L ≅ L`. -/
lemma pullback_map_pullbackId_hom_app_comp_restrictRigidification_hom {s' : T' ⟶ Y}
    (hs : g ≫ s = s') (L : Y.Modules) (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackId Y).hom.app L) ≫
      (restrictRigidification g hs L α).hom =
        (pullbackRigidification ((Category.comp_id s').trans hs.symm) L α).hom := by
  subst hs
  rw [pullbackRigidification_hom_eq_restrictRigidification, restrictRigidification_hom,
    restrictRigidification_hom, ← Scheme.Modules.pullbackComp_id_hom]
  simp [Scheme.Modules.pullbackCongr]

/-- Pulling a trivialization back along the identity square recovers it, through the identity
isomorphism `𝟙^* L ≅ L`. -/
lemma pullbackRigidification_id (w : s ≫ 𝟙 Y = 𝟙 T ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackId Y).hom.app L) ≫ α.hom =
      (pullbackRigidification w L α).hom := by
  rw [← pullback_map_pullbackId_hom_app_comp_restrictRigidification_hom (Category.id_comp s),
    restrictRigidification_id]

/-- Pulling a trivialization back along two stacked squares agrees with pulling it back along the
composite square, through the composition isomorphism `h'^* h^* L ≅ (h' ≫ h)^* L`. -/
lemma pullbackRigidification_comp {T'' Y'' : Scheme.{u}} {s'' : T'' ⟶ Y''} {h' : Y'' ⟶ Y'}
    {g' : T'' ⟶ T'} (w : s' ≫ h = g ≫ s) (w' : s'' ≫ h' = g' ≫ s')
    (w'' : s'' ≫ h' ≫ h = (g' ≫ g) ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s'').map ((Scheme.Modules.pullbackComp h' h).hom.app L) ≫
        (pullbackRigidification w'' L α).hom =
      (pullbackRigidification w' ((Scheme.Modules.pullback h).obj L)
        (pullbackRigidification w L α)).hom := by
  simp only [pullbackRigidification_hom, Functor.map_comp, Category.assoc]
  -- Split `𝒪` along `g' ≫ g`, move `α` past the composition isomorphism, and then match the
  -- remaining comparisons of iterated pullbacks, which are determined up to `eqToHom`.
  rw [← Scheme.Modules.pullbackObjUnitIso_comp g' g, ← Functor.comp_map,
    NatTrans.naturality_assoc,
    Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

/-- The pullback of a rigidified line bundle along a commutative square `s' ≫ h = g ≫ s`: the line
bundle is pulled back along `h`, and its trivialization along `g`. -/
-- The trivialization's type mentions the pulled-back bundle, whose module must reduce.
@[expose]
def pullback (w : s' ≫ h = g ≫ s) (P : RigidifiedLineBundle s) : RigidifiedLineBundle s' where
  lineBundle := (InvertibleSheaf.pullback h).obj P.lineBundle
  rigidification := pullbackRigidification w P.lineBundle.obj P.rigidification

/-- The line bundle of a pulled-back rigidified line bundle is the pulled-back line bundle. -/
@[simp]
lemma pullback_lineBundle (w : s' ≫ h = g ≫ s) (P : RigidifiedLineBundle s) :
    (pullback w P).lineBundle = (InvertibleSheaf.pullback h).obj P.lineBundle :=
  rfl

/-- The trivialization of a pulled-back rigidified line bundle is `pullbackRigidification`. -/
@[simp]
lemma pullback_rigidification (w : s' ≫ h = g ≫ s) (P : RigidifiedLineBundle s) :
    (pullback w P).rigidification = pullbackRigidification w P.lineBundle.obj P.rigidification :=
  (rfl)

/-- The rigidification is the square comparison followed by the two unit maps. -/
lemma pullbackRigidification_hom_eq_pullbackCompIsoOfCommSq (w : s' ≫ h = g ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (pullbackRigidification w L α).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk w)).hom.app L ≫
        (Scheme.Modules.pullback g).map α.hom ≫ (Scheme.Modules.pullbackObjUnitIso g).hom := by
  simp only [pullbackRigidification_hom, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app,
    Category.assoc]

/-- Transport along equal composite maps commutes with successive pullback of a rigidification. -/
lemma pullbackRigidification_comp_of_eq {V Y Z V' Y' Z' : Scheme.{u}}
    {r : V' ⟶ V} {t : Y' ⟶ Y} {s : Z' ⟶ Z}
    {a : V ⟶ Y} {d : Y ⟶ Z} {q : V ⟶ Z}
    {a' : V' ⟶ Y'} {d' : Y' ⟶ Z'} {q' : V' ⟶ Z'}
    (wa : r ≫ a = a' ≫ t) (wd : t ≫ d = d' ≫ s)
    (h : a ≫ d = q) (h' : a' ≫ d' = q') (L : Z.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ Z'.Modules) :
    (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp a d).hom.app L ≫
        (Scheme.Modules.pullbackCongr h).hom.app L) ≫
      (RigidifiedLineBundle.pullbackRigidification (CommSq.vert_comp_w_of_eq wa wd h h') L α).hom =
    (RigidifiedLineBundle.pullbackRigidification wa ((Scheme.Modules.pullback d).obj L)
      (RigidifiedLineBundle.pullbackRigidification wd L α)).hom := by
  subst q q'
  have e := RigidifiedLineBundle.pullbackRigidification_comp wd wa
    (by simp only [Category.assoc, reassoc_of% wa, wd]) L α
  simpa only [Scheme.Modules.pullbackCongr_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id] using e

/-- The square comparisons transport a rigidification equation to the restricted overlap. -/
lemma pullbackCompIsoOfCommSq_inv_comp_pullback_map_comp_pullbackObjUnitIso
    {W W' A B A' B' : Scheme.{u}} {r : W' ⟶ W}
    {a : W ⟶ A} {b : W ⟶ B} {a' : W' ⟶ A'} {b' : W' ⟶ B'}
    {t : A' ⟶ A} {v : B' ⟶ B} (wa : r ≫ a = a' ≫ t) (wb : r ≫ b = b' ≫ v)
    {M : A.Modules} {N : B.Modules}
    (α : (Scheme.Modules.pullback t).obj M ≅ 𝟙_ A'.Modules)
    (β : (Scheme.Modules.pullback v).obj N ≅ 𝟙_ B'.Modules)
    (δ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback b).obj N)
    (hδ : (Scheme.Modules.pullback r).map δ ≫
      (RigidifiedLineBundle.pullbackRigidification wb N β).hom =
      (RigidifiedLineBundle.pullbackRigidification wa M α).hom) :
    (((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk wa)).app M).inv ≫
      (Scheme.Modules.pullback r).map δ ≫
      ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk wb)).app N).hom) ≫
      (Scheme.Modules.pullback b').map β.hom ≫ (Scheme.Modules.pullbackObjUnitIso b').hom =
      (Scheme.Modules.pullback a').map α.hom ≫ (Scheme.Modules.pullbackObjUnitIso a').hom := by
  simp only [Category.assoc, Iso.app_hom, Iso.app_inv]
  rw [← pullbackRigidification_hom_eq_pullbackCompIsoOfCommSq wb, hδ,
    pullbackRigidification_hom_eq_pullbackCompIsoOfCommSq wa,
    Iso.inv_hom_id_app_assoc]

/-- Pullback transports the local equation for a morphism of rigidifications. -/
theorem pullback_map_pullback_map_comp_eq_of_pullbackRigidification
    {T T' Y Y' : Scheme.{u}} {s : T ⟶ Y} {s' : T' ⟶ Y'}
    {g : T' ⟶ T} {a : Y' ⟶ Y} (w : s' ≫ a = g ≫ s)
    {L M : Y.Modules} (e : L ⟶ M)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules)
    (β : (Scheme.Modules.pullback s).obj M ≅ 𝟙_ T.Modules)
    (he : (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback a).map e) ≫
      (RigidifiedLineBundle.pullbackRigidification w M β).hom =
      (RigidifiedLineBundle.pullbackRigidification w L α).hom) :
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback s).map e ≫ β.hom) =
      (Scheme.Modules.pullback g).map α.hom := by
  let c := Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk w)
  apply (cancel_mono (Scheme.Modules.pullbackObjUnitIso g).hom).mp
  apply (cancel_epi (c.hom.app L)).mp
  have hn : (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback a).map e) ≫ c.hom.app M =
      c.hom.app L ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback s).map e) :=
    c.hom.naturality e
  rw [pullbackRigidification_hom_eq_pullbackCompIsoOfCommSq,
    pullbackRigidification_hom_eq_pullbackCompIsoOfCommSq, ← Category.assoc, hn,
    Category.assoc] at he
  simpa only [Functor.comp_map, Functor.map_comp, Category.assoc] using he

section LineBundleIso

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {T T' Y : Scheme.{u}} {s : T ⟶ Y} {s' : T' ⟶ Y} {g : T' ⟶ T}

/-- The rigidification of `P` as an isomorphism `s^* L ≅ 𝒪_T` in the category of line bundles on
`T`. -/
def rigidificationIso (P : RigidifiedLineBundle s) :
    (InvertibleSheaf.pullback s).obj P.lineBundle ≅ 𝟙_ (InvertibleSheaf T) :=
  ObjectProperty.isoMk _
    (eqToIso (InvertibleSheaf.pullback_obj_obj s P.lineBundle) ≪≫ P.rigidification)

/-- The morphism of modules underlying `rigidificationIso` is the rigidification. -/
@[simp]
lemma rigidificationIso_hom_hom (P : RigidifiedLineBundle s) :
    P.rigidificationIso.hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj s P.lineBundle) ≫ P.rigidification.hom := by
  simp [rigidificationIso]

/-- The inverse form of `rigidificationIso_hom_hom`. -/
@[simp]
lemma rigidificationIso_inv_hom (P : RigidifiedLineBundle s) :
    P.rigidificationIso.inv.hom =
      P.rigidification.inv ≫ eqToHom (InvertibleSheaf.pullback_obj_obj s P.lineBundle).symm := by
  simp [rigidificationIso]

/-- For the canonically rigidified structure sheaf, `rigidificationIso` is the unit comparison
of the pullback of line bundles. -/
lemma rigidificationIso_trivial_hom (s : T ⟶ Y) :
    (trivial s).rigidificationIso.hom = η (InvertibleSheaf.pullback s) := by
  apply ObjectProperty.hom_ext
  rw [rigidificationIso_hom_hom, trivial_rigidification, InvertibleSheaf.pullback_η_hom]
  -- The module underlying the trivial line bundle is the unit, by definition.
  rfl

/-- A line bundle rigidified along `s : T ⟶ Y` is also rigidified along `g ≫ s`, for `g : T' ⟶ T`,
by the pullback of its trivialization. The line bundle does not change. In `pullback` the line
bundle is pulled back too; for the identity of `Y` the two constructions agree, by
`RigidifiedIso.pullbackIsoRestrict`. -/
-- Reducible, so that `simp` and `rw` identify the line bundle of `P.restrict g hs` with that of `P`
-- in the types of constructions on the line bundle, such as `GlobalShtuka.LevelStructure.tensor`.
abbrev restrict (P : RigidifiedLineBundle s) (g : T' ⟶ T) (hs : g ≫ s = s') :
    RigidifiedLineBundle s' where
  lineBundle := P.lineBundle
  rigidification := restrictRigidification g hs P.lineBundle.obj P.rigidification

/-- Restricting the rigidification does not change the line bundle. -/
-- Not `@[simp]`: `simp` already unfolds the reducible `restrict` and reaches the same normal form.
lemma restrict_lineBundle (P : RigidifiedLineBundle s) (g : T' ⟶ T) (hs : g ≫ s = s') :
    (P.restrict g hs).lineBundle = P.lineBundle :=
  rfl

/-- The trivialization of a restricted rigidified line bundle is `restrictRigidification`. -/
-- Not `@[simp]`, for the same reason as `restrict_lineBundle`.
lemma restrict_rigidification (P : RigidifiedLineBundle s) (g : T' ⟶ T) (hs : g ≫ s = s') :
    (P.restrict g hs).rigidification =
      restrictRigidification g hs P.lineBundle.obj P.rigidification :=
  rfl

/-- Restricting a rigidification along the identity does not change the rigidified line bundle. -/
@[simp]
lemma restrict_id (P : RigidifiedLineBundle s) (hs : 𝟙 T ≫ s = s) : P.restrict (𝟙 T) hs = P := by
  rw [restrict, restrictRigidification_id]

/-- Restricting a rigidification twice is restricting it along the composite. -/
@[simp]
lemma restrict_restrict {T'' : Scheme.{u}} {s'' : T'' ⟶ Y} (P : RigidifiedLineBundle s)
    (g : T' ⟶ T) (hs : g ≫ s = s') (g' : T'' ⟶ T') (hs' : g' ≫ s' = s'') :
    (P.restrict g hs).restrict g' hs' =
      P.restrict (g' ≫ g) (by rw [Category.assoc, hs, hs']) := by
  simp only [restrict, restrictRigidification_restrictRigidification]

/-- The canonical rigidification of the structure sheaf restricts to the canonical one. -/
@[simp]
lemma restrict_trivial (g : T' ⟶ T) (hs : g ≫ s = s') :
    (trivial s).restrict g hs = trivial s' :=
  -- The module underlying the trivial line bundle is the unit, by definition.
  congrArg (mk _) (restrictRigidification_pullbackObjUnitIso g hs)

-- Expose `pullback_obj_obj` to match the underlying modules on the two sides.
attribute [local implicit_reducible] InvertibleSheaf.pullback in
/-- For a restricted rigidification, `rigidificationIso` is the pullback of the given one, up to
the canonical isomorphism `(g ≫ s)^* L ≅ g^* s^* L`. -/
lemma rigidificationIso_restrict_hom (P : RigidifiedLineBundle s) (g : T' ⟶ T)
    (hs : g ≫ s = s') :
    (P.restrict g hs).rigidificationIso.hom =
      (InvertibleSheaf.pullbackCompIsoOfEq hs).inv.app P.lineBundle ≫
        (InvertibleSheaf.pullback g).map P.rigidificationIso.hom ≫
          η (InvertibleSheaf.pullback g) := by
  subst hs
  apply ObjectProperty.hom_ext
  simp only [rigidificationIso_hom_hom, restrictRigidification_hom,
    InvertibleSheaf.pullbackCompIsoOfEq_rfl,
    ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, InvertibleSheaf.pullback_η_hom, eqToHom_refl, Category.id_comp,
    Category.comp_id, Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]

end LineBundleIso

end RigidifiedLineBundle

namespace RigidifiedIso

variable {T Y : Scheme.{u}} {s : T ⟶ Y} {P Q : RigidifiedLineBundle s}
variable {T' Y' : Scheme.{u}} {s' : T' ⟶ Y'} {h : Y' ⟶ Y} {g : T' ⟶ T}

/-- An isomorphism of rigidified line bundles is compatible with `rigidificationIso`. -/
@[reassoc]
lemma pullback_map_comp_rigidificationIso_hom (e : RigidifiedIso P Q) :
    (InvertibleSheaf.pullback s).map (ObjectProperty.homMk e.iso.hom) ≫
      Q.rigidificationIso.hom = P.rigidificationIso.hom := by
  apply ObjectProperty.hom_ext
  simp [InvertibleSheaf.pullback_map]

/-- An isomorphism of line bundles rigidified along `s` is compatible with the restrictions of the
rigidifications. -/
def restrict {s' : T' ⟶ Y} (e : RigidifiedIso P Q) (g : T' ⟶ T) (hs : g ≫ s = s') :
    RigidifiedIso (P.restrict g hs) (Q.restrict g hs) :=
  ⟨e.iso, RigidifiedLineBundle.restrictRigidification_naturality g hs e.iso.hom
    P.rigidification Q.rigidification e.comm⟩

@[simp]
lemma restrict_iso {s' : T' ⟶ Y} (e : RigidifiedIso P Q) (g : T' ⟶ T) (hs : g ≫ s = s') :
    (e.restrict g hs).iso = e.iso :=
  (rfl)

/-- For a square whose lower side is the identity of `Y`, the pullback of a rigidified line bundle
is the restriction of its rigidification, through `𝟙^* L ≅ L`. -/
def pullbackIsoRestrict {s' : T' ⟶ Y} (hs : g ≫ s = s') (P : RigidifiedLineBundle s) :
    RigidifiedIso (P.pullback ((Category.comp_id s').trans hs.symm)) (P.restrict g hs) :=
  ⟨(Scheme.Modules.pullbackId Y).app P.lineBundle.obj,
    RigidifiedLineBundle.pullback_map_pullbackId_hom_app_comp_restrictRigidification_hom hs
      P.lineBundle.obj P.rigidification⟩

@[simp]
lemma pullbackIsoRestrict_iso {s' : T' ⟶ Y} (hs : g ≫ s = s') (P : RigidifiedLineBundle s) :
    (pullbackIsoRestrict hs P).iso = (Scheme.Modules.pullbackId Y).app P.lineBundle.obj :=
  (rfl)

/-- Pull back a rigidified isomorphism along a commutative square. -/
def pullback (w : s' ≫ h = g ≫ s) (e : RigidifiedIso P Q) :
    RigidifiedIso (P.pullback w) (Q.pullback w) :=
  ⟨(Scheme.Modules.pullback h).mapIso e.iso,
    RigidifiedLineBundle.pullbackRigidification_naturality w e.iso.hom
      P.rigidification Q.rigidification e.comm⟩

@[simp]
lemma pullback_iso (w : s' ≫ h = g ≫ s) (e : RigidifiedIso P Q) :
    (e.pullback w).iso = (Scheme.Modules.pullback h).mapIso e.iso :=
  (rfl)

/-- Equal morphisms in a pullback square induce rigidified isomorphic pullbacks. -/
def pullbackCongr {h' : Y' ⟶ Y} (e : h = h') (w : s' ≫ h = g ≫ s) (w' : s' ≫ h' = g ≫ s)
    (P : RigidifiedLineBundle s) : RigidifiedIso (P.pullback w) (P.pullback w') := by
  refine ⟨(Scheme.Modules.pullbackCongr e).app P.lineBundle.obj, ?_⟩
  subst h'
  -- The pullback comparison associated to reflexivity is the identity isomorphism.
  exact (RigidifiedIso.refl (P.pullback w)).comm

@[simp]
lemma pullbackCongr_iso {h' : Y' ⟶ Y} (e : h = h') (w : s' ≫ h = g ≫ s)
    (w' : s' ≫ h' = g ≫ s) (P : RigidifiedLineBundle s) :
    (pullbackCongr e w w' P).iso = (Scheme.Modules.pullbackCongr e).app P.lineBundle.obj :=
  (rfl)

/-- Pullback along the identity square recovers the original rigidified line bundle. -/
def pullbackId (w : s ≫ 𝟙 Y = 𝟙 T ≫ s) (P : RigidifiedLineBundle s) :
    RigidifiedIso (P.pullback w) P :=
  ⟨(Scheme.Modules.pullbackId Y).app P.lineBundle.obj,
    RigidifiedLineBundle.pullbackRigidification_id w P.lineBundle.obj P.rigidification⟩

@[simp]
lemma pullbackId_iso (w : s ≫ 𝟙 Y = 𝟙 T ≫ s) (P : RigidifiedLineBundle s) :
    (pullbackId w P).iso = (Scheme.Modules.pullbackId Y).app P.lineBundle.obj :=
  (rfl)

/-- Pullback along two stacked squares agrees with pullback along their composite. -/
def pullbackComp {T'' Y'' : Scheme.{u}} {s'' : T'' ⟶ Y''} {h' : Y'' ⟶ Y'} {g' : T'' ⟶ T'}
    (w : s' ≫ h = g ≫ s) (w' : s'' ≫ h' = g' ≫ s') (w'' : s'' ≫ h' ≫ h = (g' ≫ g) ≫ s)
    (P : RigidifiedLineBundle s) : RigidifiedIso ((P.pullback w).pullback w') (P.pullback w'') :=
  ⟨(Scheme.Modules.pullbackComp h' h).app P.lineBundle.obj,
    RigidifiedLineBundle.pullbackRigidification_comp w w' w'' P.lineBundle.obj P.rigidification⟩

@[simp]
lemma pullbackComp_iso {T'' Y'' : Scheme.{u}} {s'' : T'' ⟶ Y''} {h' : Y'' ⟶ Y'} {g' : T'' ⟶ T'}
    (w : s' ≫ h = g ≫ s) (w' : s'' ≫ h' = g' ≫ s') (w'' : s'' ≫ h' ≫ h = (g' ≫ g) ≫ s)
    (P : RigidifiedLineBundle s) :
    (pullbackComp w w' w'' P).iso = (Scheme.Modules.pullbackComp h' h).app P.lineBundle.obj :=
  (rfl)

end RigidifiedIso

/-- Isomorphism classes of line bundles on `Y` rigidified along `s : T ⟶ Y`. -/
def RigidifiedLineBundleClass (s : T ⟶ Y) : Type (u + 1) :=
  Quotient (RigidifiedLineBundle.setoid s)

namespace RigidifiedLineBundleClass

variable {s : T ⟶ Y}

/-- The isomorphism class of a rigidified line bundle. -/
def mk (P : RigidifiedLineBundle s) : RigidifiedLineBundleClass s :=
  Quotient.mk _ P

/-- Every class of rigidified line bundles is the class of a rigidified line bundle. -/
theorem mk_surjective :
    Function.Surjective (mk : RigidifiedLineBundle s → RigidifiedLineBundleClass s) :=
  Quotient.mk_surjective

/-- Two rigidified line bundles have the same class exactly when an isomorphism of their line
bundles carries one trivialization to the other. -/
@[simp]
theorem mk_eq_mk_iff {P Q : RigidifiedLineBundle s} :
    mk P = mk Q ↔ Nonempty (RigidifiedIso P Q) :=
  Quotient.eq

/-- Descend a function on rigidified line bundles that respects rigidified isomorphisms to
their isomorphism classes. -/
def lift {α : Sort v} (f : RigidifiedLineBundle s → α)
    (hf : ∀ P Q, Nonempty (RigidifiedIso P Q) → f P = f Q) : RigidifiedLineBundleClass s → α :=
  Quotient.lift f (by
    intro P Q h
    exact hf P Q h)

/-- Applying `lift` to a representative returns the original function. -/
@[simp]
theorem lift_mk {α : Sort v} {f : RigidifiedLineBundle s → α}
    {hf : ∀ P Q, Nonempty (RigidifiedIso P Q) → f P = f Q} (P : RigidifiedLineBundle s) :
    lift f hf (mk P) = f P :=
  by simp only [lift, mk, Quotient.lift_mk]

variable {T' Y' : Scheme.{u}} {s' : T' ⟶ Y'} {h : Y' ⟶ Y} {g : T' ⟶ T}

/-- Pullback of classes of rigidified line bundles along a commutative square
`s' ≫ h = g ≫ s`. -/
def pullback (w : s' ≫ h = g ≫ s) : RigidifiedLineBundleClass s → RigidifiedLineBundleClass s' :=
  Quotient.map (RigidifiedLineBundle.pullback w) fun _ _ ⟨e⟩ ↦ ⟨e.pullback w⟩

/-- Pullback of the class of a rigidified line bundle is the class of its pullback. -/
@[simp]
lemma pullback_mk (w : s' ≫ h = g ≫ s) (P : RigidifiedLineBundle s) :
    pullback w (mk P) = mk (RigidifiedLineBundle.pullback w P) :=
  (rfl)

/-- Base change preserves the canonically rigidified trivial line bundle. -/
lemma pullback_trivial (w : s' ≫ h = g ≫ s) :
    pullback w (mk (RigidifiedLineBundle.trivial s)) =
      mk (RigidifiedLineBundle.trivial s') := by
  rw [pullback_mk, mk_eq_mk_iff]
  let e : (RigidifiedLineBundle.pullback w (RigidifiedLineBundle.trivial s)).lineBundle.obj ≅
      (RigidifiedLineBundle.trivial s').lineBundle.obj :=
    Scheme.Modules.pullbackObjUnitIso h
  refine ⟨⟨e, ?_⟩⟩
  -- The module underlying the trivial line bundle is the unit, by definition.
  change (Scheme.Modules.pullback s').map (Scheme.Modules.pullbackObjUnitIso h).hom ≫
      (Scheme.Modules.pullbackObjUnitIso s').hom =
    (RigidifiedLineBundle.pullbackRigidification w (𝟙_ Y.Modules)
      (Scheme.Modules.pullbackObjUnitIso s)).hom
  rw [RigidifiedLineBundle.pullbackRigidification_hom_eq_restrictRigidification,
    RigidifiedLineBundle.restrictRigidification_pullbackObjUnitIso,
    ← Scheme.Modules.pullbackObjUnitIso_comp s' h, Iso.hom_inv_id_app_assoc]

/-- Pullback along a square whose vertical morphisms are identities is the identity on classes of
rigidified line bundles. -/
lemma pullback_id {h : Y ⟶ Y} {g : T ⟶ T} (hh : h = 𝟙 Y) (hg : g = 𝟙 T) (w : s ≫ h = g ≫ s)
    (a : RigidifiedLineBundleClass s) :
    pullback w a = a := by
  subst hh hg
  obtain ⟨P, rfl⟩ := mk_surjective a
  rw [pullback_mk]
  exact mk_eq_mk_iff.mpr ⟨RigidifiedIso.pullbackId w P⟩

/-- Pullback of classes of rigidified line bundles along two stacked squares is pullback along the
composite square. -/
lemma pullback_comp {T'' Y'' : Scheme.{u}} {s'' : T'' ⟶ Y''} {h' : Y'' ⟶ Y'} {g' : T'' ⟶ T'}
    {h'' : Y'' ⟶ Y} {g'' : T'' ⟶ T} (hh : h' ≫ h = h'') (hg : g' ≫ g = g'')
    (w : s' ≫ h = g ≫ s) (w' : s'' ≫ h' = g' ≫ s') (w'' : s'' ≫ h'' = g'' ≫ s)
    (a : RigidifiedLineBundleClass s) :
    pullback w' (pullback w a) = pullback w'' a := by
  subst hh hg
  obtain ⟨P, rfl⟩ := mk_surjective a
  rw [pullback_mk, pullback_mk, pullback_mk]
  exact mk_eq_mk_iff.mpr ⟨RigidifiedIso.pullbackComp w w' w'' P⟩

/-- The class of the underlying line bundle of a rigidified line bundle, forgetting the
trivialization. -/
def toLineBundleClass : RigidifiedLineBundleClass s → LineBundleClass Y :=
  lift (fun P ↦ LineBundleClass.mk P.lineBundle) fun _ _ ⟨e⟩ ↦
    LineBundleClass.mk_eq_mk_iff.mpr ⟨e.iso⟩

/-- Forgetting the trivialization of the class of `P` gives the class of its line bundle. -/
@[simp]
lemma toLineBundleClass_mk (P : RigidifiedLineBundle s) :
    toLineBundleClass (mk P) = LineBundleClass.mk P.lineBundle :=
  (rfl)

/-- The underlying line-bundle class of a rigidified class restricts to the trivial class
along the rigidifying morphism. -/
@[simp↓]
lemma lineBundleClassPullback_toLineBundleClass_eq_one (a : RigidifiedLineBundleClass s) :
    LineBundleClass.pullback s (toLineBundleClass a) = 1 := by
  obtain ⟨P, rfl⟩ := mk_surjective a
  rw [toLineBundleClass_mk, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff,
    InvertibleSheaf.pullback_obj_obj]
  exact ⟨P.rigidification⟩

/-- Forgetting the rigidification of the canonical class gives the identity of the Picard
monoid. -/
lemma toLineBundleClass_trivial :
    toLineBundleClass (mk (RigidifiedLineBundle.trivial s)) = 1 := by
  rw [toLineBundleClass_mk, LineBundleClass.mk_eq_one_iff,
    RigidifiedLineBundle.trivial_lineBundle_obj]
  exact ⟨Iso.refl _⟩

/-- Forgetting the trivialization commutes with pullback. -/
@[simp]
lemma toLineBundleClass_pullback (w : s' ≫ h = g ≫ s) (a : RigidifiedLineBundleClass s) :
    toLineBundleClass (pullback w a) = LineBundleClass.pullback h (toLineBundleClass a) := by
  obtain ⟨P, rfl⟩ := mk_surjective a
  rw [pullback_mk, toLineBundleClass_mk, toLineBundleClass_mk, LineBundleClass.pullback_mk,
    RigidifiedLineBundle.pullback_lineBundle]

end RigidifiedLineBundleClass

end

end AlgebraicGeometry

end TauCeti
