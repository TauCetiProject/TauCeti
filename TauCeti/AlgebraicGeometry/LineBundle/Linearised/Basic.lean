/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Linearised line bundles

For an action of a group scheme `G` on an `S`-scheme `X`, a linearisation of a line bundle
is an isomorphism from its pullback along the action to its pullback along the projection.
The cocycle law at `(g, h, x)` says that the comparison from the fibre at `(g h) • x` to
the fibre at `x` factors through the fibre at `h • x`. The unit law says that the comparison
at `(1, x)` is the identity. These laws are imposed on arbitrary scheme-valued points over
`S`, including the universal points of the products.

`LinearisedLineBundle` is the groupoid of line bundles equipped with this data, with
isomorphisms that commute with the linearisations. It has a faithful forgetful functor
to the groupoid of line bundles and a canonical object over the structure sheaf.

## References

* The Stacks Project, [Definition 39.12.1](https://stacks.math.columbia.edu/tag/03LF).
* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Chapter 1, §3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Modules

universe u

variable {S : Scheme.{u}} (G X : Over S) [MonObj G] [ModObj G X]

/-- Pull back a comparison over `G × X` to a pair of points `(g, x)` over the base scheme.
The result compares the pullbacks along `g • x` and `x`. -/
def ModuleLinearisation.pullbackHom {L : X.left.Modules}
    (φ : (pullback (γ[G,X]).left).obj L ⟶
      (pullback (snd G X).left).obj L) {T : Over S} (g : T ⟶ G) (x : T ⟶ X) :
    (pullback (g • x).left).obj L ⟶ (pullback x.left).obj L := by
  let t := (lift g x).left
  let a := (γ[G,X]).left
  let p := (snd G X).left
  have ha : t ≫ a = (g • x).left := congrArg Over.Hom.left (Hom.smul_def ..).symm
  have hp : t ≫ p = x.left := congrArg Over.Hom.left (lift_snd g x)
  exact (pullbackCongr ha).inv.app L ≫ (pullbackComp t a).inv.app L ≫
    (pullback t).map φ ≫ (pullbackComp t p).hom.app L ≫ (pullbackCongr hp).hom.app L

/-- A linearisation of a sheaf of modules for an action over `S`. The isomorphism on
`G ×ₛ X` satisfies the unit and cocycle identities on scheme-valued points over `S`. -/
@[ext]
structure ModuleLinearisation (L : X.left.Modules) where
  /-- The comparison from pullback along the action to pullback along the projection. -/
  iso : (pullback (γ[G,X]).left).obj L ≅ (pullback (snd G X).left).obj L
  /-- Comparison along the identity group element is induced by `1 • x = x`. -/
  unit (T : Over S) (x : T ⟶ X) :
    ModuleLinearisation.pullbackHom G X iso.hom 1 x =
      (pullbackCongr (congrArg Over.Hom.left (one_smul (T ⟶ G) x))).hom.app L
  /-- Comparison along a product is the composite of the two comparisons. -/
  cocycle (T : Over S) (g h : T ⟶ G) (x : T ⟶ X) :
    ModuleLinearisation.pullbackHom G X iso.hom (g * h) x =
      (pullbackCongr (congrArg Over.Hom.left (mul_smul g h x))).hom.app L ≫
        ModuleLinearisation.pullbackHom G X iso.hom g (h • x) ≫
          ModuleLinearisation.pullbackHom G X iso.hom h x

namespace ModuleLinearisation

variable {G X} {L : X.left.Modules}

/-- The comparison of pullbacks at a pair of scheme-valued points `(g, x)`. -/
def homAt (φ : ModuleLinearisation G X L) {T : Over S} (g : T ⟶ G) (x : T ⟶ X) :
    (pullback (g • x).left).obj L ⟶ (pullback x.left).obj L :=
  pullbackHom G X φ.iso.hom g x

/-- The comparison at a pair of scheme-valued points is the pullback of the defining isomorphism. -/
lemma homAt_def (φ : ModuleLinearisation G X L) {T : Over S} (g : T ⟶ G) (x : T ⟶ X) :
    φ.homAt g x = pullbackHom G X φ.iso.hom g x :=
  (rfl)

/-- The comparison at any pair of points is an isomorphism, as it is a pullback of one. -/
instance (φ : ModuleLinearisation G X L) {T : Over S} (g : T ⟶ G) (x : T ⟶ X) :
    IsIso (φ.homAt g x) := by
  unfold homAt pullbackHom
  infer_instance

/-- The comparison at `(1, x)` is the canonical identification of the two pullbacks. -/
@[simp]
lemma homAt_one (φ : ModuleLinearisation G X L) {T : Over S} (x : T ⟶ X) :
    φ.homAt 1 x =
      (pullbackCongr (congrArg Over.Hom.left (one_smul (T ⟶ G) x))).hom.app L :=
  φ.unit T x

/-- The comparison at `(g * h, x)` factors through the pullback at `h • x`. -/
lemma homAt_mul (φ : ModuleLinearisation G X L) {T : Over S} (g h : T ⟶ G) (x : T ⟶ X) :
    φ.homAt (g * h) x =
      (pullbackCongr (congrArg Over.Hom.left (mul_smul g h x))).hom.app L ≫
        φ.homAt g (h • x) ≫ φ.homAt h x :=
  φ.cocycle T g h x

variable (G X)

/-- The comparison on the structure sheaf given by the canonical pullback isomorphisms. -/
private def structureSheafIso :
    (pullback (γ[G,X]).left).obj (𝟙_ X.left.Modules) ≅
      (pullback (snd G X).left).obj (𝟙_ X.left.Modules) :=
  pullbackObjUnitIso (γ[G,X]).left ≪≫ (pullbackObjUnitIso (snd G X).left).symm

/-- Pulling the canonical comparison of structure sheaves back to a pair of points gives
the comparison of their pullbacks as structure sheaves over the test scheme. -/
private lemma pullbackHom_structureSheaf
    {T : Over S} (g : T ⟶ G) (x : T ⟶ X) :
    pullbackHom G X (structureSheafIso G X).hom g x =
      (pullbackObjUnitIso (g • x).left).hom ≫ (pullbackObjUnitIso x.left).inv := by
  let t := (lift g x).left
  let a := (γ[G,X]).left
  let p := (snd G X).left
  have ha : t ≫ a = (g • x).left := congrArg Over.Hom.left (Hom.smul_def ..).symm
  have hp : t ≫ p = x.left := congrArg Over.Hom.left (lift_snd g x)
  have hproj :
      (pullback t).map (pullbackObjUnitIso p).inv ≫ (pullbackComp t p).hom.app _ ≫
        (pullbackCongr hp).hom.app (𝟙_ X.left.Modules) =
      (pullbackObjUnitIso t).hom ≫ (pullbackObjUnitIso x.left).inv := by
    apply (cancel_epi (pullbackObjUnitIso t).inv).mp
    rw [pullbackObjUnitIso_inv_comp_assoc, Iso.inv_hom_id_assoc]
    apply (cancel_mono (pullbackObjUnitIso x.left).hom).mp
    simp only [Category.assoc, pullbackObjUnitIso_congr hp, Iso.inv_hom_id]
  dsimp only [pullbackHom, structureSheafIso, Iso.trans_hom, Iso.symm_hom]
  rw [Functor.map_comp_assoc, hproj, pullbackObjUnitIso_comp_assoc]
  rw [← pullbackObjUnitIso_congr ha]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

private lemma trivial_unit {T : Over S} (x : T ⟶ X) :
    pullbackHom G X (structureSheafIso G X).hom 1 x =
      (pullbackCongr (congrArg Over.Hom.left (one_smul (T ⟶ G) x))).hom.app
        (𝟙_ X.left.Modules) := by
  rw [pullbackHom_structureSheaf, ← cancel_mono (pullbackObjUnitIso x.left).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (pullbackObjUnitIso_congr (congrArg Over.Hom.left (one_smul (T ⟶ G) x))).symm

private lemma trivial_cocycle {T : Over S} (g h : T ⟶ G) (x : T ⟶ X) :
    pullbackHom G X (structureSheafIso G X).hom (g * h) x =
      (pullbackCongr (congrArg Over.Hom.left (mul_smul g h x))).hom.app (𝟙_ X.left.Modules) ≫
        pullbackHom G X (structureSheafIso G X).hom g (h • x) ≫
          pullbackHom G X (structureSheafIso G X).hom h x := by
  simp only [pullbackHom_structureSheaf, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% pullbackObjUnitIso_congr (congrArg Over.Hom.left (mul_smul g h x))]

/-- The structure sheaf has a canonical linearisation, using the canonical isomorphisms
between pullbacks of the structure sheaf and the structure sheaf on the product. -/
def trivial : ModuleLinearisation G X (𝟙_ X.left.Modules) where
  iso := structureSheafIso G X
  unit _ x := trivial_unit G X x
  cocycle _ g h x := trivial_cocycle G X g h x

/-- The comparison for the trivial linearisation is induced by pullback of the structure sheaf. -/
@[simp]
lemma trivial_iso :
    (trivial G X).iso =
      pullbackObjUnitIso (γ[G,X]).left ≪≫ (pullbackObjUnitIso (snd G X).left).symm :=
  (rfl)

end ModuleLinearisation

/-- An invertible sheaf with a linearisation for the action of `G` on `X`. -/
structure LinearisedLineBundle where
  /-- The underlying invertible sheaf. -/
  lineBundle : InvertibleSheaf X.left
  /-- The linearisation on the underlying invertible sheaf. -/
  linearisation : ModuleLinearisation G X lineBundle.obj

namespace LinearisedLineBundle

variable {G X}

/-- An isomorphism of line bundles compatible with the comparison over `G ×ₛ X`. -/
@[ext]
structure Hom (L M : LinearisedLineBundle G X) where
  /-- The underlying isomorphism of invertible sheaves. -/
  iso : L.lineBundle ≅ M.lineBundle
  /-- The square of pullbacks of the isomorphism and the two linearisations commutes. -/
  comm :
    (pullback (γ[G,X]).left).map iso.hom.hom ≫ M.linearisation.iso.hom =
      L.linearisation.iso.hom ≫ (pullback (snd G X).left).map iso.hom.hom

instance : Groupoid (LinearisedLineBundle G X) where
  Hom := Hom
  id L := ⟨Iso.refl L.lineBundle, by simp⟩
  comp f g := ⟨f.iso ≪≫ g.iso, by
    simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
      Category.assoc]
    rw [g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  inv {L M} f := ⟨f.iso.symm, by
    let a := (pullback (γ[G,X]).left).mapIso
      ((SheafOfModules.isInvertible X.left).ι.mapIso f.iso)
    let p := (pullback (snd G X).left).mapIso
      ((SheafOfModules.isInvertible X.left).ι.mapIso f.iso)
    have h : a.hom ≫ M.linearisation.iso.hom = L.linearisation.iso.hom ≫ p.hom := f.comm
    have hi := congrArg (fun k ↦ a.inv ≫ k ≫ p.inv) h
    exact (by simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using hi.symm : a.inv ≫ L.linearisation.iso.hom =
        M.linearisation.iso.hom ≫ p.inv)⟩

/-- The isomorphism underlying the identity is the identity of the line bundle. -/
@[simp]
lemma id_iso (L : LinearisedLineBundle G X) : (𝟙 L : L ⟶ L).iso = Iso.refl L.lineBundle :=
  (rfl)

/-- Composition of compatible isomorphisms is composition of the underlying isomorphisms. -/
@[simp]
lemma comp_iso {L M N : LinearisedLineBundle G X} (f : L ⟶ M) (g : M ⟶ N) :
    (f ≫ g).iso = f.iso ≪≫ g.iso :=
  (rfl)

/-- The groupoid of linearised line bundles maps to line bundles and their isomorphisms by
forgetting the linearisation. -/
def forget (G X : Over S) [MonObj G] [ModObj G X] :
    LinearisedLineBundle G X ⥤ Core (InvertibleSheaf X.left) where
  obj L := ⟨L.lineBundle⟩
  map f := ⟨f.iso⟩

instance : (forget G X).Faithful where
  map_injective h := Hom.ext (congrArg CoreHom.iso h)

/-- The forgetful functor sends a linearised bundle to its underlying bundle. -/
@[simp]
lemma forget_obj_of (L : LinearisedLineBundle G X) :
    ((forget G X).obj L).of = L.lineBundle :=
  (rfl)

/-- On arrows the forgetful functor keeps the underlying line bundle isomorphism. -/
lemma forget_map_iso {L M : LinearisedLineBundle G X} (f : L ⟶ M) :
    HEq ((forget G X).map f).iso f.iso :=
  (HEq.rfl)

/-- The structure sheaf with its trivial linearisation. -/
def trivial (G X : Over S) [MonObj G] [ModObj G X] : LinearisedLineBundle G X :=
  ⟨⟨𝟙_ X.left.Modules, inferInstance⟩, ModuleLinearisation.trivial G X⟩

/-- The underlying line bundle of the trivial object is the structure sheaf. -/
@[simp]
lemma trivial_lineBundle_obj (G X : Over S) [MonObj G] [ModObj G X] :
    (trivial G X).lineBundle.obj = 𝟙_ X.left.Modules :=
  (rfl)

end LinearisedLineBundle

end TauCeti.AlgebraicGeometry
