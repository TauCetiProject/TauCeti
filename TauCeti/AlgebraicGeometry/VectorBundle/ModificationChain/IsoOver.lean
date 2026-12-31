/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Basic
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Opens

/-!
# Isomorphisms of chains of modifications over an open

Let `C` and `D` be chains of modifications of rank `n` on a scheme `X`, whose modifications are
defined over possibly different opens `A_j` and `B_j`. An isomorphism over an open `V` between `C`
and `D` consists of isomorphisms of the bundles over `V` which commute with the modifications
wherever both are defined.

Isomorphisms over opens restrict to smaller opens and glue. Chains given on two opens `V` and `V'`
which cover `X` glue along an isomorphism over `V ⊓ V'`.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.IsoOver`: isomorphisms over an open, with
  `TauCeti.AlgebraicGeometry.ModificationChain.IsoOver.refl`,
  `TauCeti.AlgebraicGeometry.ModificationChain.IsoOver.symm`,
  `TauCeti.AlgebraicGeometry.ModificationChain.IsoOver.trans`, the restriction
  `TauCeti.AlgebraicGeometry.ModificationChain.IsoOver.mono` to a smaller open and the pullback
  `TauCeti.AlgebraicGeometry.ModificationChain.IsoOver.pullback` along a morphism of schemes;
* `TauCeti.AlgebraicGeometry.ModificationChain.isoOverTopEquiv`: isomorphisms over the whole of `X`
  are isomorphisms of chains;
* `TauCeti.AlgebraicGeometry.ModificationChain.IsoOver.existsUnique_mono_eq`: isomorphisms over two
  opens which agree on the intersection glue;
* `TauCeti.AlgebraicGeometry.ModificationChain.exists_glue`: gluing of chains along two opens.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Hom
open Scheme.Opens (ι)

universe u

noncomputable section

namespace ModificationChain

variable {X Y : Scheme.{u}} {n k : ℕ} {U A A' A'' : Fin k → X.Opens} {V V' W : X.Opens}
  {C : ModificationChain n A} {D : ModificationChain n A'} {E : ModificationChain n A''}

/-- An isomorphism over the open `V` between chains `C` and `D` on `X`, whose modifications may be
defined over different opens: isomorphisms of the bundles over `V` which commute with the
modifications over every open contained in `V` on which both modifications are defined. -/
@[ext]
structure IsoOver (V : X.Opens) (C : ModificationChain n A) (D : ModificationChain n A') where
  /-- The isomorphism of the `j`-th bundles over `V`. -/
  app (j : Fin (k + 1)) : (FiniteLocallyFreeSheaf.pullback (ι V)).obj (C.bundle j).obj ≅
    (FiniteLocallyFreeSheaf.pullback (ι V)).obj (D.bundle j).obj
  /-- The isomorphisms commute with the modifications. -/
  comm (j : Fin k) {W : X.Opens} (hV : W ≤ V) (hA : W ≤ A j) (hA' : W ≤ A' j) :
    restrictOpenHom hA (C.modification j).hom ≫ restrictOpenHom hV (app j.succ).hom =
      restrictOpenHom hV (app j.castSucc).hom ≫ restrictOpenHom hA' (D.modification j).hom

namespace IsoOver

-- `comm` is not a `simp` lemma: its left-hand side does not determine the inclusion `W ≤ A' j`.
attribute [reassoc] comm

/-- To give an isomorphism over `V`, it suffices to check compatibility with the `j`-th
modifications over one open `W j` which contains the part of `V` on which both are defined. -/
def mkOfLE {W : Fin k → X.Opens} (hV : ∀ j, W j ≤ V) (hA : ∀ j, W j ≤ A j) (hA' : ∀ j, W j ≤ A' j)
    (hW : ∀ j, V ⊓ A j ⊓ A' j ≤ W j)
    (app : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι V)).obj (C.bundle j).obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι V)).obj (D.bundle j).obj)
    (comm : ∀ j, restrictOpenHom (hA j) (C.modification j).hom ≫
        restrictOpenHom (hV j) (app j.succ).hom =
      restrictOpenHom (hV j) (app j.castSucc).hom ≫
        restrictOpenHom (hA' j) (D.modification j).hom) : IsoOver V C D where
  app := app
  comm j W' h₁ h₂ h₃ := by
    simpa only [restrictOpenHom_comp, restrictOpenHom_trans] using
      congrArg (restrictOpenHom ((le_inf (le_inf h₁ h₂) h₃).trans (hW j))) (comm j)

@[simp] lemma mkOfLE_app {W : Fin k → X.Opens} (hV : ∀ j, W j ≤ V) (hA : ∀ j, W j ≤ A j)
    (hA' : ∀ j, W j ≤ A' j) (hW : ∀ j, V ⊓ A j ⊓ A' j ≤ W j)
    (app : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι V)).obj (C.bundle j).obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι V)).obj (D.bundle j).obj) (comm) (j : Fin (k + 1)) :
    (mkOfLE hV hA hA' hW app comm).app j = app j := (rfl)

/-- An isomorphism of chains is an isomorphism over every open. -/
def ofIso {C D : ModificationChain n A} (e : C ≅ D) (V : X.Opens) : IsoOver V C D where
  app j := (bundleFunctor n A j ⋙ ObjectProperty.ι _ ⋙
    FiniteLocallyFreeSheaf.pullback (ι V)).mapIso e
  -- By definition of the functors, the `j`-th component is the pullback of `e.hom.app j`.
  comm j W hV hA hA' := by
    have h := congrArg (restrictOpenHom hA) (e.hom.comm j)
    simp only [restrictOpenHom_comp, restrictOpenHom_map] at h
    exact (congrArg (_ ≫ ·) (restrictOpenHom_map hV _)).trans <|
      h.trans (congrArg (· ≫ _) (restrictOpenHom_map hV _)).symm

@[simp] lemma ofIso_app_hom {C D : ModificationChain n A} (e : C ≅ D) (V : X.Opens)
    (j : Fin (k + 1)) : ((ofIso e V).app j).hom =
      (FiniteLocallyFreeSheaf.pullback (ι V)).map (e.hom.app j) := (rfl)

@[simp] lemma ofIso_app_inv {C D : ModificationChain n A} (e : C ≅ D) (V : X.Opens)
    (j : Fin (k + 1)) : ((ofIso e V).app j).inv =
      (FiniteLocallyFreeSheaf.pullback (ι V)).map (e.inv.app j) := (rfl)

/-- The identity over `V`. -/
def refl (V : X.Opens) (C : ModificationChain n A) : IsoOver V C C where
  app j := Iso.refl _
  comm j W hV hA hA' := by simp

@[simp] lemma refl_app (V : X.Opens) (C : ModificationChain n A) (j : Fin (k + 1)) :
    (refl V C).app j = Iso.refl _ := (rfl)

/-- The inverse of an isomorphism over `V`. -/
def symm (e : IsoOver V C D) : IsoOver V D C where
  app j := (e.app j).symm
  comm j W hV hA hA' := by
    have h := e.comm j hV hA' hA
    simp only [Iso.symm_hom, ← IsIso.Iso.inv_hom, restrictOpenHom_inv]
    rw [IsIso.comp_inv_eq, Category.assoc, h, IsIso.inv_hom_id_assoc]

@[simp] lemma symm_app (e : IsoOver V C D) (j : Fin (k + 1)) :
    e.symm.app j = (e.app j).symm := (rfl)

/-- The composite of isomorphisms over `V` from `C` to `D` and from `D` to `E`. Over `V`, the
modifications of `D` have to be defined wherever those of `C` and `E` are. -/
def trans (e : IsoOver V C D) (e' : IsoOver V D E) (h : ∀ j, V ⊓ A j ⊓ A'' j ≤ A' j) :
    IsoOver V C E where
  app j := e.app j ≪≫ e'.app j
  comm j W hV hA hA'' := by
    have hA' : W ≤ A' j := (le_inf (le_inf hV hA) hA'').trans (h j)
    have h₁ := e.comm j hV hA hA'
    have h₂ := e'.comm j hV hA' hA''
    simp only [Iso.trans_hom, restrictOpenHom_comp, Category.assoc, ← h₂, reassoc_of% h₁]

@[simp] lemma trans_app (e : IsoOver V C D) (e' : IsoOver V D E)
    (h : ∀ j, V ⊓ A j ⊓ A'' j ≤ A' j) (j : Fin (k + 1)) :
    (e.trans e' h).app j = e.app j ≪≫ e'.app j := (rfl)

@[simp] lemma ofIso_refl (C : ModificationChain n A) (V : X.Opens) :
    ofIso (Iso.refl C) V = refl V C := by
  ext j : 3; simp

@[simp] lemma ofIso_symm {C D : ModificationChain n A} (e : C ≅ D) (V : X.Opens) :
    ofIso e.symm V = (ofIso e V).symm := by
  ext j : 3; simp

@[simp] lemma ofIso_trans {C D E : ModificationChain n A} (e : C ≅ D) (e' : D ≅ E) (V : X.Opens) :
    ofIso (e ≪≫ e') V = (ofIso e V).trans (ofIso e' V) fun _ ↦ inf_le_right := by
  ext j : 3; simp

/-- The restriction of an isomorphism over `V` to a smaller open. -/
def mono (e : IsoOver V C D) (h : V' ≤ V) : IsoOver V' C D where
  app j := asIso (restrictOpenHom h (e.app j).hom)
  comm j W hV hA hA' := by
    simpa only [asIso_hom, restrictOpenHom_trans] using e.comm j (hV.trans h) hA hA'

@[simp] lemma mono_app (e : IsoOver V C D) (h : V' ≤ V) (j : Fin (k + 1)) :
    (e.mono h).app j = asIso (restrictOpenHom h (e.app j).hom) := (rfl)

@[simp] lemma mono_rfl (e : IsoOver V C D) : e.mono le_rfl = e := by
  ext j : 3; simp

@[simp] lemma mono_mono (e : IsoOver V C D) (h : V' ≤ V) (h' : W ≤ V') :
    (e.mono h).mono h' = e.mono (h'.trans h) := by
  ext j : 3; simp

@[simp] lemma mono_ofIso {C D : ModificationChain n A} (e : C ≅ D) (h : V' ≤ V) :
    (ofIso e V).mono h = ofIso e V' := by
  ext j : 3; simp

@[simp] lemma mono_refl (C : ModificationChain n A) (h : V' ≤ V) :
    (refl V C).mono h = refl V' C := by
  ext j : 3; simp

@[simp] lemma mono_symm (e : IsoOver V C D) (h : V' ≤ V) : e.symm.mono h = (e.mono h).symm := by
  ext j : 3; simp [← restrictOpenHom_inv]

@[simp] lemma mono_trans (e : IsoOver V C D) (e' : IsoOver V D E)
    (hA : ∀ j, V ⊓ A j ⊓ A'' j ≤ A' j) (h : V' ≤ V) :
    (e.trans e' hA).mono h = (e.mono h).trans (e'.mono h)
      fun j ↦ (inf_le_inf_right _ (inf_le_inf_right _ h)).trans (hA j) := by
  ext j : 3; simp

/-- The pullback of an isomorphism over `V` along `g : Y ⟶ X` is an isomorphism over `g⁻¹ V` of the
pulled-back chains. -/
def pullback (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens} (h : ∀ j, B j ≤ g ⁻¹ᵁ A j)
    (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) :
    IsoOver (g ⁻¹ᵁ V) ((ModificationChain.pullback g h).obj C)
      ((ModificationChain.pullback g h').obj D) where
  -- The bundles underlying the pullbacks of fixed rank are the ordinary pullbacks.
  app j := (asIso (pullbackOpenHom g (V := g ⁻¹ᵁ V) le_rfl (e.app j).hom) :)
  comm j W hV hA hA' := by
    have hW : W ≤ g ⁻¹ᵁ (V ⊓ A j ⊓ A' j) :=
      le_inf (le_inf hV (hA.trans (h j))) (hA'.trans (h' j))
    have hj := congrArg (pullbackOpenHom g hW)
      (e.comm j (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
    simp only [pullbackOpenHom_comp, pullbackOpenHom_restrictOpenHom] at hj
    have hC := (congrArg (restrictOpenHom hA) (pullback_obj_modification_hom g h C j)).trans
      (restrictOpenHom_pullbackOpenHom g hA (h j) _)
    have hD := (congrArg (restrictOpenHom hA') (pullback_obj_modification_hom g h' D j)).trans
      (restrictOpenHom_pullbackOpenHom g hA' (h' j) _)
    exact congr($hC ≫ $(restrictOpenHom_pullbackOpenHom g hV le_rfl _)).trans <|
      hj.trans congr($(restrictOpenHom_pullbackOpenHom g hV le_rfl _) ≫ $hD).symm

@[simp] lemma pullback_app_hom (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) (j : Fin (k + 1)) :
    ((e.pullback g h h').app j).hom = pullbackOpenHom g le_rfl (e.app j).hom := (rfl)

@[simp] lemma pullback_app_inv (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) (j : Fin (k + 1)) :
    ((e.pullback g h h').app j).inv = pullbackOpenHom g le_rfl (e.app j).inv :=
  -- By definition the component is `asIso` of the pullback of `(e.app j).hom`.
  (pullbackOpenHom_inv g le_rfl (e.app j).hom).symm.trans
    (congrArg (pullbackOpenHom g le_rfl) (IsIso.Iso.inv_hom _))

-- The bundles of a pulled-back chain are the pullbacks of the bundles by unfolding the pullback of
-- bundles of fixed rank, which `simp` does not do. Hence the following equations of components are
-- composed as terms.

@[simp] lemma pullback_ofIso {C D : ModificationChain n A} (e : C ≅ D) (V : X.Opens) (g : Y ⟶ X)
    {B : Fin k → Y.Opens} (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) :
    (ofIso e V).pullback g h h = ofIso ((ModificationChain.pullback g h).mapIso e) (g ⁻¹ᵁ V) := by
  ext j : 3
  have hj : pullbackOpenHom g le_rfl ((ofIso e V).app j).hom =
      (FiniteLocallyFreeSheaf.pullback (ι (g ⁻¹ᵁ V))).map
        ((FiniteLocallyFreeSheaf.pullback g).map (e.hom.app j)) := by simp
  exact ((ofIso e V).pullback_app_hom g h h j).trans <| hj.trans
    (ofIso_app_hom ((ModificationChain.pullback g h).mapIso e) (g ⁻¹ᵁ V) j).symm

@[simp] lemma pullback_refl (V : X.Opens) (C : ModificationChain n A) (g : Y ⟶ X)
    {B : Fin k → Y.Opens} (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) :
    (refl V C).pullback g h h = refl (g ⁻¹ᵁ V) ((ModificationChain.pullback g h).obj C) := by
  ext j : 3
  exact ((refl V C).pullback_app_hom g h h j).trans (pullbackOpenHom_id g le_rfl _)

@[simp] lemma pullback_symm (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) :
    e.symm.pullback g h' h = (e.pullback g h h').symm := by
  ext j : 3
  exact (e.symm.pullback_app_hom g h' h j).trans (e.pullback_app_inv g h h' j).symm

/-- Pullback commutes with composition. This is not a `simp` lemma: the left-hand side does not
determine the opens `B'_j` on which the modifications of the pullback of `D` are defined. -/
lemma pullback_trans (e : IsoOver V C D) (e' : IsoOver V D E)
    (hA : ∀ j, V ⊓ A j ⊓ A'' j ≤ A' j) (g : Y ⟶ X) {B B' B'' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) (h'' : ∀ j, B'' j ≤ g ⁻¹ᵁ A'' j)
    (hB : ∀ j, g ⁻¹ᵁ V ⊓ B j ⊓ B'' j ≤ B' j) :
    (e.trans e' hA).pullback g h h'' = (e.pullback g h h').trans (e'.pullback g h' h'') hB := by
  ext j : 3
  exact ((e.trans e' hA).pullback_app_hom g h h'' j).trans (pullbackOpenHom_comp g le_rfl _ _)

@[simp] lemma pullback_mono (e : IsoOver V C D) (hV : V' ≤ V) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) :
    (e.mono hV).pullback g h h' = (e.pullback g h h').mono (g.preimage_mono hV) := by
  ext j : 3
  have hj : pullbackOpenHom g le_rfl ((e.mono hV).app j).hom =
      restrictOpenHom (g.preimage_mono hV) (pullbackOpenHom g le_rfl (e.app j).hom) := by simp
  exact ((e.mono hV).pullback_app_hom g h h' j).trans hj

-- The next two lemmas are not `simp` lemmas, since `simp` first rewrites by `mono_app`.

/-- The components of the pullback along `g`, restricted to an open `W ≤ g⁻¹ V`, are the pullbacks
of the components to `W`. -/
lemma mono_pullback_app_hom (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) {W : Y.Opens} (hW : W ≤ g ⁻¹ᵁ V)
    (j : Fin (k + 1)) :
    (((e.pullback g h h').mono hW).app j).hom = pullbackOpenHom g hW (e.app j).hom :=
  (congrArg Iso.hom (mono_app _ hW j)).trans <|
    (congrArg (restrictOpenHom hW) (e.pullback_app_hom g h h' j)).trans
      (restrictOpenHom_pullbackOpenHom g hW le_rfl _)

/-- The inverses of the components of the pullback along `g`, restricted to an open `W ≤ g⁻¹ V`, are
the pullbacks of the inverses of the components to `W`. -/
lemma mono_pullback_app_inv (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) {W : Y.Opens} (hW : W ≤ g ⁻¹ᵁ V)
    (j : Fin (k + 1)) :
    (((e.pullback g h h').mono hW).app j).inv = pullbackOpenHom g hW (e.app j).inv :=
  (congrArg (fun e' ↦ (IsoOver.app e' j).hom)
    ((mono_symm _ hW).symm.trans (congrArg (·.mono hW) (e.pullback_symm g h h').symm))).trans
      (e.symm.mono_pullback_app_hom g h' h hW j)

/-- **Isomorphisms over opens glue.** If `W` is the union of `V` and `V'`, isomorphisms between
`C` and `D` over `V` and over `V'` which agree over `V ⊓ V'` are the restrictions of a unique
isomorphism over `W`. -/
theorem existsUnique_mono_eq (hV : V ≤ W) (hV' : V' ≤ W) (hW : W ≤ V ⊔ V') (e : IsoOver V C D)
    (e' : IsoOver V' C D) (h : e.mono (inf_le_left : V ⊓ V' ≤ V) = e'.mono inf_le_right) :
    ∃! r : IsoOver W C D, r.mono hV = e ∧ r.mono hV' = e' := by
  choose r hr hr' using fun j ↦ exists_iso_restrictOpenHom_eq hV hV' hW (e.app j) (e'.app j)
    congr((($h).app j).hom)
  refine ⟨⟨r, fun j Z hZ hA hA' ↦ ?_⟩, ⟨?_, ?_⟩, fun s hs ↦ ?_⟩
  · refine restrictOpenHom_ext (V := V ⊓ Z) (V' := V' ⊓ Z) inf_le_right inf_le_right
      (by rw [← inf_sup_right]; exact le_inf (hZ.trans hW) le_rfl) ?_ ?_
    · have h₁ (i) : restrictOpenHom (inf_le_right.trans hZ : V ⊓ Z ≤ W) (r i).hom =
          restrictOpenHom inf_le_left (e.app i).hom := by rw [← hr, restrictOpenHom_trans]
      simpa only [restrictOpenHom_comp, restrictOpenHom_trans, h₁] using
        e.comm j inf_le_left (inf_le_right.trans hA) (inf_le_right.trans hA')
    · have h₁ (i) : restrictOpenHom (inf_le_right.trans hZ : V' ⊓ Z ≤ W) (r i).hom =
          restrictOpenHom inf_le_left (e'.app i).hom := by rw [← hr', restrictOpenHom_trans]
      simpa only [restrictOpenHom_comp, restrictOpenHom_trans, h₁] using
        e'.comm j inf_le_left (inf_le_right.trans hA) (inf_le_right.trans hA')
  · ext j : 3; exact hr j
  · ext j : 3; exact hr' j
  · ext j : 3
    refine restrictOpenHom_ext hV hV' hW ?_ ?_
    · exact congr(($(hs.1).app j).hom).trans (hr j).symm
    · exact congr(($(hs.2).app j).hom).trans (hr' j).symm

end IsoOver

/-- An isomorphism over the whole of `X` between chains with modifications over the same opens is
an isomorphism of chains. -/
def isoOverTopEquiv {C D : ModificationChain n U} : IsoOver ⊤ C D ≃ (C ≅ D) where
  toFun e := isoMk (fun j ↦ (FiniteLocallyFreeSheaf.pullback (ι ⊤)).preimageIso (e.app j))
    fun j ↦ by
      have h := e.comm j (W := U j) le_top le_rfl le_rfl
      simp only [restrictOpenHom_rfl] at h
      simpa only [← restrictOpenHom_map (le_top : U j ≤ ⊤), Functor.preimageIso_hom,
        Functor.map_preimage] using h
  invFun e := .ofIso e ⊤
  left_inv e := by ext j : 3; simp
  right_inv e := by ext j : 2; simp

@[simp] lemma isoOverTopEquiv_symm_apply {C D : ModificationChain n U} (e : C ≅ D) :
    isoOverTopEquiv.symm e = .ofIso e ⊤ := (rfl)

@[simp] lemma isoOverTopEquiv_ofIso {C D : ModificationChain n U} (e : C ≅ D) :
    isoOverTopEquiv (.ofIso e ⊤) = e := isoOverTopEquiv.apply_symm_apply e

/-- The isomorphism of chains given by an isomorphism `e` over the whole of `X` restricts to `e` on
every open. -/
@[simp] lemma pullback_map_isoOverTopEquiv_hom_app {C D : ModificationChain n U}
    (e : IsoOver ⊤ C D) (V : X.Opens) (j : Fin (k + 1)) :
    (FiniteLocallyFreeSheaf.pullback (ι V)).map ((isoOverTopEquiv e).hom.app j) =
      restrictOpenHom le_top (e.app j).hom := by
  obtain ⟨e, rfl⟩ := isoOverTopEquiv.symm.surjective e
  simp

@[simp] lemma pullback_map_isoOverTopEquiv_inv_app {C D : ModificationChain n U}
    (e : IsoOver ⊤ C D) (V : X.Opens) (j : Fin (k + 1)) :
    (FiniteLocallyFreeSheaf.pullback (ι V)).map ((isoOverTopEquiv e).inv.app j) =
      restrictOpenHom le_top (e.app j).inv := by
  obtain ⟨e, rfl⟩ := isoOverTopEquiv.symm.surjective e
  simp

@[simp] lemma isoOverTopEquiv_refl (C : ModificationChain n U) :
    isoOverTopEquiv (.refl ⊤ C) = Iso.refl C := by
  rw [← IsoOver.ofIso_refl, isoOverTopEquiv_ofIso]

@[simp] lemma isoOverTopEquiv_symm {C D : ModificationChain n U} (e : IsoOver ⊤ C D) :
    isoOverTopEquiv e.symm = (isoOverTopEquiv e).symm := by
  obtain ⟨e, rfl⟩ := isoOverTopEquiv.symm.surjective e
  simp [← IsoOver.ofIso_symm]

@[simp] lemma isoOverTopEquiv_trans {C D E : ModificationChain n U} (e : IsoOver ⊤ C D)
    (e' : IsoOver ⊤ D E) :
    isoOverTopEquiv (e.trans e' fun _ ↦ inf_le_right) =
      isoOverTopEquiv e ≪≫ isoOverTopEquiv e' := by
  obtain ⟨e, rfl⟩ := isoOverTopEquiv.symm.surjective e
  obtain ⟨e', rfl⟩ := isoOverTopEquiv.symm.surjective e'
  simp [← IsoOver.ofIso_trans]

/-- **Chains of modifications glue along two opens.** Let `V` and `V'` cover `X`, let `C` and `D`
be chains with modifications defined over `V ⊓ U_j` and over `V' ⊓ U_j` respectively, and let `e` be
an isomorphism between them over `V ⊓ V'`. Then there is a chain with modifications defined over the
`U_j` which is isomorphic to `C` over `V` and to `D` over `V'`, compatibly with `e`. -/
theorem exists_glue (hV : V ⊔ V' = ⊤) (hA : ∀ j, V ⊓ U j ≤ A j) (hA' : ∀ j, V' ⊓ U j ≤ A' j)
    (e : IsoOver (V ⊓ V') C D) :
    ∃ (G : ModificationChain n U) (s : IsoOver V G C) (t : IsoOver V' G D),
      ∀ j, restrictOpenHom inf_le_left (s.app j).hom ≫ (e.app j).hom =
        restrictOpenHom inf_le_right (t.app j).hom := by
  choose G s t hst using fun j ↦
    FixedRank.exists_glue_of_sup_eq_top hV (C.bundle j) (D.bundle j) (e.app j)
  have hcover (j) : U j ≤ V ⊓ U j ⊔ V' ⊓ U j := by rw [← inf_sup_right, hV, top_inf_eq]
  -- The modifications of `C` and `D`, transported to the glued bundles, agree over `V ⊓ V'`.
  choose m hm hm' using fun j ↦ exists_iso_restrictOpenHom_eq inf_le_right inf_le_right (hcover j)
    (asIso (restrictOpenHom inf_le_left (s j.castSucc).hom) ≪≫
      asIso (restrictOpenHom (hA j) (C.modification j).hom) ≪≫
      (asIso (restrictOpenHom inf_le_left (s j.succ).hom)).symm)
    (asIso (restrictOpenHom inf_le_left (t j.castSucc).hom) ≪≫
      asIso (restrictOpenHom (hA' j) (D.modification j).hom) ≪≫
      (asIso (restrictOpenHom inf_le_left (t j.succ).hom)).symm) (by
      have hW : (V ⊓ U j) ⊓ (V' ⊓ U j) ≤ V ⊓ V' := inf_le_inf inf_le_left inf_le_left
      have h (i) := congrArg (restrictOpenHom hW) (hst i)
      simp only [restrictOpenHom_comp, restrictOpenHom_trans] at h
      simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, restrictOpenHom_comp,
        restrictOpenHom_trans, restrictOpenHom_inv, ← h, Category.assoc, IsIso.inv_comp,
        ← e.comm_assoc j hW (inf_le_left.trans (hA j)) (inf_le_right.trans (hA' j)),
        IsIso.hom_inv_id_assoc])
  exact ⟨⟨G, m⟩,
    .mkOfLE (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_right) hA (fun _ ↦ inf_le_left) s
      fun j ↦ by simp [hm],
    .mkOfLE (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_right) hA' (fun _ ↦ inf_le_left) t
      fun j ↦ by simp [hm'], hst⟩

end ModificationChain
end
end TauCeti.AlgebraicGeometry
