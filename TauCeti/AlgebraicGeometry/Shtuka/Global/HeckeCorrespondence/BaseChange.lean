/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.HeckeCorrespondence.Map

/-!
# Base change of Hecke correspondences on global shtukas

Let `X` be a scheme over a finite field `k`, in the applications a smooth projective curve, and let
`U` be an open of `X`, in the applications the complement of a finite set `T` of closed points. The
base change of global shtukas along a morphism `S' ⟶ S` acts on modifications along `T`, and so on
the Hecke correspondence for `U`.

We show that base change along the identity is the identity, and that base change along a composite
is the composite of the base changes. Base change commutes with the composition of modifications,
with restriction to a smaller open, and with the identity modifications, by the general results of
`TauCeti/AlgebraicGeometry/Shtuka/Global/HeckeCorrespondence/Map.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.baseChange`: the base change of Hecke
  correspondences;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.baseChangeId`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.baseChangeComp`: base change along the
  identity and along a composite.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Construction 2.20.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))} {m : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ}

variable {S' : Over (Spec (.of k))} {I J : Type*} [Fintype I] [Fintype J]
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {d : J → Fin m} {y : J → (S' ⟶ Over.mk f)}

/-- The base change of the Hecke correspondence for `U` along `φ : S' ⟶ S`. It sends a modification
`E ⤳ F` over `U` to the pulled back modification between the pullbacks of `E` and `F`. -/
abbrev baseChange (φ : S' ⟶ S)
    (h : ∀ j, legsCompl d y j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j) (U : X.Opens) :
    HeckeCorrespondence ha c n x U ⥤ HeckeCorrespondence ha d n y U :=
  map (.baseChange φ h) U

section Id

variable (ha c n x) (U : X.Opens)

/-- The base change of the Hecke correspondence along the identity of `S` is the identity
functor. -/
def baseChangeId : baseChange (𝟙 S) (fun _ ↦ by simp) U ≅ 𝟭 (HeckeCorrespondence ha c n x U) :=
  mapIso (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫ GlobalShtuka.restrictRefl)
    baseChangeId_naturality_isoOver ≪≫ mapId ha n c x U

variable {ha c n x U} (E : HeckeCorrespondence ha c n x U)

/-! The components of `mapId` and `mapComp` are identities of objects which agree with those of the
neighbouring morphisms only by unfolding the functors, so they are cancelled by terms. -/

@[simp] theorem baseChangeId_hom_app_left :
    ((baseChangeId ha n c x U).hom.app E).left =
      (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫
        GlobalShtuka.restrictRefl).core.hom.app E.left := by
  simp only [baseChangeId, Iso.trans_hom, NatTrans.comp_app, Comma.comp_left,
    mapIso_hom_app_left, mapId_hom_app_left]
  exact Category.comp_id _

@[simp] theorem baseChangeId_hom_app_right :
    ((baseChangeId ha n c x U).hom.app E).right =
      (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫
        GlobalShtuka.restrictRefl).core.hom.app E.right := by
  simp only [baseChangeId, Iso.trans_hom, NatTrans.comp_app, Comma.comp_right,
    mapIso_hom_app_right, mapId_hom_app_right]
  exact Category.comp_id _

@[simp] theorem baseChangeId_inv_app_left :
    ((baseChangeId ha n c x U).inv.app E).left =
      (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫
        GlobalShtuka.restrictRefl).core.inv.app E.left := by
  simp only [baseChangeId, Iso.trans_inv, NatTrans.comp_app, Comma.comp_left,
    mapIso_inv_app_left, mapId_inv_app_left]
  exact Category.id_comp _

@[simp] theorem baseChangeId_inv_app_right :
    ((baseChangeId ha n c x U).inv.app E).right =
      (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫
        GlobalShtuka.restrictRefl).core.inv.app E.right := by
  simp only [baseChangeId, Iso.trans_inv, NatTrans.comp_app, Comma.comp_right,
    mapIso_inv_app_right, mapId_inv_app_right]
  exact Category.id_comp _

end Id

section Comp

variable {S'' : Over (Spec (.of k))} {K : Type*} [Fintype K] {d' : K → Fin m}
  {z : K → (S'' ⟶ Over.mk f)} (ψ : S'' ⟶ S') (φ : S' ⟶ S)
  (h : ∀ j, legsCompl d y j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
  (h' : ∀ j, legsCompl d' z j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl d y j) (U : X.Opens)

/-- The base change of the Hecke correspondence along `φ` and then along `ψ` is its base change
along `ψ ≫ φ`. -/
def baseChangeComp :
    baseChange (ha := ha) (n := n) φ h U ⋙ baseChange ψ h' U ≅ baseChange (ψ ≫ φ) (fun j ↦
      ((h' j).trans ((baseChangeMap f ψ).preimage_mono (h j))).trans_eq
        (by rw [baseChangeMap_comp, Scheme.Hom.comp_preimage])) U :=
  (mapComp _ _ U).symm ≪≫ mapIso (GlobalShtuka.baseChangeComp ψ φ h h')
    (baseChangeComp_naturality_isoOver ψ φ h h')

variable {U} (E : HeckeCorrespondence ha c n x U)

@[simp] theorem baseChangeComp_hom_app_left :
    ((baseChangeComp ψ φ h h' U).hom.app E).left =
      (GlobalShtuka.baseChangeComp ψ φ h h').core.hom.app E.left := by
  simp only [baseChangeComp, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Comma.comp_left,
    mapComp_inv_app_left, mapIso_hom_app_left]
  exact Category.id_comp _

@[simp] theorem baseChangeComp_hom_app_right :
    ((baseChangeComp ψ φ h h' U).hom.app E).right =
      (GlobalShtuka.baseChangeComp ψ φ h h').core.hom.app E.right := by
  simp only [baseChangeComp, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Comma.comp_right,
    mapComp_inv_app_right, mapIso_hom_app_right]
  exact Category.id_comp _

@[simp] theorem baseChangeComp_inv_app_left :
    ((baseChangeComp ψ φ h h' U).inv.app E).left =
      (GlobalShtuka.baseChangeComp ψ φ h h').core.inv.app E.left := by
  simp only [baseChangeComp, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Comma.comp_left,
    mapComp_hom_app_left, mapIso_inv_app_left]
  exact Category.comp_id _

@[simp] theorem baseChangeComp_inv_app_right :
    ((baseChangeComp ψ φ h h' U).inv.app E).right =
      (GlobalShtuka.baseChangeComp ψ φ h h').core.inv.app E.right := by
  simp only [baseChangeComp, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Comma.comp_right,
    mapComp_hom_app_right, mapIso_inv_app_right]
  exact Category.comp_id _

end Comp

end
end TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence
