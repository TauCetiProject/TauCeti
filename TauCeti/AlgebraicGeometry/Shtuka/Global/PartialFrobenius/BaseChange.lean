/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Basic

/-!
# Base change of the partial Frobenius of global shtukas

The partial Frobenius of global shtukas commutes with base change along a morphism `φ : S' ⟶ S` of
schemes over the finite field. So the partial Frobenius functors over the various `S` are the values
of one morphism between the moduli problems of shtukas, lying over the Frobenius in the coordinates
of the first block of legs.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobeniusBaseChange`: the partial Frobenius
  commutes with base change.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 3.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Hom (pullbackOpenHom pullbackOpenHom_comp pullbackOpenHom_map
  pullbackOpenHom_restrictOpenHom restrictOpenHom_pullbackOpenHom)
open FiniteLocallyFreeSheaf (frobeniusBaseChangeIso
  pullbackOpenHom_partialFrobenius_pullbackOpenHom_baseChangeMap)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' : Over (Spec (.of k))}
  {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J] [Fintype J'] {m n : ℕ}
  {ha : Nat.card k = p ^ a}
  {c : I → Fin (m + 1)} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin (m + 1)} {x' : I' → (S ⟶ Over.mk f)}
  {d : J → Fin (m + 1)} {y : J → (S' ⟶ Over.mk f)}
  {d' : J' → Fin (m + 1)} {y' : J' → (S' ⟶ Over.mk f)}

/-! The following lemmas record how the squares below are pasted. They are stated in general
categories, since the bundles of a base change agree with those they are compared with only after
unfolding. -/

private theorem comp_eq_of_eq {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {P P' : A} {Q R : B} (u : P ⟶ P') {P'' : A} (e : P'' ≅ P')
    {s : F.obj P'' ⟶ Q} {t : F.obj P ⟶ R} {w : F.obj P' ⟶ R} {v : R ⟶ Q}
    (h₁ : t = F.map u ≫ w) (h₂ : s = F.map e.hom ≫ w ≫ v) :
    F.map (u ≫ e.inv) ≫ s = t ≫ v := by
  rw [h₁, h₂]
  simp

private theorem comp_map_comp_eq {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {P P' P'' : A} {Q R : B} {s : Q ⟶ F.obj P} {v : P ⟶ P'} (z : P' ⟶ P'') {q : Q ⟶ R}
    {t : R ⟶ F.obj P'} (h : s ≫ F.map v = q ≫ t) :
    s ≫ F.map (v ≫ z) = q ≫ t ≫ F.map z := by
  rw [Functor.map_comp, reassoc_of% h]

private theorem map_comp_map_comp {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {P P' P'' : A} {Q R : B} {r : P ⟶ P'} {s : P' ⟶ P''} {t : P ⟶ P''} (u : Q ⟶ F.obj P)
    (v : F.obj P'' ⟶ R) (h : r ≫ s = t) :
    (u ≫ F.map r) ≫ F.map s ≫ v = u ≫ F.map t ≫ v := by
  simp [← h]

/-- The isomorphism closing the rotated chain is compatible with base change along `φ : S' ⟶ S`. -/
theorem closingIso_baseChange_obj_hom (φ : S' ⟶ S)
    (hφ : ∀ j, legsCompl d y j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
    (E : GlobalShtuka ha c n x) {W : (pullback S.hom f).Opens} {W' : (pullback S'.hom f).Opens}
    (hW) (hW') (hWW' : W' ≤ baseChangeMap f φ ⁻¹ᵁ W) :
    (((baseChange φ hφ).obj E).closingIso (W := W') hW').hom =
      pullbackOpenHom _ hWW' (E.closingIso (W := W) hW).hom ≫
        (FiniteLocallyFreeSheaf.pullback W'.ι).map
          ((frobeniusBaseChangeIso f ha φ).inv.app (E.chain.bundle 1).obj) := by
  -- The three factors of the pullback of `closingIso` are compared one by one.
  have h₀ : ((baseChange φ hφ).obj E).frobeniusIso.inv =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map E.frobeniusIso.inv ≫
        (frobeniusBaseChangeIso f ha φ).inv.app (E.chain.bundle 0).obj := by
    rw [baseChange_obj_frobeniusIso]
    rfl
  have h₁ := (pullbackOpenHom_comp (baseChangeMap f φ) hWW'
      ((FiniteLocallyFreeSheaf.pullback W.ι).map E.frobeniusIso.inv)
      (pullbackOpenHom _ hW (E.chain.modification 0).hom)).trans
    (congrArg (· ≫ _) (pullbackOpenHom_map (baseChangeMap f φ) hWW' E.frobeniusIso.inv))
  have h₂ := pullbackOpenHom_partialFrobenius_pullbackOpenHom_baseChangeMap (ha := ha) φ (hφ 0)
    hW' hW hWW' (E.chain.modification 0).hom
  rw [closingIso_hom, closingIso_hom, h₀]
  exact comp_eq_of_eq _ ((frobeniusBaseChangeIso f ha φ).app (E.chain.bundle 0).obj) h₁ h₂

variable (φ : S' ⟶ S)
  (hφ : ∀ j, legsCompl d y j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
  (hφ' : ∀ j, legsCompl d' y' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c' x' j)
  (h : IsLegRotation ha c x c' x') (h' : IsLegRotation ha d y d' y')

/-- The object part of `partialFrobeniusBaseChange`. -/
private def partialFrobeniusBaseChangeObjIso (E : GlobalShtuka ha c n x) :
    (baseChange φ hφ').obj ((partialFrobenius h).obj E) ≅
      (partialFrobenius h').obj ((baseChange φ hφ).obj E) :=
  isoPartialFrobeniusObjMk
    (fun j ↦ (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso
      (partialFrobeniusCastSuccIso h E j))
    ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso (partialFrobeniusLastIso h E) ≪≫
      (frobeniusBaseChangeIso f ha φ).symm.app _)
    (fun j ↦ (CommSq.pullbackOpenHom (baseChangeMap f φ) (hφ' j.castSucc)
      ⟨partialFrobenius_obj_modification_castSucc h E j⟩).w.trans (congrArg (_ ≫ ·)
        ((pullbackOpenHom_restrictOpenHom _ _ _ _).trans
          (restrictOpenHom_pullbackOpenHom _ _ _ _).symm)))
    (by
      rw [closingIso_baseChange_obj_hom φ hφ E h.last_le h'.last_le (hφ' (Fin.last m))]
      exact comp_map_comp_eq _ (CommSq.pullbackOpenHom (baseChangeMap f φ) (hφ' (Fin.last m))
        ⟨partialFrobenius_obj_modification_last h E⟩).w)
    (by
      rw [baseChange_obj_frobeniusIso]
      exact (map_comp_map_comp _ _ (partialFrobenius_obj_frobeniusIso_hom h E)).trans
        (NatIso.naturality_2 (frobeniusBaseChangeIso f ha φ)
          (partialFrobeniusCastSuccIso h E 0).hom))

private theorem partialFrobeniusBaseChangeObjIso_naturality {E F : GlobalShtuka ha c n x}
    (g : E ⟶ F) :
    (baseChange φ hφ').map ((partialFrobenius h).map g) ≫
        (partialFrobeniusBaseChangeObjIso φ hφ hφ' h h' F).hom =
      (partialFrobeniusBaseChangeObjIso φ hφ hφ' h h' E).hom ≫
        (partialFrobenius h').map ((baseChange φ hφ).map g) :=
  comp_isoPartialFrobeniusObjMk_hom _ _ _ _ _ _ _ _ _ _
    (fun j ↦ ((CommSq.mk (partialFrobenius_map_hom_hom_app_castSucc h g j)).map
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ))).w)
    (((CommSq.mk (partialFrobenius_map_hom_hom_app_last h g)).map
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ))).vert_comp
        ⟨(frobeniusBaseChangeIso f ha φ).inv.naturality (g.hom.hom.app 1)⟩).w

/-- **The partial Frobenius commutes with base change** along a morphism `φ : S' ⟶ S`. On the
bundles of the shtuka the isomorphism is the identity, and on the last bundle `E₁^τ` it is the
comparison `frobeniusBaseChangeIso` of the Frobenius twist with base change. -/
def partialFrobeniusBaseChange :
    partialFrobenius (n := n) h ⋙ baseChange φ hφ' ≅ baseChange φ hφ ⋙ partialFrobenius h' :=
  NatIso.ofComponents (partialFrobeniusBaseChangeObjIso φ hφ hφ' h h')
    fun g ↦ partialFrobeniusBaseChangeObjIso_naturality φ hφ hφ' h h' g

@[reassoc (attr := simp)]
theorem partialFrobeniusBaseChange_hom_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((partialFrobeniusBaseChange φ hφ hφ' h h').hom.app E).hom.hom.app j.castSucc ≫
        (partialFrobeniusCastSuccIso h' ((baseChange φ hφ).obj E) j).hom =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map
        (partialFrobeniusCastSuccIso h E j).hom :=
  (Iso.eq_comp_inv _).1 (isoPartialFrobeniusObjMk_hom_app_castSucc ..)

@[reassoc (attr := simp)]
theorem partialFrobeniusBaseChange_hom_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusBaseChange φ hφ hφ' h h').hom.app E).hom.hom.app (Fin.last (m + 1)) ≫
        (partialFrobeniusLastIso h' ((baseChange φ hφ).obj E)).hom =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map (partialFrobeniusLastIso h E).hom ≫
        (frobeniusBaseChangeIso f ha φ).inv.app (E.chain.bundle 1).obj :=
  (Iso.eq_comp_inv _).1 (isoPartialFrobeniusObjMk_hom_app_last ..)

@[simp, reassoc]
theorem partialFrobeniusBaseChange_inv_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((partialFrobeniusBaseChange φ hφ hφ' h h').inv.app E).hom.hom.app j.castSucc ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map
          (partialFrobeniusCastSuccIso h E j).hom =
      (partialFrobeniusCastSuccIso h' ((baseChange φ hφ).obj E) j).hom :=
  (Iso.eq_comp_inv ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso
    (partialFrobeniusCastSuccIso h E j))).1 (isoPartialFrobeniusObjMk_inv_app_castSucc ..)

@[simp, reassoc]
theorem partialFrobeniusBaseChange_inv_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusBaseChange φ hφ hφ' h h').inv.app E).hom.hom.app (Fin.last (m + 1)) ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map
          (partialFrobeniusLastIso h E).hom =
      (partialFrobeniusLastIso h' ((baseChange φ hφ).obj E)).hom ≫
        (frobeniusBaseChangeIso f ha φ).hom.app (E.chain.bundle 1).obj :=
  (Iso.eq_comp_inv ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso
    (partialFrobeniusLastIso h E))).1
      ((isoPartialFrobeniusObjMk_inv_app_last ..).trans (Category.assoc _ _ _).symm)

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
