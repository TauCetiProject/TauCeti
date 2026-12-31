/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Basic
import TauCeti.CategoryTheory.CommSq

/-!
# Pullback and base change of the partial Frobenius of global shtukas

Global shtukas are pulled back along morphisms `Φ : S' × X' ⟶ S × X` that commute with the maps
`Frob_{S'} × id_{X'}` and `Frob_S × id_X` (`TauCeti.AlgebraicGeometry.GlobalShtuka.pullback`). The
partial Frobenius of global shtukas commutes with this pullback. We state the case of base change
along a morphism `φ : S' ⟶ S` of schemes over the finite field separately. This compatibility is
needed to assemble the partial Frobenius functors over the various `S` into a morphism of moduli
stacks of shtukas. That morphism is not constructed here. The case of the restriction to a finite
subscheme of `X` is used in `TauCeti/AlgebraicGeometry/Shtuka/Global/PartialFrobenius/Level.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobeniusPullback`: the partial Frobenius commutes
  with pullback;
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
open FiniteLocallyFreeSheaf (frobeniusBaseChangeIso frobeniusBaseChangeIso_def
  pullbackCompIsoOfCommSq)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))}
  {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J] [Fintype J'] {m n : ℕ}
  {ha : Nat.card k = p ^ a}
  {c : I → Fin (m + 1)} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin (m + 1)} {x' : I' → (S ⟶ Over.mk f)}
  {d : J → Fin (m + 1)} {d' : J' → Fin (m + 1)}

section Pullback

variable {y : J → (S' ⟶ Over.mk f')} {y' : J' → (S' ⟶ Over.mk f')}
  (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
  (hΦ : Scheme.partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
    Φ ≫ Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
  (hc : ∀ j, legsCompl d y j ≤ Φ ⁻¹ᵁ legsCompl c x j)

/-! In this section, the bundles, modifications and morphisms of the pullback of a shtuka are
matched with the pullbacks of the given ones by unfolding `GlobalShtuka.pullback`. The lemmas
`pullback_obj_chain`, `ModificationChain.pullback_obj_modification_hom` and `pullback_map_hom_hom`
state these equations. Rewriting with them is not possible here, because the types of the morphisms
concerned contain the bundles of the pullback. -/

/-- The isomorphism closing the rotated chain is compatible with pullback along a morphism `Φ` that
commutes with the partial Frobenius maps. -/
theorem pullback_obj_closingIso_hom (E : GlobalShtuka ha c n x) {W : (pullback S.hom f).Opens}
    {W' : (pullback S'.hom f').Opens} (hW) (hW') (hWW' : W' ≤ Φ ⁻¹ᵁ W) :
    (((GlobalShtuka.pullback Φ hΦ hc).obj E).closingIso (W := W') hW').hom =
      pullbackOpenHom _ hWW' (E.closingIso (W := W) hW).hom ≫
        (FiniteLocallyFreeSheaf.pullback W'.ι).map
          ((pullbackCompIsoOfCommSq ⟨hΦ⟩).inv.app (E.chain.bundle 1).obj) := by
  -- The three factors of the pullback of `closingIso` are compared one by one.
  have h₀ : ((GlobalShtuka.pullback Φ hΦ hc).obj E).frobeniusIso.inv =
      (FiniteLocallyFreeSheaf.pullback Φ).map E.frobeniusIso.inv ≫
        (pullbackCompIsoOfCommSq ⟨hΦ⟩).inv.app (E.chain.bundle 0).obj := by
    rw [pullback_obj_frobeniusIso, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv]
  have h₁ := pullbackOpenHom_comp Φ hWW'
    ((FiniteLocallyFreeSheaf.pullback W.ι).map E.frobeniusIso.inv)
    (pullbackOpenHom _ hW (E.chain.modification 0).hom)
  rw [pullbackOpenHom_map] at h₁
  have h₂ := CommSq.pullbackOpenHom_pullbackOpenHom ⟨hΦ.symm⟩ hW (hc 0) hW' hWW'
    (E.chain.modification 0).hom
  rw [closingIso_hom, closingIso_hom, h₀]
  -- Paste the square of `h₁` with the one obtained from `h₂` by inverting the comparison. By
  -- definition, `h₂` contains the first modification of the pullback.
  exact (CommSq.vert_comp_w_of_eq ((Category.comp_id _).trans h₁)
    ((Iso.inv_comp_eq ((FiniteLocallyFreeSheaf.pullback W'.ι).mapIso
      ((pullbackCompIsoOfCommSq ⟨hΦ⟩).app (E.chain.bundle 0).obj))).2 h₂).symm
    (Category.id_comp _) (Functor.map_comp _ _ _).symm).symm

variable (hc' : ∀ j, legsCompl d' y' j ≤ Φ ⁻¹ᵁ legsCompl c' x' j)
  (h : IsPartialFrobeniusAdmissible ha c x c' x') (h' : IsPartialFrobeniusAdmissible ha d y d' y')

/-- The object part of `partialFrobeniusPullback`. -/
private def partialFrobeniusPullbackObjIso (E : GlobalShtuka ha c n x) :
    (GlobalShtuka.pullback Φ hΦ hc').obj ((partialFrobenius h).obj E) ≅
      (partialFrobenius h').obj ((GlobalShtuka.pullback Φ hΦ hc).obj E) :=
  isoPartialFrobeniusObjMk
    (fun j ↦ (FiniteLocallyFreeSheaf.pullback Φ).mapIso (partialFrobeniusCastSuccIso h E j))
    ((FiniteLocallyFreeSheaf.pullback Φ).mapIso (partialFrobeniusLastIso h E) ≪≫
      (pullbackCompIsoOfCommSq ⟨hΦ⟩).symm.app _)
    (fun j ↦ (CommSq.pullbackOpenHom Φ (hc' j.castSucc)
      ⟨partialFrobenius_obj_modification_castSucc h E j⟩).w.trans (congrArg (_ ≫ ·)
        ((pullbackOpenHom_restrictOpenHom _ _ _ _).trans
          (restrictOpenHom_pullbackOpenHom _ _ _ _).symm)))
    (by
      rw [pullback_obj_closingIso_hom Φ hΦ hc E h.last_le h'.last_le (hc' (Fin.last m))]
      exact CommSq.vert_comp_w_of_eq (CommSq.pullbackOpenHom Φ
        (hc' (Fin.last m)) ⟨partialFrobenius_obj_modification_last h E⟩).w
          (Category.id_comp _).symm (Functor.map_comp _ _ _).symm (Category.comp_id _))
    (by
      -- The bundles of a pullback are the pullbacks of the given bundles by definition.
      have h₀ : ((pullbackCompIsoOfCommSq ⟨hΦ⟩).hom.app _ ≫
          (FiniteLocallyFreeSheaf.pullback Φ).map ((partialFrobenius h).obj E).frobeniusIso.hom) ≫
          (FiniteLocallyFreeSheaf.pullback Φ).map (partialFrobeniusLastIso h E).hom ≫
            (pullbackCompIsoOfCommSq ⟨hΦ⟩).inv.app _ =
          (FiniteLocallyFreeSheaf.frobeniusTwist f' S' ha).map
            ((FiniteLocallyFreeSheaf.pullback Φ).map
              (partialFrobeniusCastSuccIso h E 0).hom) := by
        rw [Category.assoc, ← Functor.map_comp_assoc, partialFrobenius_obj_frobeniusIso_hom]
        exact NatIso.naturality_2 (pullbackCompIsoOfCommSq ⟨hΦ⟩) _
      rw [pullback_obj_frobeniusIso]
      exact h₀)

private theorem partialFrobeniusPullbackObjIso_naturality {E F : GlobalShtuka ha c n x}
    (g : E ⟶ F) :
    (GlobalShtuka.pullback Φ hΦ hc').map ((partialFrobenius h).map g) ≫
        (partialFrobeniusPullbackObjIso Φ hΦ hc hc' h h' F).hom =
      (partialFrobeniusPullbackObjIso Φ hΦ hc hc' h h' E).hom ≫
        (partialFrobenius h').map ((GlobalShtuka.pullback Φ hΦ hc).map g) :=
  comp_isoPartialFrobeniusObjMk_hom _ _ _ _ _ _ _ _ _ _
    fun j ↦ ((CommSq.mk (partialFrobenius_map_hom_hom_app_castSucc h g j)).map
      (FiniteLocallyFreeSheaf.pullback Φ)).w

/-- **The partial Frobenius commutes with pullback** along a morphism `Φ : S' × X' ⟶ S × X` that
commutes with `Frob × id`. On the bundles of the shtuka the isomorphism is the identity, and on the
last bundle `E₁^τ` it is the comparison `pullbackCompIsoOfCommSq` of the Frobenius twist with the
pullback. -/
def partialFrobeniusPullback :
    partialFrobenius (n := n) h ⋙ GlobalShtuka.pullback Φ hΦ hc' ≅
      GlobalShtuka.pullback Φ hΦ hc ⋙ partialFrobenius h' :=
  NatIso.ofComponents (partialFrobeniusPullbackObjIso Φ hΦ hc hc' h h')
    fun g ↦ partialFrobeniusPullbackObjIso_naturality Φ hΦ hc hc' h h' g

@[reassoc (attr := simp)]
theorem partialFrobeniusPullback_hom_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((partialFrobeniusPullback Φ hΦ hc hc' h h').hom.app E).hom.hom.app j.castSucc ≫
        (partialFrobeniusCastSuccIso h' ((GlobalShtuka.pullback Φ hΦ hc).obj E) j).hom =
      (FiniteLocallyFreeSheaf.pullback Φ).map (partialFrobeniusCastSuccIso h E j).hom :=
  (Iso.eq_comp_inv _).1 (isoPartialFrobeniusObjMk_hom_app_castSucc ..)

@[reassoc (attr := simp)]
theorem partialFrobeniusPullback_hom_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusPullback Φ hΦ hc hc' h h').hom.app E).hom.hom.app (Fin.last (m + 1)) ≫
        (partialFrobeniusLastIso h' ((GlobalShtuka.pullback Φ hΦ hc).obj E)).hom =
      (FiniteLocallyFreeSheaf.pullback Φ).map (partialFrobeniusLastIso h E).hom ≫
        (pullbackCompIsoOfCommSq ⟨hΦ⟩).inv.app (E.chain.bundle 1).obj :=
  (Iso.eq_comp_inv _).1 (isoPartialFrobeniusObjMk_hom_app_last ..)

-- The reassociated forms of this lemma and the next one are not simp lemmas: `simp` proves them
-- from the lemmas themselves, and the `simpNF` linter rejects them.
@[simp, reassoc]
theorem partialFrobeniusPullback_inv_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((partialFrobeniusPullback Φ hΦ hc hc' h h').inv.app E).hom.hom.app j.castSucc ≫
        (FiniteLocallyFreeSheaf.pullback Φ).map (partialFrobeniusCastSuccIso h E j).hom =
      (partialFrobeniusCastSuccIso h' ((GlobalShtuka.pullback Φ hΦ hc).obj E) j).hom :=
  (Iso.eq_comp_inv ((FiniteLocallyFreeSheaf.pullback Φ).mapIso
    (partialFrobeniusCastSuccIso h E j))).1 (isoPartialFrobeniusObjMk_inv_app_castSucc ..)

@[simp, reassoc]
theorem partialFrobeniusPullback_inv_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusPullback Φ hΦ hc hc' h h').inv.app E).hom.hom.app (Fin.last (m + 1)) ≫
        (FiniteLocallyFreeSheaf.pullback Φ).map (partialFrobeniusLastIso h E).hom =
      (partialFrobeniusLastIso h' ((GlobalShtuka.pullback Φ hΦ hc).obj E)).hom ≫
        (pullbackCompIsoOfCommSq ⟨hΦ⟩).hom.app (E.chain.bundle 1).obj :=
  (Iso.eq_comp_inv ((FiniteLocallyFreeSheaf.pullback Φ).mapIso
    (partialFrobeniusLastIso h E))).1
      ((isoPartialFrobeniusObjMk_inv_app_last ..).trans (Category.assoc _ _ _).symm)

end Pullback

section BaseChange

variable {y : J → (S' ⟶ Over.mk f)} {y' : J' → (S' ⟶ Over.mk f)} (φ : S' ⟶ S)
  (hφ : ∀ j, legsCompl d y j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
  (hφ' : ∀ j, legsCompl d' y' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c' x' j)
  (h : IsPartialFrobeniusAdmissible ha c x c' x') (h' : IsPartialFrobeniusAdmissible ha d y d' y')

/-- **The partial Frobenius commutes with base change** along a morphism `φ : S' ⟶ S`. This is
`partialFrobeniusPullback` for `Φ = φ × id_X`. On the bundles of the shtuka the isomorphism is the
identity, and on the last bundle `E₁^τ` it is the comparison `frobeniusBaseChangeIso` of the
Frobenius twist with base change. -/
def partialFrobeniusBaseChange :
    partialFrobenius (n := n) h ⋙ baseChange φ hφ' ≅ baseChange φ hφ ⋙ partialFrobenius h' :=
  partialFrobeniusPullback (baseChangeMap f φ) (partialFrobenius_comp_baseChangeMap ha φ) hφ hφ' h
    h'

/-! By definition, base change along `φ` is pullback along `φ × id_X`, so the components of
`partialFrobeniusBaseChange` are those of `partialFrobeniusPullback`. -/

@[reassoc (attr := simp)]
theorem partialFrobeniusBaseChange_hom_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((partialFrobeniusBaseChange φ hφ hφ' h h').hom.app E).hom.hom.app j.castSucc ≫
        (partialFrobeniusCastSuccIso h' ((baseChange φ hφ).obj E) j).hom =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map
        (partialFrobeniusCastSuccIso h E j).hom :=
  partialFrobeniusPullback_hom_app_hom_hom_app_castSucc _ _ hφ hφ' h h' E j

@[reassoc (attr := simp)]
theorem partialFrobeniusBaseChange_hom_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusBaseChange φ hφ hφ' h h').hom.app E).hom.hom.app (Fin.last (m + 1)) ≫
        (partialFrobeniusLastIso h' ((baseChange φ hφ).obj E)).hom =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map (partialFrobeniusLastIso h E).hom ≫
        (frobeniusBaseChangeIso f ha φ).inv.app (E.chain.bundle 1).obj := by
  rw [frobeniusBaseChangeIso_def]
  exact partialFrobeniusPullback_hom_app_hom_hom_app_last _ _ hφ hφ' h h' E

-- As for `partialFrobeniusPullback`, the reassociated forms of the next two lemmas are not simp
-- lemmas.
@[simp, reassoc]
theorem partialFrobeniusBaseChange_inv_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((partialFrobeniusBaseChange φ hφ hφ' h h').inv.app E).hom.hom.app j.castSucc ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map
          (partialFrobeniusCastSuccIso h E j).hom =
      (partialFrobeniusCastSuccIso h' ((baseChange φ hφ).obj E) j).hom :=
  partialFrobeniusPullback_inv_app_hom_hom_app_castSucc _ _ hφ hφ' h h' E j

@[simp, reassoc]
theorem partialFrobeniusBaseChange_inv_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusBaseChange φ hφ hφ' h h').inv.app E).hom.hom.app (Fin.last (m + 1)) ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map
          (partialFrobeniusLastIso h E).hom =
      (partialFrobeniusLastIso h' ((baseChange φ hφ).obj E)).hom ≫
        (frobeniusBaseChangeIso f ha φ).hom.app (E.chain.bundle 1).obj := by
  rw [frobeniusBaseChangeIso_def]
  exact partialFrobeniusPullback_inv_app_hom_hom_app_last _ _ hφ hφ' h h' E

end BaseChange

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
