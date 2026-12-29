/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Basic

/-!
# Appending a bundle to a chain of modifications

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` be a chain of modifications of vector bundles of rank `n` on a scheme `X`.
A bundle `G` with an isomorphism `E_k|_W ≅ G|_W` over an open subscheme `W` extends it to a longer
chain `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k ⤳ G`. This file constructs the extended chain functorially in all the
data. Together with `TauCeti.AlgebraicGeometry.ModificationChain.tail`, which removes the first
bundle, this is what is needed to rotate a chain, as in the partial Frobenius of global shtukas.

The bundles of the extended chain are identified with those of the given chain, and with `G`, by
explicit isomorphisms, and the modifications are described in terms of them.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.snoc`: the extended chain, as a functor;
* `TauCeti.AlgebraicGeometry.ModificationChain.snocCastSuccIso`,
  `TauCeti.AlgebraicGeometry.ModificationChain.snocLastIso`: its bundles;
* `TauCeti.AlgebraicGeometry.ModificationChain.isoSnocObjMk`: isomorphisms to an extended chain.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.ModificationChain

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf (FixedRank)
open FiniteLocallyFreeSheaf.FixedRank (toFiniteLocallyFree)
open Scheme.Opens (ι)

universe u

noncomputable section

variable {X : Scheme.{u}} {n k : ℕ} {C : Type*} [Category* C] {W : Fin (k + 1) → X.Opens}
  (H : C ⥤ ModificationChain n fun j : Fin k ↦ W j.castSucc) (G : C ⥤ FixedRank X n)
  (e : H ⋙ bundleFunctor n _ (Fin.last k) ⋙ toFiniteLocallyFree X n ⋙
      FiniteLocallyFreeSheaf.pullback (ι (W (Fin.last k))) ≅
    G ⋙ toFiniteLocallyFree X n ⋙ FiniteLocallyFreeSheaf.pullback (ι (W (Fin.last k))))

/-- The bundles of `snoc`, as functors. -/
private def snocBundle : Fin (k + 2) → C ⥤ FixedRank X n :=
  Fin.snoc (α := fun _ ↦ C ⥤ FixedRank X n) (fun j ↦ H ⋙ bundleFunctor n _ j) G

private theorem snocBundle_castSucc (j : Fin (k + 1)) :
    snocBundle H G j.castSucc = H ⋙ bundleFunctor n _ j :=
  Fin.snoc_castSucc (α := fun _ ↦ C ⥤ FixedRank X n) _ _ _

private theorem snocBundle_castSucc_succ (j : Fin k) :
    snocBundle H G j.castSucc.succ = H ⋙ bundleFunctor n _ j.succ :=
  snocBundle_castSucc H G j.succ

private theorem snocBundle_last : snocBundle H G (Fin.last (k + 1)) = G :=
  Fin.snoc_last (α := fun _ ↦ C ⥤ FixedRank X n) _ _

/-- The modifications of `snoc`, as natural isomorphisms. -/
private def snocModification (j : Fin (k + 1)) :
    snocBundle H G j.castSucc ⋙ toFiniteLocallyFree X n ⋙
        FiniteLocallyFreeSheaf.pullback (ι (W j)) ≅
      snocBundle H G j.succ ⋙ toFiniteLocallyFree X n ⋙
        FiniteLocallyFreeSheaf.pullback (ι (W j)) :=
  j.lastCases
    (Functor.isoWhiskerRight (eqToIso (snocBundle_castSucc H G _)) _ ≪≫ e ≪≫
      Functor.isoWhiskerRight (eqToIso (snocBundle_last H G).symm) _)
    fun j ↦ Functor.isoWhiskerRight (eqToIso (snocBundle_castSucc H G _)) _ ≪≫
      Functor.isoWhiskerLeft H (modificationIso n (fun j : Fin k ↦ W j.castSucc) j) ≪≫
        Functor.isoWhiskerRight (eqToIso (snocBundle_castSucc_succ H G j).symm)
          (toFiniteLocallyFree X n ⋙ FiniteLocallyFreeSheaf.pullback (ι (W j.castSucc)))

/-- **Appending a bundle to a chain of modifications.** Given a functor `H` to chains
`E₀ ⤳ ⋯ ⤳ E_k`, a functor `G` to vector bundles of rank `n`, and a natural isomorphism
`E_k|_{W_k} ≅ G|_{W_k}`, this is the functor to the chains `E₀ ⤳ ⋯ ⤳ E_k ⤳ G`. -/
def snoc : C ⥤ ModificationChain n W :=
  lift (snocBundle H G) (snocModification H G e)

/-- The first `k + 1` bundles of the chain extended by `snoc` are those of the given chain. -/
def snocCastSuccIso (A : C) (j : Fin (k + 1)) :
    (((snoc H G e).obj A).bundle j.castSucc).obj ≅ ((H.obj A).bundle j).obj :=
  (Functor.isoWhiskerRight (eqToIso (snocBundle_castSucc H G j)) (toFiniteLocallyFree X n)).app A

/-- The last bundle of the chain extended by `snoc` is the appended one. -/
def snocLastIso (A : C) :
    (((snoc H G e).obj A).bundle (Fin.last (k + 1))).obj ≅ (G.obj A).obj :=
  (Functor.isoWhiskerRight (eqToIso (snocBundle_last H G)) (toFiniteLocallyFree X n)).app A

/-! The results below hold by unfolding `snoc` and the isomorphisms above. By definition, the
bundles and modifications of `(snoc H G e).obj A` are the values at `A` of `snocBundle` and
`snocModification`, and `snocCastSuccIso` and `snocLastIso` are the components at `A` of the
isomorphisms of functors given by `snocBundle_castSucc` and `snocBundle_last`. -/

@[reassoc (attr := simp)]
theorem snoc_map_app_castSucc {A B : C} (g : A ⟶ B) (j : Fin (k + 1)) :
    ((snoc H G e).map g).app j.castSucc ≫ (snocCastSuccIso H G e B j).hom =
      (snocCastSuccIso H G e A j).hom ≫ (H.map g).app j :=
  (Functor.isoWhiskerRight (eqToIso (snocBundle_castSucc H G j))
    (toFiniteLocallyFree X n)).hom.naturality g

@[reassoc (attr := simp)]
theorem snoc_map_app_last {A B : C} (g : A ⟶ B) :
    ((snoc H G e).map g).app (Fin.last (k + 1)) ≫ (snocLastIso H G e B).hom =
      (snocLastIso H G e A).hom ≫ (G.map g).hom :=
  (Functor.isoWhiskerRight (eqToIso (snocBundle_last H G))
    (toFiniteLocallyFree X n)).hom.naturality g

private theorem snocModification_castSucc_hom (j : Fin k) :
    (snocModification H G e j.castSucc).hom ≫
        Functor.whiskerRight (eqToHom (snocBundle_castSucc_succ H G j)) _ =
      Functor.whiskerRight (eqToHom (snocBundle_castSucc H G j.castSucc)) _ ≫
        Functor.whiskerLeft H (modificationIso n (fun j : Fin k ↦ W j.castSucc) j).hom := by
  simp only [snocModification, Fin.lastCases_castSucc, Iso.trans_hom, Category.assoc,
    Functor.isoWhiskerRight_hom, eqToIso.hom, ← Functor.whiskerRight_comp, eqToHom_trans,
    eqToHom_refl, Functor.whiskerRight_id', Functor.isoWhiskerLeft_hom]
  -- The target of the last factor is a composite of functors, bracketed differently in the
  -- identity, so that `simp` does not recognise `Category.comp_id`.
  exact congrArg _ (Category.comp_id _)

private theorem snocModification_last_hom :
    (snocModification H G e (Fin.last k)).hom ≫
        Functor.whiskerRight (eqToHom (snocBundle_last H G)) _ =
      Functor.whiskerRight (eqToHom (snocBundle_castSucc H G (Fin.last k))) _ ≫ e.hom := by
  simp [snocModification, ← Functor.whiskerRight_comp]

/-- The first `k` modifications of the chain extended by `snoc` are those of the given chain. -/
@[reassoc (attr := simp)]
theorem snoc_obj_modification_castSucc (A : C) (j : Fin k) :
    (((snoc H G e).obj A).modification j.castSucc).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (snocCastSuccIso H G e A j.succ).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (snocCastSuccIso H G e A j.castSucc).hom ≫
        ((H.obj A).modification j).hom :=
  NatTrans.congr_app (snocModification_castSucc_hom H G e j) A

/-- The last modification of the chain extended by `snoc` is the given isomorphism. -/
@[reassoc (attr := simp)]
theorem snoc_obj_modification_last (A : C) :
    (((snoc H G e).obj A).modification (Fin.last k)).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (snocLastIso H G e A).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (snocCastSuccIso H G e A (Fin.last k)).hom ≫
        e.hom.app A :=
  NatTrans.congr_app (snocModification_last_hom H G e) A

@[reassoc (attr := simp)]
theorem map_snocCastSuccIso_inv_snoc_obj_modification_castSucc (A : C) (j : Fin k) :
    (FiniteLocallyFreeSheaf.pullback _).map (snocCastSuccIso H G e A j.castSucc).inv ≫
        (((snoc H G e).obj A).modification j.castSucc).hom =
      ((H.obj A).modification j).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (snocCastSuccIso H G e A j.succ).inv :=
  (CommSq.vert_inv (g := (FiniteLocallyFreeSheaf.pullback _).mapIso _)
    (h := (FiniteLocallyFreeSheaf.pullback _).mapIso _)
    ⟨snoc_obj_modification_castSucc H G e A j⟩).w.symm

@[reassoc (attr := simp)]
theorem map_snocCastSuccIso_inv_snoc_obj_modification_last (A : C) :
    (FiniteLocallyFreeSheaf.pullback _).map (snocCastSuccIso H G e A (Fin.last k)).inv ≫
        (((snoc H G e).obj A).modification (Fin.last k)).hom =
      e.hom.app A ≫ (FiniteLocallyFreeSheaf.pullback _).map (snocLastIso H G e A).inv :=
  (CommSq.vert_inv (g := (FiniteLocallyFreeSheaf.pullback _).mapIso _)
    (h := (FiniteLocallyFreeSheaf.pullback _).mapIso _)
    ⟨snoc_obj_modification_last H G e A⟩).w.symm

section IsoMk

variable {H G} {D : ModificationChain n W} {A : C}
    (u : ∀ j : Fin (k + 1), (D.bundle j.castSucc).obj ≅ ((H.obj A).bundle j).obj)
    (v : (D.bundle (Fin.last (k + 1))).obj ≅ (G.obj A).obj)

/-- The components of `isoSnocObjMk`. -/
private def isoSnocObjMkApp (j : Fin (k + 2)) :
    (D.bundle j).obj ≅ (((snoc H G e).obj A).bundle j).obj :=
  j.lastCases (v ≪≫ (snocLastIso H G e A).symm) fun j ↦ u j ≪≫ (snocCastSuccIso H G e A j).symm

private theorem isoSnocObjMkApp_castSucc_hom (j : Fin (k + 1)) :
    (isoSnocObjMkApp e u v j.castSucc).hom = (u j).hom ≫ (snocCastSuccIso H G e A j).inv := by
  rw [isoSnocObjMkApp, Fin.lastCases_castSucc, Iso.trans_hom, Iso.symm_hom]

private theorem isoSnocObjMkApp_last_hom :
    (isoSnocObjMkApp e u v (Fin.last (k + 1))).hom = v.hom ≫ (snocLastIso H G e A).inv := by
  rw [isoSnocObjMkApp, Fin.lastCases_last, Iso.trans_hom, Iso.symm_hom]

private theorem isoSnocObjMkApp_castSucc_succ_hom (j : Fin k) :
    (isoSnocObjMkApp e u v j.castSucc.succ).hom =
      (u j.succ).hom ≫ (snocCastSuccIso H G e A j.succ).inv :=
  isoSnocObjMkApp_castSucc_hom e u v j.succ

private theorem isoSnocObjMkApp_succ_last_hom :
    (isoSnocObjMkApp e u v (Fin.last k).succ).hom = v.hom ≫ (snocLastIso H G e A).inv :=
  isoSnocObjMkApp_last_hom e u v

variable {e u v}
  (hu : ∀ j : Fin k, (D.modification j.castSucc).hom ≫
      (FiniteLocallyFreeSheaf.pullback (ι (W j.castSucc))).map (u j.succ).hom =
    (FiniteLocallyFreeSheaf.pullback (ι (W j.castSucc))).map (u j.castSucc).hom ≫
      ((H.obj A).modification j).hom)
  (hv : (D.modification (Fin.last k)).hom ≫
      (FiniteLocallyFreeSheaf.pullback (ι (W (Fin.last k)))).map v.hom =
    (FiniteLocallyFreeSheaf.pullback (ι (W (Fin.last k)))).map (u (Fin.last k)).hom ≫
      e.hom.app A)

variable (u v) in
/-- An isomorphism from a chain `D` to an extended chain is given by isomorphisms `u` from the first
`k + 1` bundles of `D` to those of the chain being extended, and an isomorphism `v` from the last
bundle of `D` to the appended bundle, compatible with the modifications. -/
def isoSnocObjMk : D ≅ (snoc H G e).obj A :=
  isoMk (isoSnocObjMkApp e u v) fun j ↦ by
    induction j using Fin.lastCases with
    | last =>
      rw [isoSnocObjMkApp_castSucc_hom, isoSnocObjMkApp_succ_last_hom, Functor.map_comp,
        Functor.map_comp, reassoc_of% hv, Category.assoc,
        map_snocCastSuccIso_inv_snoc_obj_modification_last]
      -- The source and target of `e.hom.app A` are values of composite functors, so that `rw` does
      -- not recognise this instance of associativity.
      exact Category.assoc _ _ _
    | cast j =>
      rw [isoSnocObjMkApp_castSucc_hom, isoSnocObjMkApp_castSucc_succ_hom,
        Functor.map_comp, Functor.map_comp, reassoc_of% (hu j), Category.assoc,
        map_snocCastSuccIso_inv_snoc_obj_modification_castSucc]

/-! By definition, the components of `isoSnocObjMk` are those of `isoSnocObjMkApp`. -/

@[simp]
theorem isoSnocObjMk_hom_app_castSucc (j : Fin (k + 1)) :
    (isoSnocObjMk u v hu hv).hom.app j.castSucc = (u j).hom ≫ (snocCastSuccIso H G e A j).inv :=
  isoSnocObjMkApp_castSucc_hom e u v j

@[simp]
theorem isoSnocObjMk_hom_app_last :
    (isoSnocObjMk u v hu hv).hom.app (Fin.last (k + 1)) = v.hom ≫ (snocLastIso H G e A).inv :=
  isoSnocObjMkApp_last_hom e u v

@[simp]
theorem isoSnocObjMk_inv_app_castSucc (j : Fin (k + 1)) :
    (isoSnocObjMk u v hu hv).inv.app j.castSucc = (snocCastSuccIso H G e A j).hom ≫ (u j).inv := by
  have h : isoSnocObjMkApp e u v j.castSucc = u j ≪≫ (snocCastSuccIso H G e A j).symm :=
    Iso.ext (isoSnocObjMkApp_castSucc_hom e u v j)
  exact congrArg Iso.inv h

@[simp]
theorem isoSnocObjMk_inv_app_last :
    (isoSnocObjMk u v hu hv).inv.app (Fin.last (k + 1)) = (snocLastIso H G e A).hom ≫ v.inv := by
  have h : isoSnocObjMkApp e u v (Fin.last (k + 1)) = v ≪≫ (snocLastIso H G e A).symm :=
    Iso.ext (isoSnocObjMkApp_last_hom e u v)
  exact congrArg Iso.inv h

end IsoMk

end
end TauCeti.AlgebraicGeometry.ModificationChain
