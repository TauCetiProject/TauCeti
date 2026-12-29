/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Framed
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Opens

/-!
# Gluing framed chains of modifications along two opens

Let `C` and `D` be framed chains of modifications of rank `n` on a scheme `X`, whose modifications
are defined over possibly different opens `A_j` and `B_j`. An isomorphism over an open `V` between
`C` and `D` consists of isomorphisms of the bundles over `V` which commute with the modifications
wherever both are defined, and with the trivializations of the last bundles.

If `V` is contained in all `A_j` and `B_j`, there is exactly one isomorphism over `V` between `C`
and `D`, because both are trivial there. Hence chains given on two opens `V` and `V'` which cover
`X` glue, without a choice of gluing datum, as soon as their modifications are defined on `V ⊓ V'`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FramedModificationChain.IsoOver`: isomorphisms over an open;
* `TauCeti.AlgebraicGeometry.FramedModificationChain.nonempty_isoOver_of_le`,
  `TauCeti.AlgebraicGeometry.FramedModificationChain.IsoOver.eq_of_le`: existence and uniqueness of
  isomorphisms over an open on which all modifications are defined;
* `TauCeti.AlgebraicGeometry.FramedModificationChain.nonempty_iso_of_isoOver`: chains which are
  isomorphic over two opens are isomorphic;
* `TauCeti.AlgebraicGeometry.FramedModificationChain.exists_glue`: gluing of framed chains.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Hom
open Scheme.Opens (ι)

universe u

noncomputable section

namespace FramedModificationChain

variable {X Y : Scheme.{u}} {n k : ℕ} {U A A' A'' : Fin k → X.Opens} {V V' : X.Opens}
  {C : FramedModificationChain n A} {D : FramedModificationChain n A'}
  {E : FramedModificationChain n A''}

/-- An isomorphism over the open `V` between framed chains `C` and `D` on `X`, whose modifications
may be defined over different opens: isomorphisms of the bundles over `V` which commute with the
modifications over every open contained in `V` on which both modifications are defined, and with the
trivializations of the last bundles. -/
@[ext]
structure IsoOver (V : X.Opens) (C : FramedModificationChain n A)
    (D : FramedModificationChain n A') where
  /-- The isomorphism of the `j`-th bundles over `V`. -/
  app (j : Fin (k + 1)) : (FiniteLocallyFreeSheaf.pullback (ι V)).obj (C.bundle j).obj ≅
    (FiniteLocallyFreeSheaf.pullback (ι V)).obj (D.bundle j).obj
  /-- The isomorphisms commute with the modifications. -/
  comm (j : Fin k) {W : X.Opens} (hV : W ≤ V) (hA : W ≤ A j) (hA' : W ≤ A' j) :
    restrictOpenHom hA (C.modification j).hom ≫ restrictOpenHom hV (app j.succ).hom =
      restrictOpenHom hV (app j.castSucc).hom ≫ restrictOpenHom hA' (D.modification j).hom
  /-- The isomorphism of the last bundles commutes with the trivializations. -/
  trivialization_comp_app_last :
    (FiniteLocallyFreeSheaf.pullback (ι V)).map C.trivialization.hom ≫ (app (Fin.last k)).hom =
      (FiniteLocallyFreeSheaf.pullback (ι V)).map D.trivialization.hom

namespace IsoOver

-- `comm` is not a `simp` lemma: its left-hand side does not determine the inclusion `W ≤ A' j`.
attribute [reassoc] comm
attribute [reassoc (attr := simp)] trivialization_comp_app_last

/-- To give an isomorphism over `V`, it suffices to check compatibility with the `j`-th
modifications over one open `W j` which contains the part of `V` on which both are defined. -/
def mkOfLE {W : Fin k → X.Opens} (hV : ∀ j, W j ≤ V) (hA : ∀ j, W j ≤ A j) (hA' : ∀ j, W j ≤ A' j)
    (hW : ∀ j, V ⊓ A j ⊓ A' j ≤ W j)
    (app : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι V)).obj (C.bundle j).obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι V)).obj (D.bundle j).obj)
    (comm : ∀ j, restrictOpenHom (hA j) (C.modification j).hom ≫
        restrictOpenHom (hV j) (app j.succ).hom =
      restrictOpenHom (hV j) (app j.castSucc).hom ≫
        restrictOpenHom (hA' j) (D.modification j).hom)
    (h : (FiniteLocallyFreeSheaf.pullback (ι V)).map C.trivialization.hom ≫
        (app (Fin.last k)).hom =
      (FiniteLocallyFreeSheaf.pullback (ι V)).map D.trivialization.hom) : IsoOver V C D where
  app := app
  comm j W' h₁ h₂ h₃ := by
    simpa only [restrictOpenHom_comp, restrictOpenHom_trans] using
      congrArg (restrictOpenHom ((le_inf (le_inf h₁ h₂) h₃).trans (hW j))) (comm j)
  trivialization_comp_app_last := h

@[simp] lemma mkOfLE_app {W : Fin k → X.Opens} (hV : ∀ j, W j ≤ V) (hA : ∀ j, W j ≤ A j)
    (hA' : ∀ j, W j ≤ A' j) (hW : ∀ j, V ⊓ A j ⊓ A' j ≤ W j)
    (app : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι V)).obj (C.bundle j).obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι V)).obj (D.bundle j).obj) (comm) (h) (j : Fin (k + 1)) :
    (mkOfLE hV hA hA' hW app comm h).app j = app j := (rfl)

/-- An isomorphism of framed chains is an isomorphism over every open. -/
def ofIso {C D : FramedModificationChain n A} (e : C ≅ D) (V : X.Opens) : IsoOver V C D where
  app j := (forget n A ⋙ ModificationChain.bundleFunctor n A j ⋙ ObjectProperty.ι _ ⋙
    FiniteLocallyFreeSheaf.pullback (ι V)).mapIso e
  -- By definition of the functors, the `j`-th component is the pullback of `e.hom.toChain.app j`.
  comm j W hV hA hA' := by
    have h := congrArg (restrictOpenHom hA) (e.hom.toChain.comm j)
    simp only [restrictOpenHom_comp, restrictOpenHom_map] at h
    exact (congrArg (_ ≫ ·) (restrictOpenHom_map hV _)).trans <|
      h.trans (congrArg (· ≫ _) (restrictOpenHom_map hV _)).symm
  trivialization_comp_app_last :=
    (Functor.map_comp _ _ _).symm.trans <|
      congrArg (FiniteLocallyFreeSheaf.pullback (ι V)).map (trivialization_hom_comp_app_last e.hom)

@[simp] lemma ofIso_app_hom {C D : FramedModificationChain n A} (e : C ≅ D) (V : X.Opens)
    (j : Fin (k + 1)) : ((ofIso e V).app j).hom =
      (FiniteLocallyFreeSheaf.pullback (ι V)).map (e.hom.toChain.app j) := (rfl)

@[simp] lemma ofIso_app_inv {C D : FramedModificationChain n A} (e : C ≅ D) (V : X.Opens)
    (j : Fin (k + 1)) : ((ofIso e V).app j).inv =
      (FiniteLocallyFreeSheaf.pullback (ι V)).map (e.inv.toChain.app j) := (rfl)

/-- The inverse of an isomorphism over `V`. -/
def symm (e : IsoOver V C D) : IsoOver V D C where
  app j := (e.app j).symm
  comm j W hV hA hA' := by
    have h := e.comm j hV hA' hA
    simp only [Iso.symm_hom, ← IsIso.Iso.inv_hom, restrictOpenHom_inv]
    rw [IsIso.comp_inv_eq, Category.assoc, h, IsIso.inv_hom_id_assoc]
  trivialization_comp_app_last := by
    rw [Iso.symm_hom, Iso.comp_inv_eq, e.trivialization_comp_app_last]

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
  trivialization_comp_app_last := by
    rw [Iso.trans_hom, e.trivialization_comp_app_last_assoc, e'.trivialization_comp_app_last]

@[simp] lemma trans_app (e : IsoOver V C D) (e' : IsoOver V D E)
    (h : ∀ j, V ⊓ A j ⊓ A'' j ≤ A' j) (j : Fin (k + 1)) :
    (e.trans e' h).app j = e.app j ≪≫ e'.app j := (rfl)

/-- The restriction of an isomorphism over `V` to a smaller open. -/
def mono (e : IsoOver V C D) (h : V' ≤ V) : IsoOver V' C D where
  app j := asIso (restrictOpenHom h (e.app j).hom)
  comm j W hV hA hA' := by
    simpa only [asIso_hom, restrictOpenHom_trans] using e.comm j (hV.trans h) hA hA'
  trivialization_comp_app_last := by
    simpa only [asIso_hom, restrictOpenHom_comp, restrictOpenHom_map] using
      congrArg (restrictOpenHom h) e.trivialization_comp_app_last

@[simp] lemma mono_app (e : IsoOver V C D) (h : V' ≤ V) (j : Fin (k + 1)) :
    (e.mono h).app j = asIso (restrictOpenHom h (e.app j).hom) := (rfl)

/-- The pullback of an isomorphism over `V` along `g : Y ⟶ X` is an isomorphism over `g⁻¹ V` of the
pulled-back chains. -/
def pullback (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens} (h : ∀ j, B j ≤ g ⁻¹ᵁ A j)
    (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) :
    IsoOver (g ⁻¹ᵁ V) ((FramedModificationChain.pullback g h).obj C)
      ((FramedModificationChain.pullback g h').obj D) where
  -- The bundles underlying the pullbacks of fixed rank are the ordinary pullbacks.
  app j := (asIso (pullbackOpenHom g (V := g ⁻¹ᵁ V) le_rfl (e.app j).hom) :)
  comm j W hV hA hA' := by
    have hW : W ≤ g ⁻¹ᵁ (V ⊓ A j ⊓ A' j) :=
      le_inf (le_inf hV (hA.trans (h j))) (hA'.trans (h' j))
    have hj := congrArg (pullbackOpenHom g hW)
      (e.comm j (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
    simp only [pullbackOpenHom_comp, pullbackOpenHom_restrictOpenHom] at hj
    have hC := (congrArg (restrictOpenHom hA)
      (ModificationChain.pullback_obj_modification_hom g h C.toModificationChain j)).trans
        (restrictOpenHom_pullbackOpenHom g hA (h j) _)
    have hD := (congrArg (restrictOpenHom hA')
      (ModificationChain.pullback_obj_modification_hom g h' D.toModificationChain j)).trans
        (restrictOpenHom_pullbackOpenHom g hA' (h' j) _)
    exact congr($hC ≫ $(restrictOpenHom_pullbackOpenHom g hV le_rfl _)).trans <|
      hj.trans congr($(restrictOpenHom_pullbackOpenHom g hV le_rfl _) ≫ $hD).symm
  trivialization_comp_app_last := by
    have he := congrArg (pullbackOpenHom g (V := g ⁻¹ᵁ V) le_rfl) e.trivialization_comp_app_last
    simp only [pullbackOpenHom_comp, pullbackOpenHom_map] at he
    have key := congrArg ((FiniteLocallyFreeSheaf.pullback (ι (g ⁻¹ᵁ V))).map
      (pullbackFreeIso g (ULift.{u} (Fin n))).inv ≫ ·) he
    simp only [← Functor.map_comp, ← Functor.map_comp_assoc] at key
    rw [trivialization_pullback_obj, trivialization_pullback_obj]
    exact key

@[simp] lemma pullback_app_hom (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) (j : Fin (k + 1)) :
    ((e.pullback g h h').app j).hom = pullbackOpenHom g le_rfl (e.app j).hom := (rfl)

/-- An isomorphism over an open `V` on which all modifications are defined is unique. -/
theorem eq_of_le (hA : ∀ j, V ≤ A j) (hA' : ∀ j, V ≤ A' j) (e e' : IsoOver V C D) : e = e' := by
  refine IsoOver.ext (funext fun j ↦ Iso.ext ?_)
  induction j using Fin.reverseInduction with
  | last =>
    rw [← cancel_epi ((FiniteLocallyFreeSheaf.pullback (ι V)).map C.trivialization.hom),
      e.trivialization_comp_app_last, e'.trivialization_comp_app_last]
  | cast j hj =>
    have h := e.comm j le_rfl (hA j) (hA' j)
    have h' := e'.comm j le_rfl (hA j) (hA' j)
    rw [restrictOpenHom_rfl, restrictOpenHom_rfl] at h h'
    rw [← cancel_mono (restrictOpenHom (hA' j) (D.modification j).hom), ← h, ← h', hj]

end IsoOver

/-- Over an open `V` on which all modifications of `C` and `D` are defined, `C` and `D` are
isomorphic, uniquely by
`TauCeti.AlgebraicGeometry.FramedModificationChain.IsoOver.eq_of_le`. -/
theorem nonempty_isoOver_of_le (hA : ∀ j, V ≤ A j) (hA' : ∀ j, V ≤ A' j)
    (C : FramedModificationChain n A) (D : FramedModificationChain n A') :
    Nonempty (IsoOver V C D) := by
  obtain ⟨e, he, he'⟩ : ∃ e : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι V)).obj (C.bundle j).obj ≅
        (FiniteLocallyFreeSheaf.pullback (ι V)).obj (D.bundle j).obj,
      e (Fin.last k) = (FiniteLocallyFreeSheaf.pullback (ι V)).mapIso
        (C.trivialization.symm ≪≫ D.trivialization) ∧
      ∀ j : Fin k, e j.castSucc = asIso (restrictOpenHom (hA j) (C.modification j).hom) ≪≫
        e j.succ ≪≫ (asIso (restrictOpenHom (hA' j) (D.modification j).hom)).symm :=
    ⟨Fin.reverseInduction
      ((FiniteLocallyFreeSheaf.pullback (ι V)).mapIso (C.trivialization.symm ≪≫ D.trivialization))
      fun j e ↦ asIso (restrictOpenHom (hA j) (C.modification j).hom) ≪≫
        e ≪≫ (asIso (restrictOpenHom (hA' j) (D.modification j).hom)).symm, by simp, by simp⟩
  exact ⟨.mkOfLE (fun _ ↦ le_rfl) hA hA' (fun j ↦ inf_le_left.trans inf_le_left) e
    (fun j ↦ by simp [he']) (by simp [he, ← Functor.map_comp])⟩

/-- The trivial framed chains for different opens are isomorphic over every open. -/
theorem nonempty_isoOver_trivial (V : X.Opens) :
    Nonempty (IsoOver V (trivial n A) (trivial n A')) :=
  ⟨IsoOver.mkOfLE (W := fun j ↦ V ⊓ A j ⊓ A' j) (fun _ ↦ inf_le_left.trans inf_le_left)
    (fun _ ↦ inf_le_left.trans inf_le_right) (fun _ ↦ inf_le_right) (fun _ ↦ le_rfl)
    -- By definition all bundles of the trivial chains are `𝒪_X^n` and all modifications identities.
    (fun _ ↦ Iso.refl ((FiniteLocallyFreeSheaf.pullback (ι V)).obj (free X (ULift.{u} (Fin n)))))
    (fun j ↦ by
      have h {W W' : X.Opens} (hW : W' ≤ W) := restrictOpenHom_id hW (free X (ULift.{u} (Fin n)))
      exact congr($((h _).trans (h _).symm) ≫ $((h _).trans (h _).symm)))
    (by rw [trivialization_trivial, trivialization_trivial]; exact Category.comp_id _)⟩

/-- Restricting the modifications of a framed chain to smaller opens does not change it over any
open. -/
theorem nonempty_isoOver_restrict (V : X.Opens) (C : FramedModificationChain n A)
    (h : ∀ j, A' j ≤ A j) : Nonempty (IsoOver V C ((restrict h).obj C)) :=
  -- By definition of `restrict` the two chains have the same bundles.
  ⟨{ app j := Iso.refl ((FiniteLocallyFreeSheaf.pullback (ι V)).obj (C.bundle j).obj)
     comm j W hV hA hA' := by
       have hj := ModificationChain.restrict_obj_modification_hom h C.toModificationChain j
       refine (congrArg (_ ≫ ·) (restrictOpenHom_id hV _)).trans ((Category.comp_id _).trans ?_)
       refine Eq.trans ?_ (congrArg (· ≫ _) (restrictOpenHom_id hV _)).symm
       exact ((Category.id_comp _).trans ((congrArg (restrictOpenHom hA') hj).trans
         (restrictOpenHom_trans _ _ _))).symm
     trivialization_comp_app_last := by
       rw [trivialization_restrict_obj]
       exact Category.comp_id _ }⟩

/-- **Framed chains which are isomorphic over two opens are isomorphic.** If `V` and `V'` cover `X`
and the modifications of `C` and `D` are defined on `V ⊓ V'`, isomorphisms between `C` and `D` over
`V` and over `V'` agree on `V ⊓ V'` and therefore glue. -/
theorem nonempty_iso_of_isoOver (hV : V ⊔ V' = ⊤) (hU : ∀ j, V ⊓ V' ≤ U j)
    {C D : FramedModificationChain n U} (e : IsoOver V C D) (e' : IsoOver V' C D) :
    Nonempty (C ≅ D) := by
  have h (j) : restrictOpenHom (inf_le_left : V ⊓ V' ≤ V) (e.app j).hom =
      restrictOpenHom (inf_le_right : V ⊓ V' ≤ V') (e'.app j).hom :=
    congr((($(IsoOver.eq_of_le hU hU (e.mono inf_le_left) (e'.mono inf_le_right))).app j).hom)
  choose r hr hr' using fun j ↦
    exists_iso_pullback_map_eq_of_sup_eq_top hV (e.app j) (e'.app j) (h j)
  have hcover (j) : U j ≤ V ⊓ U j ⊔ V' ⊓ U j := by rw [← inf_sup_right, hV, top_inf_eq]
  have hr_comm (j) : (C.modification j).hom ≫
      (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (r j.succ).hom =
        (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (r j.castSucc).hom ≫
          (D.modification j).hom := by
    refine restrictOpenHom_ext inf_le_right inf_le_right (hcover j) ?_ ?_
    · simpa only [restrictOpenHom_comp, restrictOpenHom_map, ← hr] using
        e.comm j inf_le_left inf_le_right inf_le_right
    · simpa only [restrictOpenHom_comp, restrictOpenHom_map, ← hr'] using
        e'.comm j inf_le_left inf_le_right inf_le_right
  refine ⟨isoMk (ModificationChain.isoMk r hr_comm)
    ((app_frame_iff _).mpr (hom_ext_of_sup_eq_top hV ?_ ?_))⟩
  · rw [Functor.map_comp, ModificationChain.isoMk_hom_app r hr_comm, hr,
      e.trivialization_comp_app_last]
  · rw [Functor.map_comp, ModificationChain.isoMk_hom_app r hr_comm, hr',
      e'.trivialization_comp_app_last]

/-- **Framed chains glue along two opens.** Let `V` and `V'` cover `X`, and let `C` and `D` be
framed chains with modifications defined over `V ⊓ U_j` and over `V' ⊓ U_j` respectively. If all
`U_j` contain `V ⊓ V'`, there is a framed chain with modifications defined over the `U_j` which is
isomorphic to `C` over `V` and to `D` over `V'`. It is unique up to isomorphism by
`TauCeti.AlgebraicGeometry.FramedModificationChain.nonempty_iso_of_isoOver`. -/
theorem exists_glue (hV : V ⊔ V' = ⊤) (hU : ∀ j, V ⊓ V' ≤ U j) (hA : ∀ j, V ⊓ U j ≤ A j)
    (hA' : ∀ j, V' ⊓ U j ≤ A' j) (C : FramedModificationChain n A)
    (D : FramedModificationChain n A') :
    ∃ G : FramedModificationChain n U, Nonempty (IsoOver V G C) ∧ Nonempty (IsoOver V' G D) := by
  have hC (j) : V ⊓ V' ≤ A j := (le_inf inf_le_left (hU j)).trans (hA j)
  have hD (j) : V ⊓ V' ≤ A' j := (le_inf inf_le_right (hU j)).trans (hA' j)
  obtain ⟨e⟩ := nonempty_isoOver_of_le hC hD C D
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
        ← e.comm_assoc j hW (hW.trans (hC j)) (hW.trans (hD j)), IsIso.hom_inv_id_assoc])
  -- So do the trivializations.
  obtain ⟨φ, hφ, hφ'⟩ := exists_iso_pullback_map_eq_of_sup_eq_top hV
    ((FiniteLocallyFreeSheaf.pullback (ι V)).mapIso C.trivialization ≪≫ (s (Fin.last k)).symm)
    ((FiniteLocallyFreeSheaf.pullback (ι V')).mapIso D.trivialization ≪≫ (t (Fin.last k)).symm) (by
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, restrictOpenHom_comp,
        restrictOpenHom_map, ← IsIso.Iso.inv_hom, restrictOpenHom_inv, ← hst, IsIso.inv_comp,
        ← e.trivialization_comp_app_last, Category.assoc, IsIso.hom_inv_id_assoc])
  have h₁ (j) : restrictOpenHom inf_le_right (m j).hom ≫
      restrictOpenHom inf_le_left (s j.succ).hom =
      restrictOpenHom inf_le_left (s j.castSucc).hom ≫
        restrictOpenHom (hA j) (C.modification j).hom := by simp [hm]
  have h₂ (j) : restrictOpenHom inf_le_right (m j).hom ≫
      restrictOpenHom inf_le_left (t j.succ).hom =
      restrictOpenHom inf_le_left (t j.castSucc).hom ≫
        restrictOpenHom (hA' j) (D.modification j).hom := by simp [hm']
  refine ⟨ofTrivialization ⟨G, m⟩ φ,
    ⟨.mkOfLE (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_right) hA (fun _ ↦ inf_le_left) s h₁ ?_⟩,
    ⟨.mkOfLE (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_right) hA' (fun _ ↦ inf_le_left) t h₂ ?_⟩⟩
  · rw [trivialization_ofTrivialization]
    exact (Iso.eq_comp_inv _).mp hφ
  · rw [trivialization_ofTrivialization]
    exact (Iso.eq_comp_inv _).mp hφ'

end FramedModificationChain
end
end TauCeti.AlgebraicGeometry
