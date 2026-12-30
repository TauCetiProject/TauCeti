/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Framed
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.IsoOver
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Opens

/-!
# Gluing framed chains of modifications along two opens

Let `C` and `D` be framed chains of modifications of rank `n` on a scheme `X`, whose modifications
are defined over possibly different opens `A_j` and `B_j`. An isomorphism over an open `V` between
`C` and `D` is an isomorphism over `V` of the underlying chains, see
`TauCeti.AlgebraicGeometry.ModificationChain.IsoOver`, which commutes with the trivializations of
the last bundles.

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
may be defined over different opens: an isomorphism over `V` between the underlying chains of
modifications which commutes with the trivializations of the last bundles. -/
@[ext]
structure IsoOver (V : X.Opens) (C : FramedModificationChain n A)
    (D : FramedModificationChain n A') extends
    ModificationChain.IsoOver V C.toModificationChain D.toModificationChain where
  /-- The isomorphism of the last bundles commutes with the trivializations. -/
  trivialization_comp_app_last :
    (FiniteLocallyFreeSheaf.pullback (ι V)).map C.trivialization.hom ≫ (app (Fin.last k)).hom =
      (FiniteLocallyFreeSheaf.pullback (ι V)).map D.trivialization.hom

namespace IsoOver

attribute [reassoc (attr := simp)] trivialization_comp_app_last

/-- An isomorphism of framed chains is an isomorphism over every open. -/
def ofIso {C D : FramedModificationChain n A} (e : C ≅ D) (V : X.Opens) : IsoOver V C D where
  toIsoOver := .ofIso ((forget n A).mapIso e) V
  -- The underlying chain of `(forget n A).obj C` is that of `C` only by unfolding `forget`, so the
  -- equations are composed as terms.
  trivialization_comp_app_last :=
    (congrArg (_ ≫ ·) (ModificationChain.IsoOver.ofIso_app_hom _ V _)).trans <|
      (Functor.map_comp _ _ _).symm.trans <|
        congrArg (FiniteLocallyFreeSheaf.pullback (ι V)).map
          (trivialization_hom_comp_app_last e.hom)

/-- The isomorphism of chains underlying `ofIso e V`. This is not a `simp` lemma: it would replace
the bundles of `C` by those of `(forget n A).obj C`, and the components are given by `ofIso_app_hom`
and `ofIso_app_inv`. -/
lemma ofIso_toIsoOver {C D : FramedModificationChain n A} (e : C ≅ D) (V : X.Opens) :
    (ofIso e V).toIsoOver = .ofIso ((forget n A).mapIso e) V := (rfl)

-- The bundles of `C` are those of `(forget n A).obj C` by unfolding `forget`, so the component
-- lemmas are those of the underlying chains.
@[simp] lemma ofIso_app_hom {C D : FramedModificationChain n A} (e : C ≅ D) (V : X.Opens)
    (j : Fin (k + 1)) : ((ofIso e V).app j).hom =
      (FiniteLocallyFreeSheaf.pullback (ι V)).map (e.hom.toChain.app j) :=
  ModificationChain.IsoOver.ofIso_app_hom ((forget n A).mapIso e) V j

@[simp] lemma ofIso_app_inv {C D : FramedModificationChain n A} (e : C ≅ D) (V : X.Opens)
    (j : Fin (k + 1)) : ((ofIso e V).app j).inv =
      (FiniteLocallyFreeSheaf.pullback (ι V)).map (e.inv.toChain.app j) :=
  ModificationChain.IsoOver.ofIso_app_inv ((forget n A).mapIso e) V j

/-- The inverse of an isomorphism over `V`. -/
def symm (e : IsoOver V C D) : IsoOver V D C where
  toIsoOver := e.toIsoOver.symm
  trivialization_comp_app_last := by
    rw [ModificationChain.IsoOver.symm_app, Iso.symm_hom, Iso.comp_inv_eq,
      e.trivialization_comp_app_last]

@[simp] lemma symm_toIsoOver (e : IsoOver V C D) : e.symm.toIsoOver = e.toIsoOver.symm := (rfl)

/-- The composite of isomorphisms over `V` from `C` to `D` and from `D` to `E`. Over `V`, the
modifications of `D` have to be defined wherever those of `C` and `E` are. -/
def trans (e : IsoOver V C D) (e' : IsoOver V D E) (h : ∀ j, V ⊓ A j ⊓ A'' j ≤ A' j) :
    IsoOver V C E where
  toIsoOver := e.toIsoOver.trans e'.toIsoOver h
  trivialization_comp_app_last := by
    rw [ModificationChain.IsoOver.trans_app, Iso.trans_hom, e.trivialization_comp_app_last_assoc,
      e'.trivialization_comp_app_last]

@[simp] lemma trans_toIsoOver (e : IsoOver V C D) (e' : IsoOver V D E)
    (h : ∀ j, V ⊓ A j ⊓ A'' j ≤ A' j) :
    (e.trans e' h).toIsoOver = e.toIsoOver.trans e'.toIsoOver h := (rfl)

/-- The restriction of an isomorphism over `V` to a smaller open. -/
def mono (e : IsoOver V C D) (h : V' ≤ V) : IsoOver V' C D where
  toIsoOver := e.toIsoOver.mono h
  trivialization_comp_app_last := by
    simpa only [ModificationChain.IsoOver.mono_app, asIso_hom, restrictOpenHom_comp,
      restrictOpenHom_map] using congrArg (restrictOpenHom h) e.trivialization_comp_app_last

@[simp] lemma mono_toIsoOver (e : IsoOver V C D) (h : V' ≤ V) :
    (e.mono h).toIsoOver = e.toIsoOver.mono h := (rfl)

/-- The pullback of an isomorphism over `V` along `g : Y ⟶ X` is an isomorphism over `g⁻¹ V` of the
pulled-back chains. -/
def pullback (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens} (h : ∀ j, B j ≤ g ⁻¹ᵁ A j)
    (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) :
    IsoOver (g ⁻¹ᵁ V) ((FramedModificationChain.pullback g h).obj C)
      ((FramedModificationChain.pullback g h').obj D) where
  -- The chain underlying the pullback of a framed chain is the pullback of the underlying chain.
  toIsoOver := e.toIsoOver.pullback g h h'
  trivialization_comp_app_last := by
    have he := congrArg (pullbackOpenHom g (V := g ⁻¹ᵁ V) le_rfl) e.trivialization_comp_app_last
    simp only [pullbackOpenHom_comp, pullbackOpenHom_map] at he
    have key := congrArg ((FiniteLocallyFreeSheaf.pullback (ι (g ⁻¹ᵁ V))).map
      (pullbackFreeIso g (ULift.{u} (Fin n))).inv ≫ ·) he
    simp only [← Functor.map_comp, ← Functor.map_comp_assoc] at key
    rw [trivialization_pullback_obj, trivialization_pullback_obj]
    -- The last component is a term of `ModificationChain.IsoOver.pullback` for the underlying
    -- chains, which are the pulled-back chains by definition.
    exact (congrArg (_ ≫ ·) (ModificationChain.IsoOver.pullback_app_hom _ g h h' _)).trans key

/-- The isomorphism of chains underlying a pullback. This is not a `simp` lemma: it would replace
the chain underlying the pullback of `C` by the pullback of the underlying chain, and the components
are given by `pullback_app_hom` and `pullback_app_inv`. -/
lemma pullback_toIsoOver (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) :
    (e.pullback g h h').toIsoOver = e.toIsoOver.pullback g h h' := (rfl)

-- The chain underlying the pullback of a framed chain is the pullback of the underlying chain by
-- definition, so the component lemmas are those of the underlying chains.
@[simp] lemma pullback_app_hom (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) (j : Fin (k + 1)) :
    ((e.pullback g h h').app j).hom = pullbackOpenHom g le_rfl (e.app j).hom :=
  e.toIsoOver.pullback_app_hom g h h' j

@[simp] lemma pullback_app_inv (e : IsoOver V C D) (g : Y ⟶ X) {B B' : Fin k → Y.Opens}
    (h : ∀ j, B j ≤ g ⁻¹ᵁ A j) (h' : ∀ j, B' j ≤ g ⁻¹ᵁ A' j) (j : Fin (k + 1)) :
    ((e.pullback g h h').app j).inv = pullbackOpenHom g le_rfl (e.app j).inv :=
  e.toIsoOver.pullback_app_inv g h h' j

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
  exact ⟨⟨.mkOfLE (fun _ ↦ le_rfl) hA hA' (fun j ↦ inf_le_left.trans inf_le_left) e
    (fun j ↦ by simp [he']), by simp [he, ← Functor.map_comp]⟩⟩

/-- The trivial framed chains for different opens are isomorphic over every open. -/
theorem nonempty_isoOver_trivial (V : X.Opens) :
    Nonempty (IsoOver V (trivial n A) (trivial n A')) := by
  -- By definition all bundles of the trivial chains are `𝒪_X^n` and all modifications identities.
  refine ⟨⟨.mkOfLE (W := fun j ↦ V ⊓ A j ⊓ A' j) (fun _ ↦ inf_le_left.trans inf_le_left)
    (fun _ ↦ inf_le_left.trans inf_le_right) (fun _ ↦ inf_le_right) (fun _ ↦ le_rfl)
    (fun _ ↦ Iso.refl ((FiniteLocallyFreeSheaf.pullback (ι V)).obj (free X (ULift.{u} (Fin n)))))
    (fun j ↦ ?_), ?_⟩⟩
  · have h {W W' : X.Opens} (hW : W' ≤ W) := restrictOpenHom_id hW (free X (ULift.{u} (Fin n)))
    exact congr($((h _).trans (h _).symm) ≫ $((h _).trans (h _).symm))
  · rw [trivialization_trivial, trivialization_trivial]
    exact (congrArg (fun e : _ ≅ _ ↦ _ ≫ e.hom)
      (ModificationChain.IsoOver.mkOfLE_app _ _ _ _ _ _ _)).trans (Category.comp_id _)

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
  have h := IsoOver.eq_of_le hU hU (e.mono inf_le_left) (e'.mono inf_le_right)
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := ModificationChain.IsoOver.existsUnique_mono_eq le_top le_top hV.ge
    e.toIsoOver e'.toIsoOver (congrArg IsoOver.toIsoOver h)
  have h₁ : restrictOpenHom le_top (r.app (Fin.last k)).hom = (e.app (Fin.last k)).hom := by
    simp [← hr]
  have h₂ : restrictOpenHom le_top (r.app (Fin.last k)).hom = (e'.app (Fin.last k)).hom := by
    simp [← hr']
  refine ⟨isoMk (ModificationChain.isoOverTopEquiv r) ((app_frame_iff _).mpr
    (hom_ext_of_sup_eq_top hV ?_ ?_))⟩
  · rw [Functor.map_comp, ModificationChain.pullback_map_isoOverTopEquiv_hom_app, h₁,
      e.trivialization_comp_app_last]
  · rw [Functor.map_comp, ModificationChain.pullback_map_isoOverTopEquiv_hom_app, h₂,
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
  obtain ⟨e⟩ := nonempty_isoOver_of_le (fun j ↦ (le_inf inf_le_left (hU j)).trans (hA j))
    (fun j ↦ (le_inf inf_le_right (hU j)).trans (hA' j)) C D
  obtain ⟨G, s, t, hst⟩ := ModificationChain.exists_glue hV hA hA' e.toIsoOver
  -- The trivializations of `C` and `D`, transported to the glued bundle, agree over `V ⊓ V'`.
  obtain ⟨φ, hφ, hφ'⟩ := exists_iso_pullback_map_eq_of_sup_eq_top hV
    ((FiniteLocallyFreeSheaf.pullback (ι V)).mapIso C.trivialization ≪≫ (s.app (Fin.last k)).symm)
    ((FiniteLocallyFreeSheaf.pullback (ι V')).mapIso D.trivialization ≪≫
      (t.app (Fin.last k)).symm) (by
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, restrictOpenHom_comp,
        restrictOpenHom_map, ← IsIso.Iso.inv_hom, restrictOpenHom_inv, ← hst, IsIso.inv_comp,
        ← e.trivialization_comp_app_last, Category.assoc, IsIso.hom_inv_id_assoc])
  refine ⟨ofTrivialization G φ, ⟨⟨s, ?_⟩⟩, ⟨⟨t, ?_⟩⟩⟩
  · rw [trivialization_ofTrivialization]
    exact (Iso.eq_comp_inv _).mp hφ
  · rw [trivialization_ofTrivialization]
    exact (Iso.eq_comp_inv _).mp hφ'

end FramedModificationChain
end
end TauCeti.AlgebraicGeometry
