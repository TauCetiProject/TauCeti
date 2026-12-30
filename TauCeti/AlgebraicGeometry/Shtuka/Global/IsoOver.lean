/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.IsoOver
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Opens
import TauCeti.CategoryTheory.CommSq

/-!
# Isomorphisms of global shtukas over an open of the curve

Let `X` be a scheme over a finite field `k`, in the applications a smooth projective curve, and let
`E` and `F` be global shtukas of rank `n` over `S` with the same legs. For an open `U` of `X`, an
_isomorphism over `U`_ between `E` and `F` consists of isomorphisms `E_j ≅ F_j` of the bundles over
`S × U` which commute with the modifications and with the Frobenius isomorphisms. The last condition
makes sense because `S × U` is stable under `Frob_S × id_X`.

If `U` is the complement of a finite set `T` of closed points, such an isomorphism is a modification
of `E` along `T` which commutes with Frobenius. These modifications are the points of the Hecke
correspondences at the places in `T`, see
`TauCeti/AlgebraicGeometry/Shtuka/Global/HeckeCorrespondence/Basic.lean`.

This file proves that isomorphisms over opens of `X` glue, and that shtukas on `X` can be glued
from two shtukas and an isomorphism between them over the intersection of two opens covering `X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.curveOpen`: the open `S × U` of `S × X`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.IsoOver`: isomorphisms of global shtukas over `U`, with
  `TauCeti.AlgebraicGeometry.GlobalShtuka.IsoOver.refl`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.IsoOver.symm`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.IsoOver.trans` and the restriction
  `TauCeti.AlgebraicGeometry.GlobalShtuka.IsoOver.mono` to a smaller open;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.IsoOver.pullback`: the pullback of an isomorphism over an
  open along a morphism `S' × X' ⟶ S × X` which commutes with the partial Frobenius maps, with
  `TauCeti.AlgebraicGeometry.GlobalShtuka.pullbackIsoRestrictOfEq_naturality_isoOver` and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.pullbackCompIsoOfEq_naturality_isoOver` for identities and
  composites;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isoOverTopEquiv`: isomorphisms over the whole of `X` are
  isomorphisms of shtukas;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.IsoOver.existsUnique_mono_eq`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.exists_glue`: gluing of isomorphisms and of shtukas.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Construction 2.20.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Hom (pullbackOpenHom)
open FiniteLocallyFreeSheaf (frobeniusTwist restrictOpenHom restrictOpenHom_comp
  restrictOpenHom_map restrictOpenHom_trans pullbackOpenHom_id_comp_pullbackId_hom_app)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type*} [Fintype I] {m : ℕ} {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ}
  {x : I → (S ⟶ Over.mk f)}

section CurveOpen

variable (f S)

/-- The open `S × U` of `S × X`, for an open `U` of `X`. -/
def curveOpen (U : X.Opens) : (Limits.pullback S.hom f).Opens := Limits.pullback.snd S.hom f ⁻¹ᵁ U

theorem curveOpen_def (U : X.Opens) : curveOpen f S U = Limits.pullback.snd S.hom f ⁻¹ᵁ U := (rfl)

@[simp] theorem mem_curveOpen {U : X.Opens} {z : ↥(Limits.pullback S.hom f)} :
    z ∈ curveOpen f S U ↔ Limits.pullback.snd S.hom f z ∈ U := Iff.rfl

variable {U U' : X.Opens}

@[gcongr] theorem curveOpen_mono (h : U ≤ U') : curveOpen f S U ≤ curveOpen f S U' :=
  Scheme.Hom.preimage_mono _ h

@[simp] theorem curveOpen_top : curveOpen f S ⊤ = ⊤ := Scheme.Hom.preimage_top _

@[simp] theorem curveOpen_inf (U U' : X.Opens) :
    curveOpen f S (U ⊓ U') = curveOpen f S U ⊓ curveOpen f S U' := Scheme.Hom.preimage_inf _

@[simp] theorem curveOpen_sup (U U' : X.Opens) :
    curveOpen f S (U ⊔ U') = curveOpen f S U ⊔ curveOpen f S U' := Scheme.Hom.preimage_sup _

variable (ha) in
/-- The open `S × U` is stable under `Frob_S × id_X`, since this map lies over `X`. -/
@[simp] theorem partialFrobenius_preimage_curveOpen (U : X.Opens) :
    partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ curveOpen f S U =
      curveOpen f S U := by
  rw [curveOpen_def, ← Scheme.Hom.comp_preimage, partialFrobenius_fst]

variable {S}

/-- The base change map `φ × id_X` lies over `X`, so the preimage of `S × U` is `S' × U`. -/
@[simp] theorem baseChangeMap_preimage_curveOpen {S' : Over (Spec (.of k))} (φ : S' ⟶ S)
    (U : X.Opens) : baseChangeMap f φ ⁻¹ᵁ curveOpen f S U = curveOpen f S' U := by
  rw [curveOpen_def, ← Scheme.Hom.comp_preimage, baseChangeMap_snd, curveOpen_def]

end CurveOpen

/-- An **isomorphism over the open `U` of `X`** between global shtukas `E` and `F` with the same
legs: isomorphisms of the bundles over `S × U` which commute with the modifications, wherever these
are defined, and with the Frobenius isomorphisms. -/
@[ext]
structure IsoOver (U : X.Opens) (E F : GlobalShtuka ha c n x) extends
    ModificationChain.IsoOver (curveOpen f S U) E.chain F.chain where
  /-- The isomorphisms of the first and the last bundles commute with the Frobenius isomorphisms. -/
  frobeniusIso_hom_comp_app_last :
    (FiniteLocallyFreeSheaf.pullback (curveOpen f S U).ι).map E.frobeniusIso.hom ≫
        (app (Fin.last m)).hom =
      pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge (app 0).hom ≫
        (FiniteLocallyFreeSheaf.pullback (curveOpen f S U).ι).map F.frobeniusIso.hom

namespace IsoOver

variable {U U' W : X.Opens} {E F G : GlobalShtuka ha c n x}

attribute [reassoc] frobeniusIso_hom_comp_app_last

/-- An isomorphism of shtukas is an isomorphism over every open of `X`. -/
def ofIso (e : E ≅ F) (U : X.Opens) : IsoOver U E F where
  toIsoOver := .ofIso (C := E.chain) (D := F.chain) ((forget ha c n x).mapIso e) _
  -- The chain of `E` is `(forget ha c n x).obj E` only by unfolding `forget`, so the equations are
  -- composed as terms.
  frobeniusIso_hom_comp_app_last := by
    have h (j) := ModificationChain.IsoOver.ofIso_app_hom (C := E.chain) (D := F.chain)
      ((forget ha c n x).mapIso e) (curveOpen f S U) j
    have h₀ := (congrArg (pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge)
      (h 0)).trans (Scheme.Hom.pullbackOpenHom_map _ _ _)
    exact (congrArg (_ ≫ ·) (h _)).trans <| (Functor.map_comp _ _ _).symm.trans <|
      (congrArg _ (frobeniusIso_hom_app_last e.hom)).trans <|
        (Functor.map_comp _ _ _).trans (congrArg (· ≫ _) h₀.symm)

@[simp] theorem ofIso_app_hom (e : E ≅ F) (U : X.Opens) (j : Fin (m + 1)) :
    ((ofIso e U).app j).hom =
      (FiniteLocallyFreeSheaf.pullback (curveOpen f S U).ι).map (e.hom.hom.hom.app j) :=
  ModificationChain.IsoOver.ofIso_app_hom (C := E.chain) (D := F.chain) _ _ j

@[simp] theorem ofIso_app_inv (e : E ≅ F) (U : X.Opens) (j : Fin (m + 1)) :
    ((ofIso e U).app j).inv =
      (FiniteLocallyFreeSheaf.pullback (curveOpen f S U).ι).map (e.inv.hom.hom.app j) :=
  ModificationChain.IsoOver.ofIso_app_inv (C := E.chain) (D := F.chain) _ _ j

/-- The identity over `U`. -/
def refl (U : X.Opens) (E : GlobalShtuka ha c n x) : IsoOver U E E where
  toIsoOver := .refl _ _
  frobeniusIso_hom_comp_app_last := by simp

@[simp] theorem refl_toIsoOver (U : X.Opens) (E : GlobalShtuka ha c n x) :
    (refl U E).toIsoOver = .refl _ _ := (rfl)

/-- The inverse of an isomorphism over `U`. -/
def symm (e : IsoOver U E F) : IsoOver U F E where
  toIsoOver := e.toIsoOver.symm
  frobeniusIso_hom_comp_app_last := by
    simp only [ModificationChain.IsoOver.symm_app, Iso.symm_hom]
    rw [← IsIso.Iso.inv_hom (e.app 0), Scheme.Hom.pullbackOpenHom_inv, IsIso.eq_inv_comp,
      ← Category.assoc, Iso.comp_inv_eq, e.frobeniusIso_hom_comp_app_last]

@[simp] theorem symm_toIsoOver (e : IsoOver U E F) : e.symm.toIsoOver = e.toIsoOver.symm := (rfl)

/-- The composite of two isomorphisms over `U`. -/
def trans (e : IsoOver U E F) (e' : IsoOver U F G) : IsoOver U E G where
  toIsoOver := e.toIsoOver.trans e'.toIsoOver fun _ ↦ inf_le_right
  frobeniusIso_hom_comp_app_last := by
    simp only [ModificationChain.IsoOver.trans_app, Iso.trans_hom,
      Scheme.Hom.pullbackOpenHom_comp, Category.assoc, e.frobeniusIso_hom_comp_app_last_assoc,
      e'.frobeniusIso_hom_comp_app_last]

@[simp] theorem trans_toIsoOver (e : IsoOver U E F) (e' : IsoOver U F G) :
    (e.trans e').toIsoOver = e.toIsoOver.trans e'.toIsoOver fun _ ↦ inf_le_right := (rfl)

/-- An isomorphism over `U` commutes with the Frobenius isomorphisms over every open contained in
`S × U`. -/
theorem frobeniusIso_hom_comp_restrictOpenHom_app_last (e : IsoOver U E F)
    {V : (Limits.pullback S.hom f).Opens} (hV : V ≤ curveOpen f S U) :
    (FiniteLocallyFreeSheaf.pullback V.ι).map E.frobeniusIso.hom ≫
        restrictOpenHom hV (e.app (Fin.last m)).hom =
      pullbackOpenHom _ (hV.trans (partialFrobenius_preimage_curveOpen f S ha U).ge) (e.app 0).hom ≫
        (FiniteLocallyFreeSheaf.pullback V.ι).map F.frobeniusIso.hom := by
  simpa only [restrictOpenHom_comp, restrictOpenHom_map,
    Scheme.Hom.restrictOpenHom_pullbackOpenHom] using
      congrArg (restrictOpenHom hV) e.frobeniusIso_hom_comp_app_last

/-- The restriction of an isomorphism over `U` to a smaller open. -/
def mono (e : IsoOver U E F) (h : U' ≤ U) : IsoOver U' E F where
  toIsoOver := e.toIsoOver.mono (curveOpen_mono f S h)
  frobeniusIso_hom_comp_app_last := by
    simpa only [ModificationChain.IsoOver.mono_app, asIso_hom,
      Scheme.Hom.pullbackOpenHom_restrictOpenHom] using
        e.frobeniusIso_hom_comp_restrictOpenHom_app_last (curveOpen_mono f S h)

@[simp] theorem mono_toIsoOver (e : IsoOver U E F) (h : U' ≤ U) :
    (e.mono h).toIsoOver = e.toIsoOver.mono (curveOpen_mono f S h) := (rfl)

/-- Isomorphisms over `U` are equal if they agree on all bundles. -/
theorem ext_of_app {e e' : IsoOver U E F} (h : ∀ j, (e.app j).hom = (e'.app j).hom) : e = e' :=
  IsoOver.ext (funext fun j ↦ Iso.ext (h j))

/-- Isomorphisms over `U` are equal if they agree on all bundles but the last one, since the last
bundle is the Frobenius twist of the first one. -/
theorem ext_of_app_castSucc {m : ℕ} {c : I → Fin (m + 1)} {E F : GlobalShtuka ha c n x}
    {e e' : IsoOver U E F}
    (h : ∀ j : Fin (m + 1), (e.app j.castSucc).hom = (e'.app j.castSucc).hom) : e = e' := by
  refine ext_of_app fun j ↦ ?_
  induction j using Fin.lastCases with
  | cast j => exact h j
  | last =>
    refine (cancel_epi ((FiniteLocallyFreeSheaf.pullback _).map E.frobeniusIso.hom)).1 ?_
    -- `Fin.castSucc 0` is `0` by unfolding; a rewrite would have to change the types of the bundles
    have h₀ : (e.app 0).hom = (e'.app 0).hom := h 0
    rw [e.frobeniusIso_hom_comp_app_last, e'.frobeniusIso_hom_comp_app_last, h₀]

@[simp] theorem ofIso_refl (U : X.Opens) (E : GlobalShtuka ha c n x) :
    ofIso (Iso.refl E) U = refl U E :=
  ext_of_app fun j ↦ by simp

@[simp] theorem ofIso_symm (e : E ≅ F) (U : X.Opens) : ofIso e.symm U = (ofIso e U).symm :=
  ext_of_app fun j ↦ by simp

@[simp] theorem ofIso_trans (e : E ≅ F) (e' : F ≅ G) (U : X.Opens) :
    ofIso (e ≪≫ e') U = (ofIso e U).trans (ofIso e' U) :=
  ext_of_app fun j ↦ by simp

@[simp] theorem mono_rfl (e : IsoOver U E F) : e.mono le_rfl = e :=
  ext_of_app fun j ↦ by simp

@[simp] theorem mono_mono (e : IsoOver U E F) (h : U' ≤ U) (h' : W ≤ U') :
    (e.mono h).mono h' = e.mono (h'.trans h) :=
  ext_of_app fun j ↦ by simp

@[simp] theorem mono_ofIso (h : U' ≤ U) (e : E ≅ F) : (ofIso e U).mono h = ofIso e U' :=
  ext_of_app fun j ↦ by simp

@[simp] theorem mono_refl (E : GlobalShtuka ha c n x) (h : U' ≤ U) :
    (refl U E).mono h = refl U' E :=
  ext_of_app fun j ↦ by simp

@[simp] theorem mono_symm (e : IsoOver U E F) (h : U' ≤ U) : e.symm.mono h = (e.mono h).symm :=
  ext_of_app fun j ↦ by simp

@[simp] theorem mono_trans (h : U' ≤ U) (e : IsoOver U E F) (e' : IsoOver U F G) :
    (e.trans e').mono h = (e.mono h).trans (e'.mono h) :=
  ext_of_app fun j ↦ by simp

/-- **Isomorphisms of shtukas over opens of the curve glue.** If `W` is the union of `U` and `U'`,
isomorphisms between `E` and `F` over `U` and over `U'` which agree over `U ⊓ U'` are the
restrictions of a unique isomorphism over `W`. -/
theorem existsUnique_mono_eq (hU : U ≤ W) (hU' : U' ≤ W) (hW : W ≤ U ⊔ U') (e : IsoOver U E F)
    (e' : IsoOver U' E F) (h : e.mono (inf_le_left : U ⊓ U' ≤ U) = e'.mono inf_le_right) :
    ∃! r : IsoOver W E F, r.mono hU = e ∧ r.mono hU' = e' := by
  have hV := curveOpen_mono f S hU
  have hV' := curveOpen_mono f S hU'
  have hVW : curveOpen f S W ≤ curveOpen f S U ⊔ curveOpen f S U' :=
    (curveOpen_mono f S hW).trans (curveOpen_sup f S U U').le
  have h₀ : e.toIsoOver.mono inf_le_left = e'.toIsoOver.mono inf_le_right := by
    refine ModificationChain.IsoOver.ext (funext fun j ↦ Iso.ext ?_)
    have hj := congrArg (restrictOpenHom (curveOpen_inf f S U U').ge)
      congr((($h).app j).hom)
    simpa using hj
  obtain ⟨r, ⟨hr, hr'⟩, hu⟩ :=
    ModificationChain.IsoOver.existsUnique_mono_eq hV hV' hVW e.toIsoOver e'.toIsoOver h₀
  have hr₁ (j) : restrictOpenHom hV (r.app j).hom = (e.app j).hom := by simp [← hr]
  have hr₂ (j) : restrictOpenHom hV' (r.app j).hom = (e'.app j).hom := by simp [← hr']
  refine ⟨⟨r, FiniteLocallyFreeSheaf.restrictOpenHom_ext hV hV' hVW ?_ ?_⟩, ⟨?_, ?_⟩,
    fun s hs ↦ IsoOver.ext ?_⟩
  · have he := e.frobeniusIso_hom_comp_app_last
    rw [← hr₁, ← hr₁, Scheme.Hom.pullbackOpenHom_restrictOpenHom] at he
    simpa only [restrictOpenHom_comp, restrictOpenHom_map,
      Scheme.Hom.restrictOpenHom_pullbackOpenHom] using he
  · have he := e'.frobeniusIso_hom_comp_app_last
    rw [← hr₂, ← hr₂, Scheme.Hom.pullbackOpenHom_restrictOpenHom] at he
    simpa only [restrictOpenHom_comp, restrictOpenHom_map,
      Scheme.Hom.restrictOpenHom_pullbackOpenHom] using he
  · exact ext_of_app fun j ↦ by simp [hr₁]
  · exact ext_of_app fun j ↦ by simp [hr₂]
  · exact congrArg _ (hu s.toIsoOver
      ⟨congrArg IsoOver.toIsoOver hs.1, congrArg IsoOver.toIsoOver hs.2⟩)

section Pullback

variable {X' : Scheme.{u}} {f' : X' ⟶ Spec (.of k)} {S' : Over (Spec (.of k))} {I' : Type*}
  [Fintype I'] {c' : I' → Fin m} {x' : I' → (S' ⟶ Over.mk f')} {V : X'.Opens}

/-! The chain of a pulled-back shtuka is the pulled-back chain, and its bundles are the pulled-back
bundles, only by unfolding `GlobalShtuka.pullback`. So the pullback of an isomorphism over an open
is defined as an isomorphism of pulled-back chains, and in this section the equations for it are
composed as terms from those for isomorphisms of chains over an open, for `pullback` and for
`mono`. -/

private theorem mono_pullback_app_hom {C D : ModificationChain n (legsCompl c x)}
    (e : ModificationChain.IsoOver (curveOpen f S U) C D)
    (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
    (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j)
    (hV : curveOpen f' S' V ≤ Φ ⁻¹ᵁ curveOpen f S U) (j : Fin (m + 1)) :
    (((e.pullback Φ h h).mono hV).app j).hom = pullbackOpenHom Φ hV (e.app j).hom :=
  (congrArg Iso.hom (ModificationChain.IsoOver.mono_app _ hV j)).trans <|
    (congrArg (restrictOpenHom hV) (e.pullback_app_hom Φ h h j)).trans
      (Scheme.Hom.restrictOpenHom_pullbackOpenHom Φ hV le_rfl _)

/-- **Pullback of isomorphisms over an open.** Let `Φ : S' × X' ⟶ S × X` be a morphism which
commutes with the partial Frobenius maps and sends `S' × V` into `S × U`. The pullback along `Φ` of
an isomorphism of shtukas over `U` is an isomorphism over `V` of the pulled-back shtukas. -/
protected def pullback (e : IsoOver U E F)
    (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
    (hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
      Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
    (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j)
    (hV : curveOpen f' S' V ≤ Φ ⁻¹ᵁ curveOpen f S U) :
    IsoOver V ((GlobalShtuka.pullback Φ hΦ h).obj E) ((GlobalShtuka.pullback Φ hΦ h).obj F) where
  toIsoOver := (e.toIsoOver.pullback Φ h h).mono hV
  frobeniusIso_hom_comp_app_last := by
    have h₁ := congrArg (pullbackOpenHom Φ hV) e.frobeniusIso_hom_comp_app_last
    simp only [Scheme.Hom.pullbackOpenHom_comp, Scheme.Hom.pullbackOpenHom_map] at h₁
    have h₂ := CommSq.pullbackOpenHom_pullbackOpenHom ⟨hΦ.symm⟩
      (partialFrobenius_preimage_curveOpen f S ha U).ge hV
      (partialFrobenius_preimage_curveOpen f' S' ha V).ge hV (e.app 0).hom
    have h₃ := (Iso.eq_comp_inv ((FiniteLocallyFreeSheaf.pullback _).mapIso
      ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hΦ⟩).app (F.chain.bundle 0).obj))).1
        (h₂.trans (Category.assoc _ _ _).symm)
    rw [pullback_obj_frobeniusIso, pullback_obj_frobeniusIso, mono_pullback_app_hom,
      mono_pullback_app_hom]
    exact (CommSq.vert_comp_w_of_eq h₃ h₁.symm (Functor.map_comp _ _ _).symm
      (Functor.map_comp _ _ _).symm).symm

variable (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
  (hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
    Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
  (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j)
  (hV : curveOpen f' S' V ≤ Φ ⁻¹ᵁ curveOpen f S U)

theorem pullback_toIsoOver (e : IsoOver U E F) : (e.pullback Φ hΦ h hV).toIsoOver =
    (e.toIsoOver.pullback Φ h h).mono hV := (rfl)

@[simp] theorem pullback_app_hom (e : IsoOver U E F) (j : Fin (m + 1)) :
    ((e.pullback Φ hΦ h hV).app j).hom = pullbackOpenHom Φ hV (e.app j).hom :=
  mono_pullback_app_hom e.toIsoOver Φ h hV j

@[simp] theorem pullback_app_inv (e : IsoOver U E F) (j : Fin (m + 1)) :
    ((e.pullback Φ hΦ h hV).app j).inv = pullbackOpenHom Φ hV (e.app j).inv :=
  (congrArg Iso.inv (ModificationChain.IsoOver.mono_app _ hV j)).trans <|
    (FiniteLocallyFreeSheaf.restrictOpenHom_inv hV _).symm.trans <|
      (congrArg (restrictOpenHom hV) ((IsIso.Iso.inv_hom _).trans
        (e.toIsoOver.pullback_app_inv Φ h h j))).trans
          (Scheme.Hom.restrictOpenHom_pullbackOpenHom Φ hV le_rfl _)

@[simp] theorem pullback_ofIso (e : E ≅ F) : (ofIso e U).pullback Φ hΦ h hV =
    ofIso ((GlobalShtuka.pullback Φ hΦ h).mapIso e) V :=
  IsoOver.ext <| congrArg ModificationChain.IsoOver.app <|
    (congrArg (·.mono hV) (ModificationChain.IsoOver.pullback_ofIso (C := E.chain) (D := F.chain)
      ((forget ha c n x).mapIso e) (curveOpen f S U) Φ h)).trans
        (ModificationChain.IsoOver.mono_ofIso _ hV)

@[simp] theorem pullback_refl (E : GlobalShtuka ha c n x) : (refl U E).pullback Φ hΦ h hV =
    refl V ((GlobalShtuka.pullback Φ hΦ h).obj E) :=
  IsoOver.ext <| congrArg ModificationChain.IsoOver.app <|
    (congrArg (·.mono hV) (ModificationChain.IsoOver.pullback_refl _ E.chain Φ h)).trans
      (ModificationChain.IsoOver.mono_refl _ hV)

@[simp] theorem pullback_symm (e : IsoOver U E F) :
    e.symm.pullback Φ hΦ h hV = (e.pullback Φ hΦ h hV).symm :=
  IsoOver.ext <| congrArg ModificationChain.IsoOver.app <|
    (congrArg (·.mono hV) (e.toIsoOver.pullback_symm Φ h h)).trans
      (ModificationChain.IsoOver.mono_symm _ hV)

@[simp] theorem pullback_trans (e : IsoOver U E F) (e' : IsoOver U F G) :
    (e.trans e').pullback Φ hΦ h hV = (e.pullback Φ hΦ h hV).trans (e'.pullback Φ hΦ h hV) :=
  IsoOver.ext <| congrArg ModificationChain.IsoOver.app <|
    (congrArg (·.mono hV) (e.toIsoOver.pullback_trans e'.toIsoOver (fun _ ↦ inf_le_right) Φ h h h
      fun _ ↦ inf_le_right)).trans (ModificationChain.IsoOver.mono_trans _ _ _ hV)

/-- Restricting an isomorphism over `U` to `U'` and pulling it back to an open `V'` is restricting
its pullback to `V'`. -/
-- Not a `simp` lemma: the left-hand side does not determine the open `V`.
theorem pullback_mono (e : IsoOver U E F) {V' : X'.Opens} (hU : U' ≤ U) (hV' : V' ≤ V)
    (h' : curveOpen f' S' V' ≤ Φ ⁻¹ᵁ curveOpen f S U') :
    (e.mono hU).pullback Φ hΦ h h' = (e.pullback Φ hΦ h hV).mono hV' :=
  IsoOver.ext <| congrArg ModificationChain.IsoOver.app <|
    (congrArg (·.mono h') (e.toIsoOver.pullback_mono (curveOpen_mono f S hU) Φ h h)).trans <|
      (ModificationChain.IsoOver.mono_mono _ _ _).trans
        (ModificationChain.IsoOver.mono_mono _ hV (curveOpen_mono f' S' hV')).symm

end Pullback

end IsoOver

section PullbackNaturality

variable {U : X.Opens} {E F : GlobalShtuka ha c n x}

/-- The identification of the pullback along a morphism equal to the identity with the identity
functor is natural for isomorphisms over opens of `X`. -/
theorem pullbackIsoRestrictOfEq_naturality_isoOver
    {Φ : Limits.pullback S.hom f ⟶ Limits.pullback S.hom f} (hΦ : Φ = 𝟙 _) (e : IsoOver U E F) :
    (e.pullback Φ (by rw [hΦ, Category.comp_id, Category.id_comp]) (fun _ ↦ by simp [hΦ])
        (by simp [hΦ])).trans
          (.ofIso ((pullbackIsoRestrictOfEq hΦ (fun _ ↦ le_rfl) ≪≫ restrictRefl).app F) U) =
      (IsoOver.ofIso
        ((pullbackIsoRestrictOfEq hΦ (fun _ ↦ le_rfl) ≪≫ restrictRefl).app E) U).trans e := by
  subst hΦ
  refine IsoOver.ext_of_app fun j ↦ ?_
  have h₁ := pullbackOpenHom_id_comp_pullbackId_hom_app (le_refl (curveOpen f S U)) (e.app j).hom
  rw [FiniteLocallyFreeSheaf.restrictOpenHom_rfl] at h₁
  -- components of a composite of morphisms of shtukas are composites of components, by definition
  have h₂ (E : GlobalShtuka ha c n x) :
      ((pullbackIsoRestrictOfEq (Eq.refl (𝟙 _)) (fun _ ↦ le_rfl) ≪≫
        restrictRefl).app E).hom.hom.hom.app j =
          (FiniteLocallyFreeSheaf.pullbackId _).hom.app (E.chain.bundle j).obj := by
    rw [← FiniteLocallyFreeSheaf.pullbackIsoIdOfEq_rfl]
    exact (congrArg₂ (· ≫ ·)
      ((congrArg (ModificationChain.Hom.app · j)
        (pullbackIsoRestrictOfEq_hom_app_hom_hom _ _ E)).trans
          (ModificationChain.pullbackIsoRestrictOfEq_hom_app_app _ _ E.chain j))
      ((congrArg (ModificationChain.Hom.app · j) (restrictRefl_hom_app_hom_hom E)).trans
        (ModificationChain.restrictRefl_hom_app_app E.chain j))).trans (Category.comp_id _)
  simp only [IsoOver.trans_toIsoOver, ModificationChain.IsoOver.trans_app, Iso.trans_hom,
    IsoOver.ofIso_app_hom, h₂, IsoOver.pullback_app_hom]
  -- the bundles of a pulled-back shtuka are the pulled-back bundles only by unfolding
  exact h₁

variable {X' X'' : Scheme.{u}} {f' : X' ⟶ Spec (.of k)} {f'' : X'' ⟶ Spec (.of k)}
  {S' S'' : Over (Spec (.of k))} {I' I'' : Type*} [Fintype I'] [Fintype I'']
  {c' : I' → Fin m} {x' : I' → (S' ⟶ Over.mk f')} {c'' : I'' → Fin m}
  {x'' : I'' → (S'' ⟶ Over.mk f'')} {V : X'.Opens} {W : X''.Opens}
  {Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f}
  {hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
    Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha}
  {Ψ : Limits.pullback S''.hom f'' ⟶ Limits.pullback S'.hom f'}
  {hΨ : partialFrobenius (IsPullback.of_hasPullback S''.hom f'').flip ha ≫ Ψ =
    Ψ ≫ partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha}
  {Θ : Limits.pullback S''.hom f'' ⟶ Limits.pullback S.hom f}

/-- The comparison `pullbackCompIsoOfEq` of the pullback along `Φ` and then along `Ψ` with the
pullback along a morphism equal to `Ψ ≫ Φ` is natural for isomorphisms over opens of `X`. -/
theorem pullbackCompIsoOfEq_naturality_isoOver (hΘ : Ψ ≫ Φ = Θ)
    (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j)
    (h' : ∀ j, legsCompl c'' x'' j ≤ Ψ ⁻¹ᵁ legsCompl c' x' j)
    (hV : curveOpen f' S' V ≤ Φ ⁻¹ᵁ curveOpen f S U)
    (hW : curveOpen f'' S'' W ≤ Ψ ⁻¹ᵁ curveOpen f' S' V) (e : IsoOver U E F) :
    ((e.pullback Φ hΦ h hV).pullback Ψ hΨ h' hW).trans
        (.ofIso ((pullbackCompIsoOfEq (hΦ := hΦ) (hΨ := hΨ) h hΘ h').app F) W) =
      (IsoOver.ofIso ((pullbackCompIsoOfEq (hΦ := hΦ) (hΨ := hΨ) h hΘ h').app E) W).trans
        (e.pullback Θ (by rw [← hΘ, reassoc_of% hΨ, hΦ, Category.assoc])
          (fun j ↦ ((h' j).trans (Ψ.preimage_mono (h j))).trans_eq
            (by rw [← hΘ, Scheme.Hom.comp_preimage]))
          ((hW.trans (Ψ.preimage_mono hV)).trans_eq
            (by rw [← hΘ, Scheme.Hom.comp_preimage]))) := by
  subst hΘ
  refine IsoOver.ext_of_app fun j ↦ ?_
  have h₁ := Scheme.Hom.pullbackOpenHom_comp_base Φ Ψ hV hW (e.app j).hom
  simp only [IsoOver.trans_toIsoOver, ModificationChain.IsoOver.trans_app, Iso.trans_hom,
    IsoOver.ofIso_app_hom, Iso.app_hom, IsoOver.pullback_app_hom,
    pullbackCompIsoOfEq_hom_app_hom_hom_app, FiniteLocallyFreeSheaf.pullbackCompIsoOfEq_rfl]
  -- the bundles of a pulled-back shtuka are the pulled-back bundles only by unfolding
  exact h₁

end PullbackNaturality

/-- An isomorphism of shtukas over the whole of `X` is an isomorphism of shtukas. -/
def isoOverTopEquiv {E F : GlobalShtuka ha c n x} : IsoOver ⊤ E F ≃ (E ≅ F) where
  toFun e := isoMk (ModificationChain.isoOverTopEquiv
      (e.toIsoOver.mono (curveOpen_top f S).ge)) (by
    have := FiniteLocallyFreeSheaf.isEquivalence_pullback_ι_of_eq_top (curveOpen_top f S)
    refine (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (curveOpen f S ⊤))).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, ← Scheme.Hom.pullbackOpenHom_map _
      (partialFrobenius_preimage_curveOpen f S ha ⊤).ge]
    simpa using e.frobeniusIso_hom_comp_app_last)
  invFun e := .ofIso e ⊤
  left_inv e := IsoOver.ext_of_app fun j ↦ by simp
  right_inv e := Iso.ext <| hom_ext fun j ↦ by
    have := FiniteLocallyFreeSheaf.isEquivalence_pullback_ι_of_eq_top (curveOpen_top f S)
    refine (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (curveOpen f S ⊤))).map_injective ?_
    simp

@[simp] theorem isoOverTopEquiv_symm_apply {E F : GlobalShtuka ha c n x} (e : E ≅ F) :
    isoOverTopEquiv.symm e = .ofIso e ⊤ := (rfl)

@[simp] theorem isoOverTopEquiv_ofIso {E F : GlobalShtuka ha c n x} (e : E ≅ F) :
    isoOverTopEquiv (.ofIso e ⊤) = e := isoOverTopEquiv.apply_symm_apply e

/-- The isomorphism of shtukas given by an isomorphism `e` over the whole of `X` restricts to `e` on
every open. -/
@[simp] theorem pullback_map_isoOverTopEquiv_hom_hom_hom_app {E F : GlobalShtuka ha c n x}
    (e : IsoOver ⊤ E F) (V : (Limits.pullback S.hom f).Opens) (j : Fin (m + 1)) :
    (FiniteLocallyFreeSheaf.pullback V.ι).map ((isoOverTopEquiv e).hom.hom.hom.app j) =
      restrictOpenHom (le_top.trans (curveOpen_top f S).ge) (e.app j).hom := by
  obtain ⟨e, rfl⟩ := isoOverTopEquiv.symm.surjective e
  simp

@[simp] theorem pullback_map_isoOverTopEquiv_inv_hom_hom_app {E F : GlobalShtuka ha c n x}
    (e : IsoOver ⊤ E F) (V : (Limits.pullback S.hom f).Opens) (j : Fin (m + 1)) :
    (FiniteLocallyFreeSheaf.pullback V.ι).map ((isoOverTopEquiv e).inv.hom.hom.app j) =
      restrictOpenHom (le_top.trans (curveOpen_top f S).ge) (e.app j).inv := by
  obtain ⟨e, rfl⟩ := isoOverTopEquiv.symm.surjective e
  simp

@[simp] theorem isoOverTopEquiv_refl (E : GlobalShtuka ha c n x) :
    isoOverTopEquiv (.refl ⊤ E) = Iso.refl E := by
  rw [← IsoOver.ofIso_refl, isoOverTopEquiv_ofIso]

@[simp] theorem isoOverTopEquiv_symm {E F : GlobalShtuka ha c n x} (e : IsoOver ⊤ E F) :
    isoOverTopEquiv e.symm = (isoOverTopEquiv e).symm := by
  obtain ⟨e, rfl⟩ := isoOverTopEquiv.symm.surjective e
  simp [← IsoOver.ofIso_symm]

@[simp] theorem isoOverTopEquiv_trans {E F G : GlobalShtuka ha c n x} (e : IsoOver ⊤ E F)
    (e' : IsoOver ⊤ F G) :
    isoOverTopEquiv (e.trans e') = isoOverTopEquiv e ≪≫ isoOverTopEquiv e' := by
  obtain ⟨e, rfl⟩ := isoOverTopEquiv.symm.surjective e
  obtain ⟨e', rfl⟩ := isoOverTopEquiv.symm.surjective e'
  simp [← IsoOver.ofIso_trans]

/-- **Global shtukas glue along two opens of the curve.** Let `U` and `U'` cover `X`, and let `e` be
an isomorphism over `U ⊓ U'` between global shtukas `E` and `F` with the same legs. Then there is a
global shtuka with these legs which is isomorphic to `E` over `U` and to `F` over `U'`, compatibly
with `e`. -/
theorem exists_glue {U U' : X.Opens} (hU : U ⊔ U' = ⊤) {E F : GlobalShtuka ha c n x}
    (e : IsoOver (U ⊓ U') E F) :
    ∃ (G : GlobalShtuka ha c n x) (s : IsoOver U G E) (t : IsoOver U' G F),
      (s.mono inf_le_left).trans e = t.mono inf_le_right := by
  have hV : curveOpen f S U ⊔ curveOpen f S U' = ⊤ := by
    rw [← curveOpen_sup, hU, curveOpen_top]
  obtain ⟨C, s, t, hst⟩ := ModificationChain.exists_glue (U := legsCompl c x) hV
    (fun _ ↦ inf_le_right) (fun _ ↦ inf_le_right)
    (e.toIsoOver.mono (curveOpen_inf f S U U').ge)
  have hst' (j) : restrictOpenHom inf_le_left (s.app j).hom ≫
      restrictOpenHom (curveOpen_inf f S U U').ge (e.app j).hom =
        restrictOpenHom inf_le_right (t.app j).hom := by simpa using hst j
  have hle : curveOpen f S U ⊓ curveOpen f S U' ≤
      partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ
        (curveOpen f S U ⊓ curveOpen f S U') := by
    rw [← curveOpen_inf, partialFrobenius_preimage_curveOpen]
  have ht : pullbackOpenHom _ (inf_le_right.trans
        (partialFrobenius_preimage_curveOpen f S ha U').ge) (t.app 0).hom =
      pullbackOpenHom _ (inf_le_left.trans
        (partialFrobenius_preimage_curveOpen f S ha U).ge) (s.app 0).hom ≫
      pullbackOpenHom _ ((curveOpen_inf f S U U').ge.trans
        (partialFrobenius_preimage_curveOpen f S ha _).ge) (e.app 0).hom := by
    simpa only [Scheme.Hom.pullbackOpenHom_comp, Scheme.Hom.pullbackOpenHom_restrictOpenHom] using
      (congrArg (pullbackOpenHom _ hle) (hst' 0)).symm
  -- The Frobenius isomorphisms of `E` and `F`, transported to the glued bundles, agree over the
  -- intersection.
  obtain ⟨φ, hφ, hφ'⟩ := FiniteLocallyFreeSheaf.exists_iso_pullback_map_eq_of_sup_eq_top hV
    (E := (frobeniusTwist f S ha).obj (C.bundle 0).obj) (F := (C.bundle (Fin.last m)).obj)
    (((asIso (pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge
      (s.app 0).hom) :) ≪≫ (FiniteLocallyFreeSheaf.pullback _).mapIso E.frobeniusIso) ≪≫
        (s.app (Fin.last m)).symm)
    (((asIso (pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U').ge
      (t.app 0).hom) :) ≪≫ (FiniteLocallyFreeSheaf.pullback _).mapIso F.frobeniusIso) ≪≫
        (t.app (Fin.last m)).symm) (by
      simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom, restrictOpenHom_comp,
        restrictOpenHom_map, Scheme.Hom.restrictOpenHom_pullbackOpenHom, ← IsIso.Iso.inv_hom,
        FiniteLocallyFreeSheaf.restrictOpenHom_inv, ← hst', IsIso.inv_comp, ht, Category.assoc,
        ← reassoc_of% e.frobeniusIso_hom_comp_restrictOpenHom_app_last (curveOpen_inf f S U U').ge,
        IsIso.hom_inv_id_assoc])
  refine ⟨mk C φ, ⟨s, ?_⟩, ⟨t, ?_⟩, IsoOver.ext_of_app fun j ↦ ?_⟩
  -- The chain of `mk C φ` is `C` by definition, and its Frobenius isomorphism is `φ`.
  · exact (congrArg (fun e : _ ≅ _ ↦ (FiniteLocallyFreeSheaf.pullback _).map e.hom ≫ _)
      (mk_frobeniusIso C φ)).trans ((Iso.eq_comp_inv _).mp hφ)
  · exact (congrArg (fun e : _ ≅ _ ↦ (FiniteLocallyFreeSheaf.pullback _).map e.hom ≫ _)
      (mk_frobeniusIso C φ)).trans ((Iso.eq_comp_inv _).mp hφ')
  · have hj := congrArg (restrictOpenHom (curveOpen_inf f S U U').le) (hst' j)
    simp only [restrictOpenHom_comp, restrictOpenHom_trans,
      FiniteLocallyFreeSheaf.restrictOpenHom_rfl] at hj
    simp only [IsoOver.trans_toIsoOver, IsoOver.mono_toIsoOver,
      ModificationChain.IsoOver.trans_app, Iso.trans_hom]
    exact (congrArg (fun e : _ ≅ _ ↦ e.hom ≫ _) (s.mono_app _ j)).trans
      (hj.trans (congrArg Iso.hom (t.mono_app _ j)).symm)

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
