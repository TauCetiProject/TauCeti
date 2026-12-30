/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.PullbackSection

/-!
# Framed chains of modifications of vector bundles

A framed chain of modifications is a chain of modifications `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of vector bundles
of rank `n` on a scheme `X` together with a trivialization `𝒪_X^n ≅ E_k` of the last bundle. The
trivialization is recorded by the images of the basis sections, a family of `n` global sections
which freely generates `E_k`, so that a framed chain is pulled back by pulling back the chain and
these sections.

When the modifications are isomorphisms over sufficiently dense opens, framed chains have no
nontrivial automorphisms, so that isomorphism classes of framed chains lose no information.

## Main declarations

* `TauCeti.AlgebraicGeometry.FramedModificationChain`: framed chains of modifications;
* `TauCeti.AlgebraicGeometry.FramedModificationChain.trivialization`,
  `TauCeti.AlgebraicGeometry.FramedModificationChain.ofTrivialization`: the trivialization of the
  last bundle, and the framed chain with a given trivialization;
* `TauCeti.AlgebraicGeometry.FramedModificationChain.subsingleton_hom`: rigidity;
* `TauCeti.AlgebraicGeometry.FramedModificationChain.trivialIsoMk`: isomorphisms from the trivial
  framed chain;
* `TauCeti.AlgebraicGeometry.FramedModificationChain.nonempty_iso_trivial_of_modification_eq_map`:
  framed chains whose modifications are restrictions of isomorphisms of bundles are trivial;
* `TauCeti.AlgebraicGeometry.FramedModificationChain.restrict`,
  `TauCeti.AlgebraicGeometry.FramedModificationChain.pullback`: restriction to smaller opens and
  pullback along a morphism of schemes.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 1.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Hom
open Scheme.Opens (ι)

universe u

noncomputable section

variable {X Y Z : Scheme.{u}} {n k : ℕ}

/-- A **framed chain of modifications**: a chain of modifications `E₀ ⤳ ⋯ ⤳ E_k` of rank `n` with a
trivialization of the last bundle `E_k`, given by `n` global sections which freely generate it. -/
structure FramedModificationChain (n : ℕ) {k : ℕ} (U : Fin k → X.Opens) extends
    ModificationChain n U where
  /-- The global sections of the last bundle forming its frame. -/
  frame : ULift.{u} (Fin n) → Γ((bundle (Fin.last k)).obj.obj, ⊤)
  /-- The frame freely generates the last bundle. -/
  isIso_frame : IsIso ((bundle (Fin.last k)).obj.obj.sectionEvaluation frame)

namespace FramedModificationChain

variable {U V : Fin k → X.Opens}

/-- A morphism of framed chains is a morphism of chains carrying the frame to the frame. -/
@[ext]
structure Hom (C D : FramedModificationChain n U) where
  /-- The underlying morphism of chains. -/
  toChain : C.toModificationChain ⟶ D.toModificationChain
  /-- The morphism of last bundles carries the frame to the frame. -/
  app_frame (i : ULift.{u} (Fin n)) :
    (toChain.app (Fin.last k)).hom.app ⊤ (C.frame i) = D.frame i

attribute [simp] Hom.app_frame

instance : Category (FramedModificationChain n U) where
  Hom := Hom
  id C := { toChain := 𝟙 _, app_frame := by simp }
  comp {C D E} f g := {
    toChain := f.toChain ≫ g.toChain
    app_frame := by simp }

@[simp] lemma id_toChain (C : FramedModificationChain n U) : Hom.toChain (𝟙 C) = 𝟙 _ := (rfl)

@[simp, reassoc] lemma comp_toChain {C D E : FramedModificationChain n U} (f : C ⟶ D) (g : D ⟶ E) :
    Hom.toChain (f ≫ g) = f.toChain ≫ g.toChain := (rfl)

/-- An endomorphism of the last bundle equal to the identity carries the frame to itself. -/
private lemma app_frame_of_eq_id (C : FramedModificationChain n U)
    {φ : (C.bundle (Fin.last k)).obj ⟶ (C.bundle (Fin.last k)).obj} (hφ : φ = 𝟙 _)
    (i : ULift.{u} (Fin n)) :
    φ.hom.app ⊤ (C.frame i) = C.frame i := by
  simp [hφ]

@[ext] lemma hom_ext {C D : FramedModificationChain n U} {f g : C ⟶ D}
    (h : f.toChain = g.toChain) : f = g :=
  Hom.ext h

variable (n U) in
/-- The functor forgetting the frame. -/
@[expose, simps]
def forget : FramedModificationChain n U ⥤ ModificationChain n U where
  obj C := C.toModificationChain
  map f := f.toChain

/-- An isomorphism of chains which carries the frame to the frame is an isomorphism of framed
chains. -/
@[expose, simps]
def isoMk {C D : FramedModificationChain n U}
    (e : C.toModificationChain ≅ D.toModificationChain)
    (h : ∀ i, (e.hom.app (Fin.last k)).hom.app ⊤ (C.frame i) = D.frame i) : C ≅ D where
  hom := { toChain := e.hom, app_frame := h }
  inv := {
    toChain := e.inv
    app_frame i := by
      have he : e.hom.app (Fin.last k) ≫ e.inv.app (Fin.last k) = 𝟙 _ := by
        rw [← ModificationChain.comp_app, e.hom_inv_id, ModificationChain.id_app]
      rw [← h i]
      simpa using app_frame_of_eq_id C he i }

/-- Isomorphisms between the chains underlying `F.obj C` and `G.obj C`, natural in the framed chain
`C` and carrying frames to frames, give an isomorphism of functors `F ≅ G`. Below `F` and `G` act on
the underlying chains by functors `F'` and `G'` of chains, by definition, and the naturality squares
are those of an isomorphism `F' ≅ G'`. -/
private def natIsoMk {X' : Scheme.{u}} {U' : Fin k → X'.Opens}
    {F G : FramedModificationChain n U ⥤ FramedModificationChain n U'}
    (e : ∀ C, (F.obj C).toModificationChain ≅ (G.obj C).toModificationChain)
    (h : ∀ C i, ((e C).hom.app (Fin.last k)).hom.app ⊤ ((F.obj C).frame i) = (G.obj C).frame i)
    (he : ∀ {C D} (f : C ⟶ D), (F.map f).toChain ≫ (e D).hom = (e C).hom ≫ (G.map f).toChain) :
    F ≅ G :=
  NatIso.ofComponents (fun C ↦ isoMk (e C) (h C)) fun f ↦ hom_ext <| by
    rw [comp_toChain, comp_toChain, isoMk_hom_toChain, isoMk_hom_toChain, he]

section Trivialization

/-- The trivialization `𝒪_X^n ≅ E_k` of the last bundle given by the frame. -/
def trivialization (C : FramedModificationChain n U) :
    free X (ULift.{u} (Fin n)) ≅ (C.bundle (Fin.last k)).obj :=
  ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree X)
    (@asIso X.Modules _ _ _ _ C.isIso_frame)

/-- The trivialization of the last bundle is the evaluation of the frame. -/
@[simp]
lemma trivialization_hom_hom (C : FramedModificationChain n U) :
    C.trivialization.hom.hom = (C.bundle (Fin.last k)).obj.obj.sectionEvaluation C.frame := (rfl)

/-- A morphism of last bundles carries the frame to the frame if and only if it commutes with the
trivializations. -/
lemma app_frame_iff {C D : FramedModificationChain n U}
    (φ : (C.bundle (Fin.last k)).obj ⟶ (D.bundle (Fin.last k)).obj) :
    (∀ i, φ.hom.app ⊤ (C.frame i) = D.frame i) ↔
      C.trivialization.hom ≫ φ = D.trivialization.hom := by
  have h : (C.trivialization.hom ≫ φ).hom = (D.bundle (Fin.last k)).obj.obj.sectionEvaluation
      fun i ↦ φ.hom.app ⊤ (C.frame i) := by
    rw [ObjectProperty.FullSubcategory.comp_hom, trivialization_hom_hom]
    -- By definition the module underlying `free X _` is Mathlib's free module.
    exact Scheme.Modules.sectionEvaluation_comp _ _ _
  refine ⟨fun hφ ↦ ObjectProperty.hom_ext _ ?_, fun hφ i ↦ ?_⟩
  · rw [h, trivialization_hom_hom, funext hφ]
  refine congrFun (Scheme.Modules.sectionEvaluation_injective _ (h.symm.trans ?_)) i
  rw [hφ, trivialization_hom_hom]

/-- Morphisms of framed chains commute with the trivializations of the last bundles. -/
@[reassoc (attr := simp)]
lemma trivialization_hom_comp_app_last {C D : FramedModificationChain n U} (f : C ⟶ D) :
    C.trivialization.hom ≫ f.toChain.app (Fin.last k) = D.trivialization.hom :=
  (app_frame_iff _).mp f.app_frame

/-- The framed chain given by a chain of modifications and a trivialization `𝒪_X^n ≅ E_k` of its
last bundle. -/
@[expose, simps toModificationChain]
def ofTrivialization (C : ModificationChain n U)
    (e : free X (ULift.{u} (Fin n)) ≅ (C.bundle (Fin.last k)).obj) :
    FramedModificationChain n U where
  toModificationChain := C
  frame i := (C.bundle (Fin.last k)).obj.obj.unitHomEquivTop (SheafOfModules.ιFree i ≫ e.hom.hom)
  isIso_frame := by
    have h : IsIso ((ObjectProperty.ι _).map e.hom) := inferInstance
    rwa [ObjectProperty.ι_map, ← Scheme.Modules.sectionEvaluation_unitHomEquivTop _ e.hom.hom] at h

@[simp] lemma trivialization_ofTrivialization (C : ModificationChain n U)
    (e : free X (ULift.{u} (Fin n)) ≅ (C.bundle (Fin.last k)).obj) :
    (ofTrivialization C e).trivialization = e := by
  refine Iso.ext (ObjectProperty.hom_ext _ ?_)
  rw [trivialization_hom_hom]
  -- By definition of `ofTrivialization` the frame consists of the images of the basis sections.
  exact Scheme.Modules.sectionEvaluation_unitHomEquivTop _ _

@[simp] lemma ofTrivialization_trivialization (C : FramedModificationChain n U) :
    ofTrivialization C.toModificationChain C.trivialization = C := by
  obtain ⟨C, s, hs⟩ := C
  refine congr(⟨C, $(funext fun i ↦ ?_), _⟩)
  -- By definition the `i`-th section of the frame on the left is the image of the `i`-th basis
  -- section under the evaluation of `s`.
  exact (Equiv.eq_symm_apply _).mp
    (Scheme.Modules.ιFree_sectionEvaluation (C.bundle (Fin.last k)).obj.obj s i)

variable (n U) in
/-- The trivial framed chain: the trivial chain with the identity trivialization of its last
bundle. -/
@[expose, simps! toModificationChain]
def trivial : FramedModificationChain n U :=
  ofTrivialization (.trivial n U) (Iso.refl _)

@[simp] lemma trivialization_trivial : (trivial n U).trivialization = Iso.refl _ :=
  trivialization_ofTrivialization _ _

/-- Trivializations of all the bundles of a framed chain, carried to each other by the modifications
and equal to the given one on the last bundle, give an isomorphism from the trivial framed chain. -/
def trivialIsoMk {C : FramedModificationChain n U}
    (e : ∀ j, free X (ULift.{u} (Fin n)) ≅ (C.bundle j).obj)
    (h : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e j.castSucc).hom ≫
        (C.modification j).hom =
      (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e j.succ).hom)
    (he : e (Fin.last k) = C.trivialization) : trivial n U ≅ C :=
  isoMk (ModificationChain.trivialIsoMk e h) ((app_frame_iff _).mpr (by
    rw [ModificationChain.trivialIsoMk_hom_app, he, trivialization_trivial, Iso.refl_hom]
    -- The last bundle of the trivial chain is `𝒪_X^n` by definition.
    exact Category.id_comp _))

@[simp] lemma trivialIsoMk_hom_toChain {C : FramedModificationChain n U}
    (e : ∀ j, free X (ULift.{u} (Fin n)) ≅ (C.bundle j).obj)
    (h : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e j.castSucc).hom ≫
        (C.modification j).hom =
      (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e j.succ).hom)
    (he : e (Fin.last k) = C.trivialization) :
    (trivialIsoMk e h he).hom.toChain = (ModificationChain.trivialIsoMk e h).hom := (rfl)

@[simp] lemma trivialIsoMk_inv_toChain {C : FramedModificationChain n U}
    (e : ∀ j, free X (ULift.{u} (Fin n)) ≅ (C.bundle j).obj)
    (h : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e j.castSucc).hom ≫
        (C.modification j).hom =
      (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e j.succ).hom)
    (he : e (Fin.last k) = C.trivialization) :
    (trivialIsoMk e h he).inv.toChain = (ModificationChain.trivialIsoMk e h).inv := (rfl)

/-- Two morphisms between the same framed chains agree on the last bundle. -/
theorem app_last_eq {C D : FramedModificationChain n U} (f g : C ⟶ D) :
    f.toChain.app (Fin.last k) = g.toChain.app (Fin.last k) := by
  rw [← cancel_epi C.trivialization.hom, trivialization_hom_comp_app_last,
    trivialization_hom_comp_app_last]

/-- **Framed chains are rigid**: when restriction to each of the opens `U_j` is faithful, there is
at most one morphism between two framed chains. In particular the only automorphism of a framed
chain is the identity. -/
theorem subsingleton_hom (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι (U j))).Faithful)
    (C D : FramedModificationChain n U) : Subsingleton (C ⟶ D) :=
  ⟨fun f g ↦ hom_ext (ModificationChain.hom_ext_of_app hU _ (app_last_eq f g))⟩

/-- A framed chain whose modifications are restrictions of isomorphisms of bundles on `X` is
isomorphic to the trivial one. -/
theorem nonempty_iso_trivial_of_modification_eq_map (C : FramedModificationChain n U)
    (φ : ∀ j : Fin k, (C.bundle j.castSucc).obj ≅ (C.bundle j.succ).obj)
    (hφ : ∀ j, (C.modification j).hom =
      (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (φ j).hom) :
    Nonempty (trivial n U ≅ C) := by
  obtain ⟨e, he⟩ := C.toModificationChain.exists_const_iso_of_modification_eq_map φ hφ
  let t : (ModificationChain.const n U).obj (FixedRank.free X n) ≅
      (ModificationChain.const n U).obj (C.bundle (Fin.last k)) :=
    (ModificationChain.const n U).mapIso (ObjectProperty.isoMk _ C.trivialization)
  have h : (t ≪≫ e).hom.app (Fin.last k) = C.trivialization.hom := by
    rw [Iso.trans_hom, ModificationChain.comp_app, he]
    exact Category.comp_id _
  -- The trivial chain is the constant chain of `𝒪_X^n`, by definition.
  refine ⟨isoMk (t ≪≫ e :) ((app_frame_iff _).mpr ?_)⟩
  rw [trivialization_trivial]
  exact (Category.id_comp _).trans h

/-- A framed chain whose modifications are defined on all of `X` is isomorphic to the trivial one.
-/
theorem nonempty_iso_trivial (hU : ∀ j, U j = ⊤) (C : FramedModificationChain n U) :
    Nonempty (trivial n U ≅ C) :=
  have (j : Fin k) := isEquivalence_pullback_ι_of_eq_top (hU j)
  C.nonempty_iso_trivial_of_modification_eq_map
    (fun j ↦ (FiniteLocallyFreeSheaf.pullback (ι (U j))).preimageIso (C.modification j)) (by simp)

end Trivialization

section Restrict

/-- Restriction of the modifications of a framed chain to smaller opens `V_j ≤ U_j`. The bundles and
the frame are unchanged. -/
@[expose, simps obj_toModificationChain obj_frame map_toChain]
def restrict (h : ∀ j, V j ≤ U j) :
    FramedModificationChain n U ⥤ FramedModificationChain n V where
  obj C := {
    toModificationChain := (ModificationChain.restrict h).obj C.toModificationChain
    frame := C.frame
    isIso_frame := C.isIso_frame }
  map f := { toChain := (ModificationChain.restrict h).map f.toChain, app_frame := f.app_frame }

/-- Restricting the modifications does not change the trivialization of the last bundle. -/
@[simp] lemma trivialization_restrict_obj (h : ∀ j, V j ≤ U j) (C : FramedModificationChain n U) :
    ((restrict h).obj C).trivialization = C.trivialization := (rfl)

/-- Restricting the modifications to the same opens does nothing. -/
def restrictRefl : restrict (n := n) (fun j ↦ le_refl (U j)) ≅ 𝟭 _ :=
  natIsoMk (fun C ↦ ModificationChain.restrictRefl.app C.toModificationChain)
    (fun C ↦ app_frame_of_eq_id C (ModificationChain.restrictRefl_hom_app_app _ _))
    fun f ↦ ModificationChain.restrictRefl.hom.naturality f.toChain

@[simp] lemma restrictRefl_hom_app_toChain (C : FramedModificationChain n U) :
    (restrictRefl.hom.app C).toChain =
      ModificationChain.restrictRefl.hom.app C.toModificationChain := (rfl)

@[simp] lemma restrictRefl_inv_app_toChain (C : FramedModificationChain n U) :
    (restrictRefl.inv.app C).toChain =
      ModificationChain.restrictRefl.inv.app C.toModificationChain := (rfl)

/-- Restricting the modifications twice is restricting them once. -/
def restrictTrans {W : Fin k → X.Opens} (h : ∀ j, V j ≤ U j) (h' : ∀ j, W j ≤ V j) :
    restrict (n := n) h ⋙ restrict h' ≅ restrict fun j ↦ (h' j).trans (h j) :=
  natIsoMk (fun C ↦ (ModificationChain.restrictTrans h h').app C.toModificationChain)
    (fun C ↦ app_frame_of_eq_id C (ModificationChain.restrictTrans_hom_app_app h h' _ _))
    fun f ↦ (ModificationChain.restrictTrans h h').hom.naturality f.toChain

@[simp] lemma restrictTrans_hom_app_toChain {W : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ V j) (C : FramedModificationChain n U) :
    ((restrictTrans h h').hom.app C).toChain =
      (ModificationChain.restrictTrans h h').hom.app C.toModificationChain := (rfl)

@[simp] lemma restrictTrans_inv_app_toChain {W : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ V j) (C : FramedModificationChain n U) :
    ((restrictTrans h h').inv.app C).toChain =
      (ModificationChain.restrictTrans h h').inv.app C.toModificationChain := (rfl)

/-- Restricting the modifications of the trivial framed chain gives the trivial framed chain. -/
def trivialIsoRestrict (h : ∀ j, V j ≤ U j) : trivial n V ≅ (restrict h).obj (trivial n U) :=
  trivialIsoMk (fun _ ↦ Iso.refl _) (fun j ↦ by
    -- The chain underlying the target is the restriction of the trivial chain, by definition of
    -- `restrict` and `trivial`, and all bundles of the trivial chain are `𝒪_X^n` by definition.
    have hj := ModificationChain.restrict_obj_trivial_modification_hom (n := n) h j
    exact (congrArg (_ ≫ ·) hj).trans (Category.comp_id _)) trivialization_trivial.symm

@[simp] lemma trivialIsoRestrict_hom_toChain_app (h : ∀ j, V j ≤ U j) (j : Fin (k + 1)) :
    (trivialIsoRestrict (n := n) h).hom.toChain.app j = 𝟙 _ :=
  ModificationChain.trivialIsoMk_hom_app _ _ j

@[simp] lemma trivialIsoRestrict_inv_toChain_app (h : ∀ j, V j ≤ U j) (j : Fin (k + 1)) :
    (trivialIsoRestrict (n := n) h).inv.toChain.app j = 𝟙 _ :=
  ModificationChain.trivialIsoMk_inv_app _ _ j

end Restrict

section Pullback

variable (g : Y ⟶ X) {W : Fin k → Y.Opens}

/-- Pullback of a framed chain along `g : Y ⟶ X`, with the modifications restricted to opens `W_j`
of `Y` which map into `U_j`. The frame is pulled back as a family of global sections. -/
@[expose, simps obj_toModificationChain obj_frame map_toChain]
def pullback (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) :
    FramedModificationChain n U ⥤ FramedModificationChain n W where
  obj C := {
    toModificationChain := (ModificationChain.pullback g h).obj C.toModificationChain
    -- By definition of `FixedRank.pullback`, the last bundle of the pulled-back chain is the
    -- ordinary pullback of the last bundle of `C`. Below, its morphisms are the ordinary
    -- pulled-back ones.
    frame i := FiniteLocallyFreeSheaf.pullbackSections g _ (C.frame i)
    isIso_frame := isIso_sectionEvaluation_pullbackSections g C.isIso_frame }
  map f := {
    toChain := (ModificationChain.pullback g h).map f.toChain
    app_frame i := (pullback_map_app_pullbackSections g _ _).trans (congrArg _ (f.app_frame i)) }

/-- The trivialization of the last bundle of a pulled-back framed chain is the pullback of the
trivialization, under `g^* 𝒪_X^n ≅ 𝒪_Y^n`. -/
@[simp] lemma trivialization_pullback_obj (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (C : FramedModificationChain n U) :
    ((pullback g h).obj C).trivialization =
      (pullbackFreeIso g _).symm ≪≫
        (FiniteLocallyFreeSheaf.pullback g).mapIso C.trivialization := by
  have hC := FiniteLocallyFreeSheaf.pullback_map_sectionEvaluation g
    (C.bundle (Fin.last k)).obj C.frame
  refine Iso.ext ((Iso.eq_inv_comp _).mpr (ObjectProperty.hom_ext _ ?_))
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackFreeIso_hom_hom,
    trivialization_hom_hom, Functor.mapIso_hom, pullback_map_hom]
  -- By definition of `pullback`, the frame on the left is the family of pulled-back sections.
  -- Associativity enters as a term, because `rw` does not see the composite with
  -- `pullbackObjFreeIso`, which lives in `SheafOfModules`, as a composite in `Y.Modules`.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hC.symm)

/-- Restricting the modifications of a pulled-back framed chain is pulling back to the smaller
opens. -/
def pullbackRestrict {W' : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ W j) :
    pullback (n := n) g h ⋙ restrict h' ≅ pullback g fun j ↦ (h' j).trans (h j) :=
  natIsoMk (fun C ↦ (ModificationChain.pullbackRestrict g h h').app C.toModificationChain)
    (fun C ↦ app_frame_of_eq_id ((pullback g h).obj C)
      (ModificationChain.pullbackRestrict_hom_app_app g h h' _ _))
    fun f ↦ (ModificationChain.pullbackRestrict g h h').hom.naturality f.toChain

@[simp] lemma pullbackRestrict_hom_app_toChain {W' : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ W j) (C : FramedModificationChain n U) :
    ((pullbackRestrict g h h').hom.app C).toChain =
      (ModificationChain.pullbackRestrict g h h').hom.app C.toModificationChain := (rfl)

@[simp] lemma pullbackRestrict_inv_app_toChain {W' : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ W j) (C : FramedModificationChain n U) :
    ((pullbackRestrict g h h').inv.app C).toChain =
      (ModificationChain.pullbackRestrict g h h').inv.app C.toModificationChain := (rfl)

/-- Pulling back a framed chain with restricted modifications is pulling back the original framed
chain. -/
def restrictPullback {V : Fin k → X.Opens} (h : ∀ j, V j ≤ U j) (h' : ∀ j, W j ≤ g ⁻¹ᵁ V j) :
    restrict (n := n) h ⋙ pullback g h' ≅
      pullback g fun j ↦ (h' j).trans (g.preimage_mono (h j)) :=
  natIsoMk (fun C ↦ (ModificationChain.restrictPullback g h h').app C.toModificationChain)
    (fun C ↦ app_frame_of_eq_id ((pullback g fun j ↦ (h' j).trans (g.preimage_mono (h j))).obj C)
      (ModificationChain.restrictPullback_hom_app_app g h h' _ _))
    fun f ↦ (ModificationChain.restrictPullback g h h').hom.naturality f.toChain

@[simp] lemma restrictPullback_hom_app_toChain {V : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ g ⁻¹ᵁ V j) (C : FramedModificationChain n U) :
    ((restrictPullback g h h').hom.app C).toChain =
      (ModificationChain.restrictPullback g h h').hom.app C.toModificationChain := (rfl)

@[simp] lemma restrictPullback_inv_app_toChain {V : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ g ⁻¹ᵁ V j) (C : FramedModificationChain n U) :
    ((restrictPullback g h h').inv.app C).toChain =
      (ModificationChain.restrictPullback g h h').inv.app C.toModificationChain := (rfl)

/-- Pulling back a framed chain along the identity is restricting its modifications. -/
def pullbackId (h : ∀ j, V j ≤ U j) :
    pullback (n := n) (𝟙 X) (W := V) (U := U) h ≅ restrict h :=
  natIsoMk (fun C ↦ (ModificationChain.pullbackId h).app C.toModificationChain)
    (fun C i ↦ by
      rw [Iso.app_hom, ModificationChain.pullbackId_hom_app_app]
      exact pullbackId_hom_app_app_pullbackSections _ (C.frame i))
    fun f ↦ (ModificationChain.pullbackId h).hom.naturality f.toChain

@[simp] lemma pullbackId_hom_app_toChain (h : ∀ j, V j ≤ U j) (C : FramedModificationChain n U) :
    ((pullbackId h).hom.app C).toChain =
      (ModificationChain.pullbackId h).hom.app C.toModificationChain := (rfl)

@[simp] lemma pullbackId_inv_app_toChain (h : ∀ j, V j ≤ U j) (C : FramedModificationChain n U) :
    ((pullbackId h).inv.app C).toChain =
      (ModificationChain.pullbackId h).inv.app C.toModificationChain := (rfl)

/-- Pulling back a framed chain along `g` and then along `f` is pulling back along `f ≫ g`. -/
def pullbackComp (f : Z ⟶ Y) {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) :
    pullback (n := n) g h ⋙ pullback f h' ≅
      pullback (f ≫ g) fun j ↦ (h' j).trans (f.preimage_mono (h j)) :=
  natIsoMk (fun C ↦ (ModificationChain.pullbackComp g f h h').app C.toModificationChain)
    (fun C i ↦ by
      rw [Iso.app_hom, ModificationChain.pullbackComp_hom_app_app]
      exact pullbackComp_hom_app_app_pullbackSections f g _ (C.frame i))
    fun φ ↦ (ModificationChain.pullbackComp g f h h').hom.naturality φ.toChain

@[simp] lemma pullbackComp_hom_app_toChain (f : Z ⟶ Y) {W' : Fin k → Z.Opens}
    (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) (C : FramedModificationChain n U) :
    ((pullbackComp g f h h').hom.app C).toChain =
      (ModificationChain.pullbackComp g f h h').hom.app C.toModificationChain := (rfl)

@[simp] lemma pullbackComp_inv_app_toChain (f : Z ⟶ Y) {W' : Fin k → Z.Opens}
    (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) (C : FramedModificationChain n U) :
    ((pullbackComp g f h h').inv.app C).toChain =
      (ModificationChain.pullbackComp g f h h').inv.app C.toModificationChain := (rfl)

/-- The pullback of the trivial framed chain is trivial. -/
def trivialIsoPullback (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) :
    trivial n W ≅ (pullback g h).obj (trivial n U) :=
  -- The chain underlying the target is the pullback of the trivial chain, by definition of
  -- `pullback` and `trivial`.
  isoMk (ModificationChain.trivialIsoPullback g h) ((app_frame_iff _).mpr (by
    rw [ModificationChain.trivialIsoPullback_hom_app, trivialization_pullback_obj,
      trivialization_trivial, trivialization_trivial]
    exact (Category.id_comp _).trans ((congrArg (_ ≫ ·)
      ((FiniteLocallyFreeSheaf.pullback g).map_id _)).trans (Category.comp_id _)).symm))

@[simp] lemma trivialIsoPullback_hom_toChain_app (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (j : Fin (k + 1)) :
    (trivialIsoPullback (n := n) g h).hom.toChain.app j = (pullbackFreeIso g _).inv :=
  ModificationChain.trivialIsoPullback_hom_app g h j

@[simp] lemma trivialIsoPullback_inv_toChain_app (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (j : Fin (k + 1)) :
    (trivialIsoPullback (n := n) g h).inv.toChain.app j = (pullbackFreeIso g _).hom :=
  ModificationChain.trivialIsoPullback_inv_app g h j

/-- Pulling back a framed chain along a morphism equal to the identity gives back the framed chain,
up to restriction to equal opens. -/
theorem nonempty_restrict_pullback_iso_of_eq_id {g : X ⟶ X} (hg : g = 𝟙 X)
    (h : ∀ j, V j ≤ g ⁻¹ᵁ U j) (h' : ∀ j, U j ≤ V j) (C : FramedModificationChain n U) :
    Nonempty ((restrict h').obj ((pullback g h).obj C) ≅ C) := by
  subst hg
  exact ⟨(pullbackRestrict (𝟙 X) h h').app C ≪≫ (pullbackId fun j ↦ le_refl (U j)).app C ≪≫
    restrictRefl.app C⟩

/-- Pulling back a framed chain along a morphism equal to a composite is the iterated pullback, up
to restriction to smaller opens. -/
theorem nonempty_restrict_pullback_iso_of_eq_comp {f : Z ⟶ Y} {g : Y ⟶ X} {g' : Z ⟶ X}
    (hg : g' = f ≫ g) {W₁ W₂ : Fin k → Z.Opens} (h₁ : ∀ j, W₁ j ≤ g' ⁻¹ᵁ U j)
    (h₂ : ∀ j, W₂ j ≤ W₁ j) (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (h' : ∀ j, W₂ j ≤ f ⁻¹ᵁ W j)
    (C : FramedModificationChain n U) :
    Nonempty ((restrict h₂).obj ((pullback g' h₁).obj C) ≅
      (pullback f h').obj ((pullback g h).obj C)) := by
  subst hg
  exact ⟨(pullbackRestrict (f ≫ g) h₁ h₂).app C ≪≫ ((pullbackComp g f h h').app C).symm⟩

end Pullback
end FramedModificationChain
end
end TauCeti.AlgebraicGeometry
