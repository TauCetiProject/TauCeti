/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# Chains of modifications of vector bundles

Let `U₀, …, U_{k-1}` be open subschemes of a scheme `X`. A chain of modifications of rank `n` is a
diagram

`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k`

of vector bundles of rank `n` on `X` in which `E_j ⤳ E_{j + 1}` is an isomorphism over `U_j`. In the
applications `X` is the product of a curve with a test scheme, and `U_j` is the complement of the
graphs of some points of the curve.

This file defines the category of chains, the restriction of the modifications to smaller opens and
the pullback of chains along a morphism of schemes, with the natural isomorphisms relating them.
A morphism of chains is determined by its value on the last bundle as soon as restriction to every
`U_j` is faithful.

For lattices in a vector space, chains of modifications along ideals are the subject of
`TauCeti/Algebra/Module/Submodule/Modification/Chain.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain`: chains of modifications of rank `n`;
* `TauCeti.AlgebraicGeometry.ModificationChain.hom_ext_of_app_last`: morphisms of chains are
  determined by their value on the last bundle;
* `TauCeti.AlgebraicGeometry.ModificationChain.restrict`: restriction to smaller opens;
* `TauCeti.AlgebraicGeometry.ModificationChain.pullback`: pullback along a morphism of schemes;
* `TauCeti.AlgebraicGeometry.ModificationChain.pullbackId`,
  `TauCeti.AlgebraicGeometry.ModificationChain.pullbackComp`: compatibility with identities and
  composites.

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

/-- A **chain of modifications** of rank `n` vector bundles on `X`, along open subschemes
`U₀, …, U_{k-1}`: finite locally free sheaves `E₀, …, E_k` of constant rank `n`, together with
isomorphisms `E_j|_{U_j} ≅ E_{j + 1}|_{U_j}`. Nothing is required of the opens; when `U_j` is the
complement of a relative effective Cartier divisor, `E_{j + 1}` is a modification of `E_j` along
that divisor. -/
structure ModificationChain (n : ℕ) {k : ℕ} (U : Fin k → X.Opens) where
  /-- The bundles `E₀, …, E_k`. -/
  bundle : Fin (k + 1) → FiniteLocallyFreeSheaf X
  /-- Every bundle of the chain has rank `n`. -/
  rank_bundle (j : Fin (k + 1)) (x : X) : (bundle j).rank x = n
  /-- The modification `E_j|_{U_j} ≅ E_{j + 1}|_{U_j}`. -/
  modification (j : Fin k) : (pullback (ι (U j))).obj (bundle j.castSucc) ≅
    (pullback (ι (U j))).obj (bundle j.succ)

namespace ModificationChain

attribute [simp] rank_bundle

variable {U V : Fin k → X.Opens}

/-- A morphism of chains of modifications is a family of morphisms of the bundles commuting with the
modifications. -/
@[ext]
structure Hom (C D : ModificationChain n U) where
  /-- The morphism of the `j`-th bundles. -/
  app (j : Fin (k + 1)) : C.bundle j ⟶ D.bundle j
  /-- The morphisms of bundles commute with the modifications. -/
  comm (j : Fin k) :
    (C.modification j).hom ≫ (pullback (ι (U j))).map (app j.succ) =
      (pullback (ι (U j))).map (app j.castSucc) ≫ (D.modification j).hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

instance : Category (ModificationChain n U) where
  Hom := Hom
  id C := { app j := 𝟙 (C.bundle j) }
  comp f g := { app j := f.app j ≫ g.app j }

@[simp] lemma id_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    Hom.app (𝟙 C) j = 𝟙 (C.bundle j) := (rfl)

@[simp, reassoc] lemma comp_app {C D E : ModificationChain n U} (f : C ⟶ D) (g : D ⟶ E)
    (j : Fin (k + 1)) : Hom.app (f ≫ g) j = f.app j ≫ g.app j := (rfl)

@[ext] lemma hom_ext {C D : ModificationChain n U} {f g : C ⟶ D} (h : ∀ j, f.app j = g.app j) :
    f = g :=
  Hom.ext (funext h)

/-- Isomorphisms of the bundles which commute with the modifications give an isomorphism of
chains. -/
@[expose, simps]
def isoMk {C D : ModificationChain n U} (e : ∀ j, C.bundle j ≅ D.bundle j)
    (h : ∀ j, (C.modification j).hom ≫ (pullback (ι (U j))).map (e j.succ).hom =
      (pullback (ι (U j))).map (e j.castSucc).hom ≫ (D.modification j).hom := by cat_disch) :
    C ≅ D where
  hom := { app j := (e j).hom, comm := h }
  inv := {
    app j := (e j).inv
    comm j := by
      rw [← cancel_mono ((pullback (ι (U j))).map (e j.succ).hom), Category.assoc, Category.assoc,
        h j, ← Functor.map_comp, ← Functor.map_comp_assoc]
      simp }

/-- Two chains with the same bundles and the same modifications are isomorphic, by the identities of
the bundles. -/
def isoOfModificationEq (B : Fin (k + 1) → FiniteLocallyFreeSheaf X)
    (r r' : ∀ j x, (B j).rank x = n)
    (m m' : ∀ j : Fin k, (pullback (ι (U j))).obj (B j.castSucc) ≅
      (pullback (ι (U j))).obj (B j.succ)) (h : ∀ j, (m j).hom = (m' j).hom) :
    (⟨B, r, m⟩ : ModificationChain n U) ≅ ⟨B, r', m'⟩ :=
  isoMk (fun j ↦ Iso.refl (B j)) fun j ↦ by simp [h j]

@[simp] lemma isoOfModificationEq_hom_app (B : Fin (k + 1) → FiniteLocallyFreeSheaf X)
    (r r' : ∀ j x, (B j).rank x = n)
    (m m' : ∀ j : Fin k, (pullback (ι (U j))).obj (B j.castSucc) ≅
      (pullback (ι (U j))).obj (B j.succ)) (h : ∀ j, (m j).hom = (m' j).hom) (j : Fin (k + 1)) :
    (isoOfModificationEq (U := U) B r r' m m' h).hom.app j = 𝟙 (B j) := (rfl)

@[simp] lemma isoOfModificationEq_inv_app (B : Fin (k + 1) → FiniteLocallyFreeSheaf X)
    (r r' : ∀ j x, (B j).rank x = n)
    (m m' : ∀ j : Fin k, (pullback (ι (U j))).obj (B j.castSucc) ≅
      (pullback (ι (U j))).obj (B j.succ)) (h : ∀ j, (m j).hom = (m' j).hom) (j : Fin (k + 1)) :
    (isoOfModificationEq (U := U) B r r' m m' h).inv.app j = 𝟙 (B j) := (rfl)

variable (n U) in
/-- The functor sending a chain of modifications to its `j`-th bundle. -/
@[expose, simps]
def bundleFunctor (j : Fin (k + 1)) : ModificationChain n U ⥤ FiniteLocallyFreeSheaf X where
  obj C := C.bundle j
  map f := f.app j

instance {C D : ModificationChain n U} (f : C ⟶ D) [IsIso f] (j : Fin (k + 1)) :
    IsIso (f.app j) :=
  inferInstanceAs (IsIso ((bundleFunctor n U j).map f))

/-- **A morphism of chains is determined by its value on the last bundle** when restriction to each
of the opens `U_j` is faithful, for instance when each `U_j` is the complement of an effective
Cartier divisor. -/
theorem hom_ext_of_app_last {C D : ModificationChain n U}
    (hU : ∀ j, (pullback (ι (U j))).Faithful) {f g : C ⟶ D}
    (h : f.app (Fin.last k) = g.app (Fin.last k)) : f = g := by
  ext1 j
  induction j using Fin.reverseInduction with
  | last => exact h
  | cast j hj =>
    apply (hU j).map_injective
    rw [← cancel_mono (D.modification j).hom, ← f.comm, ← g.comm, hj]

variable (n U) in
/-- The trivial chain: every bundle is `𝒪_X^n` and every modification is the identity. -/
@[expose, simps]
def trivial : ModificationChain n U where
  bundle _ := free X (ULift.{u} (Fin n))
  rank_bundle := by simp
  modification _ := Iso.refl _

/-- Trivializations of all the bundles of a chain, carried to each other by the modifications, give
an isomorphism from the trivial chain. -/
def trivialIsoMk {C : ModificationChain n U} (e : ∀ j, free X (ULift.{u} (Fin n)) ≅ C.bundle j)
    (h : ∀ j, (pullback (ι (U j))).map (e j.castSucc).hom ≫ (C.modification j).hom =
      (pullback (ι (U j))).map (e j.succ).hom) : trivial n U ≅ C :=
  -- By definition the bundles of the trivial chain are `𝒪_X^n` and its modifications identities.
  isoMk e fun j ↦ (Category.id_comp _).trans (h j).symm

@[simp] lemma trivialIsoMk_hom_app {C : ModificationChain n U}
    (e : ∀ j, free X (ULift.{u} (Fin n)) ≅ C.bundle j)
    (h : ∀ j, (pullback (ι (U j))).map (e j.castSucc).hom ≫ (C.modification j).hom =
      (pullback (ι (U j))).map (e j.succ).hom) (j : Fin (k + 1)) :
    (trivialIsoMk e h).hom.app j = (e j).hom := (rfl)

@[simp] lemma trivialIsoMk_inv_app {C : ModificationChain n U}
    (e : ∀ j, free X (ULift.{u} (Fin n)) ≅ C.bundle j)
    (h : ∀ j, (pullback (ι (U j))).map (e j.castSucc).hom ≫ (C.modification j).hom =
      (pullback (ι (U j))).map (e j.succ).hom) (j : Fin (k + 1)) :
    (trivialIsoMk e h).inv.app j = (e j).inv := (rfl)

section Restrict

/-- Restriction of the modifications to smaller opens `V_j ≤ U_j`. The bundles are unchanged. -/
@[expose, simps obj_bundle map_app]
def restrict (h : ∀ j, V j ≤ U j) : ModificationChain n U ⥤ ModificationChain n V where
  obj C := {
    bundle := C.bundle
    rank_bundle := C.rank_bundle
    modification j := asIso (restrictOpenHom (h j) (C.modification j).hom) }
  map f := {
    app := f.app
    comm j := by
      simpa only [asIso_hom, restrictOpenHom_comp, restrictOpenHom_map] using
        congrArg (restrictOpenHom (h j)) (f.comm j) }

@[simp] lemma restrict_obj_modification_hom (h : ∀ j, V j ≤ U j) (C : ModificationChain n U)
    (j : Fin k) : (((restrict h).obj C).modification j).hom =
      restrictOpenHom (h j) (C.modification j).hom := (rfl)

/-- Restricting the modifications to the same opens does nothing. -/
def restrictRefl : restrict (n := n) (fun j ↦ le_refl (U j)) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun C ↦ isoOfModificationEq _ _ C.rank_bundle _ C.modification
    fun j ↦ restrictOpenHom_rfl _)

@[simp] lemma restrictRefl_hom_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (restrictRefl.hom.app C).app j = 𝟙 (C.bundle j) := (rfl)

@[simp] lemma restrictRefl_inv_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (restrictRefl.inv.app C).app j = 𝟙 (C.bundle j) := (rfl)

/-- Restricting the modifications twice is restricting them once. -/
def restrictTrans {W : Fin k → X.Opens} (h : ∀ j, V j ≤ U j) (h' : ∀ j, W j ≤ V j) :
    restrict (n := n) h ⋙ restrict h' ≅ restrict fun j ↦ (h' j).trans (h j) :=
  NatIso.ofComponents fun C ↦ isoOfModificationEq _ _ _ _ _
    fun j ↦ restrictOpenHom_trans (h j) (h' j) _

@[simp] lemma restrictTrans_hom_app_app {W : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ V j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictTrans (n := n) h h').hom.app C).app j =
      𝟙 (C.bundle j) := (rfl)

@[simp] lemma restrictTrans_inv_app_app {W : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ V j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictTrans (n := n) h h').inv.app C).app j =
      𝟙 (C.bundle j) := (rfl)

end Restrict

section Pullback

variable (g : Y ⟶ X) {W : Fin k → Y.Opens}

/-- Pullback of a chain of modifications along `g : Y ⟶ X`, with the modifications restricted to
opens `W_j` of `Y` which map into `U_j`. -/
@[expose, simps obj_bundle map_app]
def pullback (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) : ModificationChain n U ⥤ ModificationChain n W where
  obj C := {
    bundle j := (FiniteLocallyFreeSheaf.pullback g).obj (C.bundle j)
    rank_bundle := by simp
    modification j := asIso (pullbackOpenHom g (h j) (C.modification j).hom) }
  map f := {
    app j := (FiniteLocallyFreeSheaf.pullback g).map (f.app j)
    comm j := by
      simpa only [asIso_hom, pullbackOpenHom_comp, pullbackOpenHom_map] using
        congrArg (pullbackOpenHom g (h j)) (f.comm j) }

@[simp] lemma pullback_obj_modification_hom (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (C : ModificationChain n U) (j : Fin k) : (((pullback g h).obj C).modification j).hom =
      pullbackOpenHom g (h j) (C.modification j).hom := (rfl)

/-- Restricting the modifications of a pulled-back chain is pulling back to the smaller opens. -/
def pullbackRestrict {W' : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ W j) :
    pullback (n := n) g h ⋙ restrict h' ≅ pullback g fun j ↦ (h' j).trans (h j) :=
  NatIso.ofComponents fun C ↦ isoOfModificationEq _ _ _ _ _
    fun j ↦ restrictOpenHom_pullbackOpenHom g (h' j) (h j) _

@[simp] lemma pullbackRestrict_hom_app_app {W' : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ W j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackRestrict (n := n) g h h').hom.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle j)) := (rfl)

@[simp] lemma pullbackRestrict_inv_app_app {W' : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ W j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackRestrict (n := n) g h h').inv.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle j)) := (rfl)

/-- Pulling back a chain with restricted modifications is pulling back the original chain. -/
def restrictPullback {V : Fin k → X.Opens} (h : ∀ j, V j ≤ U j) (h' : ∀ j, W j ≤ g ⁻¹ᵁ V j) :
    restrict (n := n) h ⋙ pullback g h' ≅
      pullback g fun j ↦ (h' j).trans (g.preimage_mono (h j)) :=
  NatIso.ofComponents fun C ↦ isoOfModificationEq _ _ _ _ _
    fun j ↦ pullbackOpenHom_restrictOpenHom g (h j) (h' j) _

@[simp] lemma restrictPullback_hom_app_app {V : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ g ⁻¹ᵁ V j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictPullback (n := n) g h h').hom.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle j)) := (rfl)

@[simp] lemma restrictPullback_inv_app_app {V : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ g ⁻¹ᵁ V j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictPullback (n := n) g h h').inv.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle j)) := (rfl)

/-- Pulling back along the identity is restricting the modifications. -/
def pullbackId (h : ∀ j, V j ≤ U j) :
    pullback (n := n) (𝟙 X) (W := V) (U := U) h ≅ restrict h :=
  NatIso.ofComponents (fun C ↦ isoMk
    (fun j ↦ (FiniteLocallyFreeSheaf.pullbackId X).app (C.bundle j)) fun j ↦
      pullbackOpenHom_id_comp_pullbackId_hom_app (h j) (h j) (C.modification j).hom)
    fun f ↦ hom_ext fun j ↦ (FiniteLocallyFreeSheaf.pullbackId X).hom.naturality (f.app j)

@[simp] lemma pullbackId_hom_app_app (h : ∀ j, V j ≤ U j)
    (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackId (n := n) h).hom.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackId X).hom.app (C.bundle j) := (rfl)

@[simp] lemma pullbackId_inv_app_app (h : ∀ j, V j ≤ U j)
    (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackId (n := n) h).inv.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackId X).inv.app (C.bundle j) := (rfl)

/-- Pulling back along `g` and then along `f` is pulling back along `f ≫ g`. -/
def pullbackComp (f : Z ⟶ Y) {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) :
    pullback (n := n) g h ⋙ pullback f h' ≅
      pullback (f ≫ g) fun j ↦ (h' j).trans (f.preimage_mono (h j)) :=
  NatIso.ofComponents (fun C ↦ isoMk
    (fun j ↦ (FiniteLocallyFreeSheaf.pullbackComp f g).app (C.bundle j)) fun j ↦
      pullbackOpenHom_comp_base g f (h j) (h' j) (C.modification j).hom)
    fun φ ↦ hom_ext fun j ↦ (FiniteLocallyFreeSheaf.pullbackComp f g).hom.naturality (φ.app j)

@[simp] lemma pullbackComp_hom_app_app (f : Z ⟶ Y) {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackComp (n := n) g f h h').hom.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackComp f g).hom.app (C.bundle j) := (rfl)

@[simp] lemma pullbackComp_inv_app_app (f : Z ⟶ Y) {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackComp (n := n) g f h h').inv.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackComp f g).inv.app (C.bundle j) := (rfl)

end Pullback

end ModificationChain
end
end TauCeti.AlgebraicGeometry
