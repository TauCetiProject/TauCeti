/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Iterate
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Composition and iteration of relative difference connections

Let `X` be a scheme with endomorphisms `σ₁, σ₂ : X ⟶ X` and ideal sheaves `I₁, I₂` defining
closed subschemes of poles. Composing a connection `A₁ : E|_{U₁} ≅ (σ₁^* E)|_{U₁}` with the
pullback of `A₂ : E|_{U₂} ≅ (σ₂^* E)|_{U₂}` along `σ₁` yields a connection for the composite
shift `σ₁ ≫ σ₂` on the complement of `V(I₁ * I₂.comap σ₁)`, which corresponds to the divisor
`D₁ + σ₁^* D₂`.

The constructions use the following definitions.
* `iterIdeal I σ n`, the finite product `∏ k ∈ Finset.range n, I.comap ((End.of σ) ^ k).asHom`
  representing `D + σ^* D + ⋯ + (σ^{n-1})^* D`, with its support, monotonicity, pullback,
  effective-Cartier, and invariant-open properties;
* `idIso` and `ofId`, the canonical identity connection on `(X, 𝟙 X, I)` attached to any finite
  locally free sheaf;
* `compIso` and `compSelf`, composing two shift isomorphisms over `I₁ * I₂.comap σ₁`, and the
  right-unit compatibility `compIso_idIso_right`;
* `iterateIso`, `iterate`, and `iterateOfInvariant`, the `n`-fold iterated shift connection on
  `(X, σⁿ, iterIdeal I σ n)` and its restriction to an invariant pole complement.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 (arXiv:1506.06718v2).
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf
open Scheme.IdealSheafData
open CategoryTheory.End (pow_zero_asHom pow_succ_asHom)

universe u

noncomputable section

/-! ### Identity connections -/

section Identity

variable {X : Scheme.{u}}

/-- The canonical connection isomorphism `E|_U ≅ ((𝟙 X)^* E)|_U` induced by `pullbackId X`. -/
def idIso (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E) :=
  (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).mapIso
    ((FiniteLocallyFreeSheaf.pullbackId X).symm.app E)

@[simp]
lemma idIso_hom (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    (idIso I E).hom =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullbackId X).inv.app E) :=
  (rfl)

/-- The canonical identity connection is natural in the underlying sheaf. -/
lemma idIso_comm (I : X.IdealSheafData) {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    (idIso I E).hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map f ≫
        (idIso I F).hom := by
  rw [idIso_hom, idIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
    ((FiniteLocallyFreeSheaf.pullbackId X).inv.naturality f).symm

-- Exposed so `ofId_obj_iso` and `ofId_map_hom` reduce on the object and morphism projections.
/-- Every finite locally free sheaf carries a canonical relative difference connection for the
identity shift `𝟙 X` over any pole ideal `I`. -/
@[expose]
def ofId (X : Scheme.{u}) (I : X.IdealSheafData) :
    FiniteLocallyFreeSheaf X ⥤ RelativeDifferenceConnection (𝟙 X) I where
  obj E := mk E (idIso I E)
  map {E F} f := homMk f (by rw [mk_iso, mk_iso]; exact idIso_comm I f)
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp]
lemma ofId_obj_sheaf (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    ((ofId X I).obj E).sheaf = E :=
  (rfl)

@[simp]
lemma ofId_obj_iso (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    ((ofId X I).obj E).iso = idIso I E :=
  mk_iso E (idIso I E)

@[simp]
lemma ofId_map_hom (I : X.IdealSheafData) {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    ((ofId X I).map f).hom.hom = f :=
  (rfl)

lemma ofId_comp_forget (X : Scheme.{u}) (I : X.IdealSheafData) :
    ofId X I ⋙ forget (𝟙 X) I = 𝟭 (FiniteLocallyFreeSheaf X) :=
  (rfl)

instance ofId_faithful (X : Scheme.{u}) (I : X.IdealSheafData) : (ofId X I).Faithful where
  map_injective h := congrArg (fun f ↦ f.hom.hom) h

instance ofId_additive (X : Scheme.{u}) (I : X.IdealSheafData) : (ofId X I).Additive where
  map_add := hom_ext rfl

end Identity

/-! ### Composing two shifts -/

section Composition

variable {X : Scheme.{u}}

/-- The composite connection isomorphism `E|_U ≅ ((σ₁ ≫ σ₂)^* E)|_U` on the complement `U` of
`V(I₁ * I₂.comap σ₁)` obtained by composing `e₁` with `σ₁^* e₂`. -/
def compIso {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData} {E : FiniteLocallyFreeSheaf X}
    (e₁ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E))
    (e₂ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)) :
    (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback (σ₁ ≫ σ₂)).obj E) :=
  let h₁ := compl_support_mul_le_left I₁ (I₂.comap σ₁)
  let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ₁) I₁ I₂
  let r₂ := σ₁.resLE I₂.support.compl (I₁ * I₂.comap σ₁).support.compl h₂
  let sq₂ : CommSq r₂ (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)
      (Scheme.Opens.ι I₂.support.compl) σ₁ :=
    ⟨Scheme.Hom.resLE_comp_ι σ₁ h₂⟩
  enlargeIso σ₁ h₁ (mk E e₁) ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).symm.app E ≪≫
    (FiniteLocallyFreeSheaf.pullback r₂).mapIso e₂ ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).app
      ((FiniteLocallyFreeSheaf.pullback σ₂).obj E) ≪≫
    (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp σ₁ σ₂).app E)

/-- Explicit formula for the forward arrow of `compIso`. -/
lemma compIso_hom {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData} {E : FiniteLocallyFreeSheaf X}
    (e₁ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E))
    (e₂ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)) :
    let h₁ := compl_support_mul_le_left I₁ (I₂.comap σ₁)
    let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ₁) I₁ I₂
    let r₂ := σ₁.resLE I₂.support.compl (I₁ * I₂.comap σ₁).support.compl h₂
    let sq₂ : CommSq r₂ (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)
        (Scheme.Opens.ι I₂.support.compl) σ₁ :=
      ⟨Scheme.Hom.resLE_comp_ι σ₁ h₂⟩
    (compIso e₁ e₂).hom =
      (enlargeIso σ₁ h₁ (mk E e₁)).hom ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).inv.app E ≫
      (FiniteLocallyFreeSheaf.pullback r₂).map e₂.hom ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).hom.app
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E) ≫
      (FiniteLocallyFreeSheaf.pullback
          (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).map
        ((FiniteLocallyFreeSheaf.pullbackComp σ₁ σ₂).hom.app E) :=
  (rfl)

/-- A morphism intertwining both factor connections intertwines their composite `compIso`. -/
lemma compIso_comm {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData} {E F : FiniteLocallyFreeSheaf X}
    {e₁E : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)}
    {e₁F : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj F ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj F)}
    {e₂E : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)}
    {e₂F : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj F ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj F)}
    (f : E ⟶ F)
    (h₁f : e₁E.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₁).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map f ≫ e₁F.hom)
    (h₂f : e₂E.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₂).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map f ≫ e₂F.hom) :
    (compIso e₁E e₂E).hom ≫
        (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback (σ₁ ≫ σ₂)).map f) =
      (FiniteLocallyFreeSheaf.pullback
          (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).map f ≫
        (compIso e₁F e₂F).hom := by
  let h₁ := compl_support_mul_le_left I₁ (I₂.comap σ₁)
  let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ₁) I₁ I₂
  let U := (I₁ * I₂.comap σ₁).support.compl
  let r₂ := σ₁.resLE I₂.support.compl U h₂
  let sq₂ : CommSq r₂ (Scheme.Opens.ι U) (Scheme.Opens.ι I₂.support.compl) σ₁ :=
    ⟨Scheme.Hom.resLE_comp_ι σ₁ h₂⟩
  let c := FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂
  let d := FiniteLocallyFreeSheaf.pullbackComp σ₁ σ₂
  have hstep₁ := (enlarge_comm_iff σ₁ h₁ (E := mk E e₁E) (F := mk F e₁F) f).mpr
    (congrArg (FiniteLocallyFreeSheaf.pullback (X.homOfLE h₁)).map
      (by simpa only [mk_iso] using h₁f))
  have hstep₂ :
      (c.inv.app E ≫ (FiniteLocallyFreeSheaf.pullback r₂).map e₂E.hom ≫
          c.hom.app ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)) ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback σ₁).map ((FiniteLocallyFreeSheaf.pullback σ₂).map f)) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback σ₁).map f) ≫
        (c.inv.app F ≫ (FiniteLocallyFreeSheaf.pullback r₂).map e₂F.hom ≫
          c.hom.app ((FiniteLocallyFreeSheaf.pullback σ₂).obj F)) := by
    refine (NatIso.naturality_conj_iff c.symm
      (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ₂) c)
      ((FiniteLocallyFreeSheaf.pullback r₂).map e₂E.hom)
      ((FiniteLocallyFreeSheaf.pullback r₂).map e₂F.hom) f).mpr ?_
    simpa only [Functor.comp_map, Functor.map_comp] using
      congrArg (FiniteLocallyFreeSheaf.pullback r₂).map h₂f
  have hstep₃ :
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map (d.hom.app E) ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback (σ₁ ≫ σ₂)).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback σ₁).map ((FiniteLocallyFreeSheaf.pullback σ₂).map f)) ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map (d.hom.app F) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
      (d.hom.naturality f).symm
  simp only [compIso_hom, Category.assoc]
  rw [hstep₃, reassoc_of% hstep₂, reassoc_of% hstep₁]

-- Exposed so `compSelf_obj_iso` and `compSelf_map_hom` reduce on the object and morphism fields.
/-- Composing a relative difference connection with its own pullback along `σ` gives a connection
for `σ ≫ σ` with pole divisor `I * I.comap σ`. -/
@[expose]
def compSelf (σ : X ⟶ X) (I : X.IdealSheafData) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection (σ ≫ σ) (I * I.comap σ) where
  obj E := mk E.sheaf (compIso E.iso E.iso)
  map {E F} f := homMk f.hom.hom (by
    rw [mk_iso, mk_iso]
    exact compIso_comm f.hom.hom (comm f) (comm f))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp]
lemma compSelf_obj_sheaf (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) : ((compSelf σ I).obj E).sheaf = E.sheaf :=
  (rfl)

@[simp]
lemma compSelf_obj_iso (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    ((compSelf σ I).obj E).iso = compIso E.iso E.iso :=
  mk_iso E.sheaf (compIso E.iso E.iso)

@[simp]
lemma compSelf_map_hom (σ : X ⟶ X) (I : X.IdealSheafData)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((compSelf σ I).map f).hom.hom = f.hom.hom :=
  (rfl)

lemma compSelf_comp_forget (σ : X ⟶ X) (I : X.IdealSheafData) :
    compSelf σ I ⋙ forget (σ ≫ σ) (I * I.comap σ) = forget σ I :=
  (rfl)

instance compSelf_faithful (σ : X ⟶ X) (I : X.IdealSheafData) : (compSelf σ I).Faithful where
  map_injective h := hom_ext (congrArg (fun f ↦ f.hom.hom) h)

instance compSelf_additive (σ : X ⟶ X) (I : X.IdealSheafData) : (compSelf σ I).Additive where
  map_add := hom_ext rfl

/-- The second factor of `compIso E.iso (idIso ⊤ E.sheaf)` cancels with `pullbackComp` and
`pullbackId` on `X.Modules`. -/
private lemma compIso_idIso_right_tail {σ : X ⟶ X} {U V : X.Opens} {r₂ : U.toScheme ⟶ V.toScheme}
    (sq₂ : CommSq r₂ (Scheme.Opens.ι U) (Scheme.Opens.ι V) σ) (M : X.Modules) :
    (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).inv.app M ≫
      (Scheme.Modules.pullback r₂).map
        ((Scheme.Modules.pullback (Scheme.Opens.ι V)).map
          ((Scheme.Modules.pullbackId X).inv.app M)) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom.app
        ((Scheme.Modules.pullback (𝟙 X)).obj M) ≫
      (Scheme.Modules.pullback (Scheme.Opens.ι U)).map
        ((Scheme.Modules.pullbackComp σ (𝟙 X)).hom.app M) ≫
      (Scheme.Modules.pullback (Scheme.Opens.ι U)).map
        ((Scheme.Modules.pullbackCongr (Category.comp_id σ)).hom.app M) =
    𝟙 _ := by
  have hnat := (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom.naturality
    ((Scheme.Modules.pullbackId X).inv.app M)
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, ← Functor.map_comp]
  have hstep :
      (Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackId X).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ (𝟙 X)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id σ)).hom.app M = 𝟙 _ := by
    rw [Scheme.Modules.pullbackComp_id_hom σ M, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
  rw [hstep]
  exact (Scheme.Modules.pullback (Scheme.Opens.ι U)).map_id _

private lemma compIso_idIso_right_aux {σ : X ⟶ X} {I : X.IdealSheafData}
    (J : X.IdealSheafData) (E : RelativeDifferenceConnection σ I) :
    let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ) I J
    let U := (I * J.comap σ).support.compl
    let r₂ := σ.resLE J.support.compl U h₂
    let sq₂ : CommSq r₂ (Scheme.Opens.ι U)
        (Scheme.Opens.ι J.support.compl) σ :=
      ⟨Scheme.Hom.resLE_comp_ι σ h₂⟩
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).inv.app E.sheaf ≫
      (FiniteLocallyFreeSheaf.pullback r₂).map (idIso J E.sheaf).hom ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).hom.app
        ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E.sheaf) ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
        ((FiniteLocallyFreeSheaf.pullbackComp σ (𝟙 X)).hom.app E.sheaf) ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
        ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
            (Category.comp_id σ))).hom.app E.sheaf) = 𝟙 _ := by
  let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ) I J
  let U := (I * J.comap σ).support.compl
  let r₂ := σ.resLE J.support.compl U h₂
  let sq₂ : CommSq r₂ (Scheme.Opens.ι U)
      (Scheme.Opens.ι J.support.compl) σ :=
    ⟨Scheme.Hom.resLE_comp_ι σ h₂⟩
  -- Pass to modules, identify the transports, then apply the identity tail formula.
  apply ObjectProperty.hom_ext
  have hcongr :
      ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
          (Category.comp_id σ))).hom.app E.sheaf).hom =
        eqToHom (pullback_obj_obj (σ ≫ 𝟙 X) E.sheaf) ≫
          (Scheme.Modules.pullbackCongr (Category.comp_id σ)).hom.app E.sheaf.obj ≫
          eqToHom (pullback_obj_obj σ E.sheaf).symm := by
    simp [Scheme.Modules.pullbackCongr]
  have htail := compIso_idIso_right_tail sq₂ E.sheaf.obj
  have hmid :
      (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom.app
          ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E.sheaf).obj =
        eqToHom (congrArg
            (Scheme.Modules.pullback (Scheme.Opens.ι J.support.compl) ⋙
              Scheme.Modules.pullback r₂).obj (pullback_obj_obj (𝟙 X) E.sheaf)) ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom.app
            ((Scheme.Modules.pullback (𝟙 X)).obj E.sheaf.obj) ≫
          eqToHom (congrArg
            (Scheme.Modules.pullback σ ⋙ Scheme.Modules.pullback (Scheme.Opens.ι U)).obj
            (pullback_obj_obj (𝟙 X) E.sheaf).symm) := by
    simpa only [eqToHom_map] using
      NatTrans.congr (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom
        (pullback_obj_obj (𝟙 X) E.sheaf)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, pullbackCompIsoOfCommSq_inv_app_hom,
    pullbackCompIsoOfCommSq_hom_app_hom, idIso_hom, pullbackId_inv_app_hom,
    pullbackComp_app_hom_hom, hcongr, hmid, Category.assoc, Functor.map_comp, eqToHom_map]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% htail]
  simp only [eqToHom_trans, eqToHom_refl]

/-- Composing a connection `E` with the identity connection `idIso J E.sheaf` on the right
recovers the enlargement of `E` along `I * J.comap σ`, up to `σ ≫ 𝟙 X = σ`. -/
theorem compIso_idIso_right {σ : X ⟶ X} {I : X.IdealSheafData}
    (J : X.IdealSheafData) (E : RelativeDifferenceConnection σ I) :
    (compIso E.iso (idIso J E.sheaf)).hom ≫
        (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I * J.comap σ).support.compl)).map
          ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
              (Category.comp_id σ))).hom.app E.sheaf) =
      (enlargeIso σ (compl_support_mul_le_left I (J.comap σ)) E).hom := by
  rw [compIso_hom]
  simp only [Category.assoc]
  rw [compIso_idIso_right_aux J E, Category.comp_id]
  simp only [enlargeIso_hom, mk_iso]

end Composition

/-! ### Iterated shifts -/

section Iteration

variable {X : Scheme.{u}}

private def transportIso {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData}
    (hσ : σ₁ = σ₂) (hI : I₁ = I₂) {E : FiniteLocallyFreeSheaf X}
    (e : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E) :=
  hσ ▸ hI ▸ e

private lemma transportIso_hom {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData}
    (hσ : σ₁ = σ₂) (hI : I₁ = I₂) {E : FiniteLocallyFreeSheaf X}
    (e : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)) :
    (transportIso hσ hI e).hom =
      (hI ▸ e.hom :
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I₂).support.compl)).obj E ⟶
          (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I₂).support.compl)).obj
            ((FiniteLocallyFreeSheaf.pullback (σ₁)).obj E)) ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I₂).support.compl)).map
        (eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback k).obj E)
          hσ)) := by
  subst hσ hI
  simp [transportIso]

private lemma transportIso_comm {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData}
    (hσ : σ₁ = σ₂) (hI : I₁ = I₂) {E F : FiniteLocallyFreeSheaf X}
    {eE : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)}
    {eF : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj F ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj F)}
    (f : E ⟶ F)
    (hf : eE.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₁).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map f ≫ eF.hom) :
    (transportIso hσ hI eE).hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ₂).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map f ≫
        (transportIso hσ hI eF).hom := by
  subst hσ hI
  exact hf

/-- The `n`-fold iterated connection isomorphism `E|_U ≅ ((σⁿ)^* E)|_U` on the complement of
`V(iterIdeal I σ n)`. -/
def iterateIso (σ : X ⟶ X) (I : X.IdealSheafData) :
    (n : ℕ) → (E : RelativeDifferenceConnection σ I) →
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal I σ n).support.compl)).obj
          E.sheaf ≅
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal I σ n).support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback ((End.of σ) ^ n).asHom).obj E.sheaf)
  | 0, E => transportIso (pow_zero_asHom σ).symm (iterIdeal_zero I σ).symm (idIso ⊤ E.sheaf)
  | n + 1, E =>
    transportIso (pow_succ_asHom σ n).symm (iterIdeal_succ' I σ n).symm
      (compIso E.iso (iterateIso σ I n E))

/-- The `0`-th iterate agrees with `idIso ⊤ E.sheaf` after transporting along `σ⁰ = 𝟙 X` and
`iterIdeal I σ 0 = ⊤`. -/
lemma iterateIso_zero (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    iterateIso σ I 0 E =
      ((show 𝟙 X = ((End.of σ) ^ 0).asHom by simp) ▸
        (iterIdeal_zero I σ).symm ▸ idIso ⊤ E.sheaf) :=
  (rfl)

/-- The `(n + 1)`-st iterate agrees with `compIso E.iso (iterateIso σ I n E)` after transporting
along `σ^{n + 1} = σ ≫ σⁿ` and `iterIdeal I σ (n + 1) = I * (iterIdeal I σ n).comap σ`. -/
lemma iterateIso_succ (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    iterateIso σ I (n + 1) E =
      ((pow_succ_asHom σ n).symm ▸
        (iterIdeal_succ' I σ n).symm ▸ compIso E.iso (iterateIso σ I n E)) :=
  (rfl)

/-- The zeroth connection map is the identity comparison transported to the empty product. -/
lemma iterateIso_zero_hom (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    (iterateIso σ I 0 E).hom =
      ((iterIdeal_zero I σ).symm ▸ (idIso ⊤ E.sheaf).hom :
        (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I.iterIdeal σ 0).support.compl)).obj E.sheaf ⟶
          (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I.iterIdeal σ 0).support.compl)).obj
            ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E.sheaf)) ≫
      (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I.iterIdeal σ 0).support.compl)).map
        (eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback k).obj E.sheaf)
          (pow_zero_asHom σ).symm)) :=
  transportIso_hom (pow_zero_asHom σ).symm (iterIdeal_zero I σ).symm _

/-- The successor connection map is the composite on the product pole complement,
transported to the successor shift and ideal. -/
lemma iterateIso_succ_hom (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    (iterateIso σ I (n + 1) E).hom =
      ((iterIdeal_succ' I σ n).symm ▸ (compIso E.iso (iterateIso σ I n E)).hom :
        (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I.iterIdeal σ (n + 1)).support.compl)).obj E.sheaf ⟶
          (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I.iterIdeal σ (n + 1)).support.compl)).obj
            ((FiniteLocallyFreeSheaf.pullback (σ ≫ ((End.of σ) ^ n).asHom)).obj E.sheaf)) ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.iterIdeal σ (n + 1)).support.compl)).map
        (eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback k).obj E.sheaf)
          (pow_succ_asHom σ n).symm)) :=
  transportIso_hom (pow_succ_asHom σ n).symm (iterIdeal_succ' I σ n).symm _

private lemma compIso_idIso_transport {σ τ ρ : X ⟶ X} {I J J' I' : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I) (hτ : 𝟙 X = τ) (hJ : J = J')
    (hρ : σ ≫ τ = ρ) (hI : I * J'.comap σ = I') (he : ρ = σ)
    (hle : I'.support.compl ≤ I.support.compl) :
    (transportIso hρ hI (compIso E.iso (transportIso hτ hJ (idIso J E.sheaf)))).hom ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I'.support.compl)).map
        ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k) he)).hom.app E.sheaf) =
      (enlargeIso σ hle E).hom := by
  subst τ J' ρ I'
  exact compIso_idIso_right J E

/-- After identifying the first power with the original shift, the first iterate is the
original connection on the same pole complement. -/
lemma iterateIso_one (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    (iterateIso σ I 1 E).hom ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.iterIdeal σ 1).support.compl)).map
        ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
          (show ((End.of σ) ^ 1).asHom = σ by simp))).hom.app E.sheaf) =
      (enlargeIso σ (I' := I.iterIdeal σ 1) (by rw [iterIdeal_one]) E).hom :=
  compIso_idIso_transport E (pow_zero_asHom σ).symm (iterIdeal_zero I σ).symm
    (pow_succ_asHom σ 0).symm (iterIdeal_succ' I σ 0).symm (by simp) (by rw [iterIdeal_one])

/-- Every horizontal morphism intertwines the `n`-fold iterated connection isomorphisms. -/
lemma iterateIso_comm (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    (iterateIso σ I n E).hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal I σ n).support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback ((End.of σ) ^ n).asHom).map f.hom.hom) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal I σ n).support.compl)).map
          f.hom.hom ≫
        (iterateIso σ I n F).hom := by
  induction n with
  | zero =>
    refine transportIso_comm (pow_zero_asHom σ).symm (iterIdeal_zero I σ).symm f.hom.hom ?_
    exact idIso_comm ⊤ f.hom.hom
  | succ n ih =>
    exact transportIso_comm (pow_succ_asHom σ n).symm (iterIdeal_succ' I σ n).symm f.hom.hom
      (compIso_comm f.hom.hom (comm f) ih)

-- Exposed so `iterate_obj_iso` and `iterate_map_hom` reduce on the object and morphism fields.
/-- The `n`-fold iteration functor sending a connection for `(σ, I)` to its `n`-th iterate for
`(σⁿ, iterIdeal I σ n)`. -/
@[expose]
def iterate (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    RelativeDifferenceConnection σ I ⥤
      RelativeDifferenceConnection ((End.of σ) ^ n).asHom (iterIdeal I σ n) where
  obj E := mk E.sheaf (iterateIso σ I n E)
  map f := homMk f.hom.hom (by
    rw [mk_iso, mk_iso]
    exact iterateIso_comm σ I n f)
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp]
lemma iterate_obj_sheaf (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) : ((iterate σ I n).obj E).sheaf = E.sheaf :=
  (rfl)

@[simp]
lemma iterate_obj_iso (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    ((iterate σ I n).obj E).iso = iterateIso σ I n E :=
  mk_iso E.sheaf (iterateIso σ I n E)

/-- On connection maps, the first iterate agrees with restriction to the first pole ideal. -/
lemma iterate_one (σ : X ⟶ X) (I : X.IdealSheafData) (E : RelativeDifferenceConnection σ I) :
    ((iterate σ I 1).obj E).iso.hom ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.iterIdeal σ 1).support.compl)).map
        ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
          (show ((End.of σ) ^ 1).asHom = σ by simp))).hom.app E.sheaf) =
      (enlargeIso σ (I' := I.iterIdeal σ 1) (by rw [iterIdeal_one]) E).hom := by
  rw [iterate_obj_iso]
  exact iterateIso_one σ I E

@[simp]
lemma iterate_map_hom (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((iterate σ I n).map f).hom.hom = f.hom.hom :=
  (rfl)

lemma iterate_comp_forget (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    iterate σ I n ⋙ forget ((End.of σ) ^ n).asHom (iterIdeal I σ n) = forget σ I :=
  (rfl)

instance iterate_faithful (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    (iterate σ I n).Faithful where
  map_injective h := hom_ext (congrArg (fun f ↦ f.hom.hom) h)

instance iterate_additive (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    (iterate σ I n).Additive where
  map_add := hom_ext rfl

/-- When the complement of `V(I)` is forward-invariant under `σ`, the `n`-fold iterate of a
connection stays defined over the same pole ideal `I`. -/
@[expose]
def iterateOfInvariant (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection ((End.of σ) ^ n).asHom I :=
  iterate σ I n ⋙ enlarge ((End.of σ) ^ n).asHom
    (compl_support_le_compl_support_iterIdeal_of_invariant hinv n)

@[simp]
lemma iterateOfInvariant_obj_sheaf (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    ((iterateOfInvariant σ I hinv n).obj E).sheaf = E.sheaf :=
  (rfl)

@[simp]
lemma iterateOfInvariant_obj_iso (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    ((iterateOfInvariant σ I hinv n).obj E).iso =
      enlargeIso ((End.of σ) ^ n).asHom
        (compl_support_le_compl_support_iterIdeal_of_invariant hinv n)
        ((iterate σ I n).obj E) :=
  enlarge_obj_iso _ _ _

@[simp]
lemma iterateOfInvariant_map_hom (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((iterateOfInvariant σ I hinv n).map f).hom.hom = f.hom.hom :=
  (rfl)

lemma iterateOfInvariant_comp_forget (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    iterateOfInvariant σ I hinv n ⋙ forget ((End.of σ) ^ n).asHom I = forget σ I :=
  (rfl)

instance iterateOfInvariant_faithful (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    (iterateOfInvariant σ I hinv n).Faithful where
  map_injective h := hom_ext (congrArg (fun f ↦ f.hom.hom) h)

instance iterateOfInvariant_additive (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    (iterateOfInvariant σ I hinv n).Additive where
  map_add := hom_ext rfl

end Iteration

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
