/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout
public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.UnitLifting

import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Algebra.Category.Ring.Limits
import TauCeti.Algebra.Category.Ring.Pullback
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Global units, local unit lifting, and uniqueness of line-bundle descent on geometric pushouts

Consider a geometric pushout square of schemes (`TauCeti.AlgebraicGeometry.IsGeometricPushout`)

```
W ──i──▶ X
│        │
j        f
▼        ▼
Y ──g──▶ Z
```

This file establishes three building blocks for Ferrand/Milnor descent of line bundles and the
Picard Mayer–Vietoris exact sequence on such a square:

1. **Global sections and global units exactness:** the global section rings form a pullback square
   in `CommRingCat` (`CategoryTheory.IsPushout.isPullback_appTop`), giving
   exactness of `1 → Γ(Z, ⊤)ˣ → Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ → Γ(W, ⊤)ˣ`.
2. **Local unit lifting:** when `i` is a closed immersion and `f` is finite, any unit on `W`
   over the preimage of an open neighbourhood of `z ∈ Z` lifts to a unit on `X` over a smaller
   open neighbourhood of `z` (`AlgebraicGeometry.Scheme.Opens.exists_open_mem_unit_lift`).
3. **Uniqueness of glued line bundles:** two invertible sheaves on `Z` whose pullbacks to `X` and
   `Y` are identified compatibly with a gluing isomorphism on `W` are isomorphic
   (`CategoryTheory.CommSq.nonempty_iso_of_pullback_compatible`).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.unitsPullbackProdHom`: the map
  `u ↦ (f^* u, g^* u)` on global units.
* `AlgebraicGeometry.Scheme.Hom.unitsDiffHom`: the map
  `(uX, uY) ↦ i^* uX * (j^* uY)⁻¹` on global units.
* `CategoryTheory.CommSq.IsCompatibleGluing`: compatibility of pullback
  identifications `L_X ≅ f^* L` and `L_Y ≅ g^* L` with a gluing isomorphism `i^* L_X ≅ j^* L_Y`.

## Main results

* `CategoryTheory.IsPushout.isPullback_appTop`,
  `CategoryTheory.IsPushout.unitsPullbackProdHom_injective`, and
  `CategoryTheory.IsPushout.mem_range_unitsPullbackProdHom_iff`: exactness on
  global units.
* `AlgebraicGeometry.Scheme.Opens.exists_open_mem_unit_lift`: local unit lifting along a closed
  immersion over a finite morphism.
* `CategoryTheory.CommSq.nonempty_iso_of_pullback_compatible`: uniqueness of
  a glued line bundle on `Z`.

## References

* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003), Théorème 2.2.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–3.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry.Scheme.Modules Descent

section GluingUniqueness

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- An isomorphism `L_X ≅ f^* L` and `L_Y ≅ g^* L` is compatible with a gluing isomorphism
`φ : i^* L_X ≅ j^* L_Y` around a commutative square `i ≫ f = j ≫ g`. -/
def _root_.CategoryTheory.CommSq.IsCompatibleGluing (sq : CommSq i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules} (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    (L : Z.Modules) (eX : L_X ≅ (pullback f).obj L) (eY : L_Y ≅ (pullback g).obj L) : Prop :=
  (pullback i).map eX.hom ≫ (pullbackCompIsoOfCommSq sq).hom.app L =
    φ.hom ≫ (pullback j).map eY.hom

theorem _root_.CategoryTheory.CommSq.isCompatibleGluing_iff (sq : CommSq i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules} (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    (L : Z.Modules) (eX : L_X ≅ (pullback f).obj L) (eY : L_Y ≅ (pullback g).obj L) :
    sq.IsCompatibleGluing φ L eX eY ↔
      (pullback i).map eX.hom ≫ (pullbackCompIsoOfCommSq sq).hom.app L =
        φ.hom ≫ (pullback j).map eY.hom := Iff.rfl

/-- The pulled-back descent-data comparison isomorphism used in
`nonempty_iso_of_pullback_compatible`. -/
private def descentDataComparisonIso {κ : Type u} {U : κ → Z.Opens}
    {S : Scheme.{u}} (q : S ⟶ Z) {L₁ L₂ : Z.Modules}
    [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    (α : (pullback q).obj L₁ ≅ (pullback q).obj L₂)
    (σQ : ∀ a, ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)).obj a ≅
      ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a)
    (hinv : ∀ a, SheafOfModules.isInvertible (U a).toScheme
      (((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a).obj) :
    let fZ a := (U a).ι; let fS a := (q ⁻¹ᵁ U a).ι; let w a := morphismRestrict_ι q (U a)
    let D₂ := (qcohPseudofunctor.toDescentData fZ).obj
      ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)
    let c := UnitCocycle.ofIso ((qcohPseudofunctor.toDescentData fZ).obj
      ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)) D₂ σQ hinv
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
        (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).obj D₂ ≅
      (c.pull (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).twist
        ((Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
          (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).obj D₂) :=
  let fZ a := (U a).ι; let fS a := (q ⁻¹ᵁ U a).ι; let w a := morphismRestrict_ι q (U a)
  let Q₁ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩
  let Q₂ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩
  let D₁ := (qcohPseudofunctor.toDescentData fZ).obj Q₁
  let D₂ := (qcohPseudofunctor.toDescentData fZ).obj Q₂
  let αQ : (qcohPseudofunctor.map q.op.toLoc).toFunctor.obj Q₁ ≅
      (qcohPseudofunctor.map q.op.toLoc).toFunctor.obj Q₂ := ObjectProperty.isoMk _ α
  ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).app Q₂) ≪≫
    ((qcohPseudofunctor.toDescentData fS).mapIso αQ).symm ≪≫
    ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).app Q₁).symm ≪≫
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).mapIso
      (UnitCocycle.isoTwistOfIso D₁ D₂ σQ hinv) ≪≫
    (UnitCocycle.ofIso D₁ D₂ σQ hinv).pullFunctorObjTwistIso
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w D₂

/-- Component formula for `descentDataComparisonIso`. -/
private lemma descentDataComparisonIso_hom_app {κ : Type u} {U : κ → Z.Opens}
    {S : Scheme.{u}} (q : S ⟶ Z) {L₁ L₂ : Z.Modules}
    [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    (α : (pullback q).obj L₁ ≅ (pullback q).obj L₂)
    (σQ : ∀ a, ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)).obj a ≅
      ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a)
    (hinv : ∀ a, SheafOfModules.isInvertible (U a).toScheme
      (((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a).obj)
    (a : κ) :
    ((descentDataComparisonIso q α σQ hinv).hom.hom a).hom =
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι q (U a)))).hom.app L₂ ≫
        (pullback (q ⁻¹ᵁ U a).ι).map α.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι q (U a)))).inv.app L₁ ≫
        (pullback (q ∣_ U a)).map (σQ a).hom.hom := by
  let Q₁ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩
  let Q₂ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩
  have h1 := qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_hom_hom_hom
    (fun a ↦ (U a).ι) (fun a ↦ (q ⁻¹ᵁ U a).ι) q (fun a ↦ q ∣_ U a)
    (fun a ↦ morphismRestrict_ι q (U a)) Q₂ a
  have h2 := qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_inv_hom_hom
    (fun a ↦ (U a).ι) (fun a ↦ (q ⁻¹ᵁ U a).ι) q (fun a ↦ q ∣_ U a)
    (fun a ↦ morphismRestrict_ι q (U a)) Q₁ a
  have h3 := UnitCocycle.isoTwistOfIso_hom_hom
    ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj Q₁)
    ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj Q₂) σQ hinv a
  simp only [descentDataComparisonIso, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.DescentData.comp_hom, UnitCocycle.pullFunctorObjTwistIso_hom_hom]
  exact congrArg₂ (· ≫ ·) h1 (congrArg₂ (· ≫ ·) rfl
    (congrArg₂ (· ≫ ·) h2
      ((congrArg InducedCategory.Hom.hom (Category.comp_id _)).trans
        (congrArg (fun k ↦ (pullback (q ∣_ U a)).map k.hom) h3))))

/-- Diagram chase comparing the pulled-back endomorphisms around the restricted square. -/
private lemma pullback_cube_comp_eq {κ : Type*} {U : κ → Z.Opens}
    (h : CommSq i j f g) {L₁ L₂ : Z.Modules}
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom)
    (a : κ) (σ : (pullback (U a).ι).obj L₁ ≅ (pullback (U a).ι).obj L₂)
    {φX : (pullback (f ∣_ U a)).obj ((pullback (U a).ι).obj L₂) ⟶
      (pullback (f ∣_ U a)).obj ((pullback (U a).ι).obj L₂)}
    {φY : (pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂) ⟶
      (pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂)}
    (hφX : φX = (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).hom.app L₂ ≫
      (pullback (f ⁻¹ᵁ U a).ι).map αX.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).inv.app L₁ ≫
      (pullback (f ∣_ U a)).map σ.hom)
    (hφY : φY = (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).hom.app L₂ ≫
      (pullback (g ⁻¹ᵁ U a).ι).map αY.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).inv.app L₁ ≫
      (pullback (g ∣_ U a)).map σ.hom) :
    (pullback (i ∣_ f ⁻¹ᵁ U a)).map φX ≫
        (pullbackCompIsoOfCommSq (h.restrict (U a))).hom.app ((pullback (U a).ι).obj L₂) =
      (pullbackCompIsoOfCommSq (h.restrict (U a))).hom.app ((pullback (U a).ι).obj L₂) ≫
        (pullback (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a)
          (h.preimage_preimage_eq (U a)).le)).map φY := by
  let iU := i ∣_ f ⁻¹ᵁ U a
  let jU := j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a) (h.preimage_preimage_eq (U a)).le
  let sqF := CommSq.mk (morphismRestrict_ι f (U a)).symm
  let sqG := CommSq.mk (morphismRestrict_ι g (U a)).symm
  let sqI := CommSq.mk (morphismRestrict_ι i (f ⁻¹ᵁ U a)).symm
  let sqJ := CommSq.mk (Scheme.Hom.resLE_comp_ι j (h.preimage_preimage_eq (U a)).le).symm
  have hαinv : (pullback i).map αX.inv ≫ (pullbackCompIsoOfCommSq h).hom.app L₁ =
      (pullbackCompIsoOfCommSq h).hom.app L₂ ≫ (pullback j).map αY.inv := by
    exact (CommSq.horiz_inv (f := (pullback i).mapIso αX)
      (i := (pullback j).mapIso αY) ⟨hα⟩).w
  have hc₁ := pullbackCompIsoOfCommSq_cube_comm h (h.restrict (U a))
    sqF sqG sqI sqJ L₁
  have hc₂ := reassoc_of% (pullbackCompIsoOfCommSq_cube_comm h
    (h.restrict (U a)) sqF sqG sqI sqJ L₂)
  have hnatσ := (pullbackCompIsoOfCommSq (h.restrict (U a))).hom.naturality σ.hom
  have hnatX := reassoc_of% ((pullbackCompIsoOfCommSq sqI).inv.naturality αX.inv)
  have hnatY := (pullbackCompIsoOfCommSq sqJ).hom.naturality αY.inv
  simp only [Functor.comp_map] at hnatσ hnatX hnatY
  rw [hφX, hφY, ← pullbackCompIsoOfCommSq_inv_app_eq_flip sqF L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqF.flip L₁,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip sqG L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqG.flip L₁,
    show sqF.flip.flip = sqF from rfl, show sqG.flip.flip = sqG from rfl]
  simp only [Functor.map_comp, Category.assoc]
  rw [hnatσ, ← cancel_mono ((pullback jU).map ((pullback (g ∣_ U a)).map σ.inv)),
    ← cancel_mono ((pullback jU).map ((pullbackCompIsoOfCommSq sqG).inv.app L₁))]
  simp only [Category.assoc, jU]
  have hσinv : (pullback (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a)
        (h.preimage_preimage_eq (U a)).le)).map ((pullback (g ∣_ U a)).map σ.hom) ≫
      (pullback (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a)
        (h.preimage_preimage_eq (U a)).le)).map ((pullback (g ∣_ U a)).map σ.inv) =
      𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hσinv,
    ← Functor.map_comp (pullback _) ((pullbackCompIsoOfCommSq sqG).hom.app L₁)
      ((pullbackCompIsoOfCommSq sqG).inv.app L₁),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, hc₁, hc₂,
    ← Functor.map_comp_assoc (pullback iU) ((pullbackCompIsoOfCommSq sqF).hom.app L₁),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, hnatX,
    ← Functor.map_comp_assoc, hαinv, Functor.map_comp_assoc, hnatY]

/-- Compatibility of the chart units extracted in `nonempty_iso_of_pullback_compatible`. -/
private lemma units_agree_of_pullback_compatible {κ : Type*} {U : κ → Z.Opens}
    (h : CommSq i j f g) {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₂]
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom)
    (a : κ) (σ : (pullback (U a).ι).obj L₁ ≅ (pullback (U a).ι).obj L₂)
    {uX : Γ((f ⁻¹ᵁ U a).toScheme, ⊤)ˣ} {uY : Γ((g ⁻¹ᵁ U a).toScheme, ⊤)ˣ}
    (huX : globalSectionsSmul ((pullback (f ∣_ U a)).obj ((pullback (U a).ι).obj L₂)) uX.val =
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).hom.app L₂ ≫
        (pullback (f ⁻¹ᵁ U a).ι).map αX.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).inv.app L₁ ≫
        (pullback (f ∣_ U a)).map σ.hom)
    (huY : globalSectionsSmul ((pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂)) uY.val =
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).hom.app L₂ ≫
        (pullback (g ⁻¹ᵁ U a).ι).map αY.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).inv.app L₁ ≫
        (pullback (g ∣_ U a)).map σ.hom) :
    (i ∣_ f ⁻¹ᵁ U a).appTop uX.val =
      (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a) (h.preimage_preimage_eq (U a)).le).appTop
        uY.val := by
  let jU := j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a) (h.preimage_preimage_eq (U a)).le
  have hcomp_eq := pullback_cube_comp_eq h αX αY hα a σ huX huY
  rw [pullback_map_globalSectionsSmul, pullback_map_globalSectionsSmul,
    globalSectionsSmul_naturality] at hcomp_eq
  have : SheafOfModules.isInvertible (i ⁻¹ᵁ f ⁻¹ᵁ U a).toScheme
      ((pullback jU).obj ((pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂))) :=
    @SheafOfModules.isInvertible_pullback _ _ jU _
      (@SheafOfModules.isInvertible_pullback _ _ (g ∣_ U a) _
        (@SheafOfModules.isInvertible_pullback _ _ (U a).ι L₂ inferInstance))
  exact globalSectionsSmul_injective
    ((pullback jU).obj ((pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂)))
    ((cancel_epi ((pullbackCompIsoOfCommSq (h.restrict (U a))).hom.app
      ((pullback (U a).ι).obj L₂))).mp hcomp_eq)

private lemma overlap_of_restriction {κ : Type u} {U : κ → Z.Opens}
    {S : Scheme.{u}} (q : S ⟶ Z) (c : UnitCocycle fun a ↦ (U a).ι)
    {uZ : ∀ a, Γ((U a).toScheme, ⊤)ˣ} {u : ∀ a, Γ((q ⁻¹ᵁ U a).toScheme, ⊤)ˣ}
    (hspec : ∀ a, (q ∣_ U a).appTop (uZ a).val = (u a).val)
    (hov : ∀ a b,
      (S.homOfLE (inf_le_left : q ⁻¹ᵁ U a ⊓ q ⁻¹ᵁ U b ≤ q ⁻¹ᵁ U a)).appTop (u a).val *
        (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (q ⁻¹ᵁ U a).ι) (α := id)
          (p' := fun a ↦ q ∣_ U a) (fun a ↦ morphismRestrict_ι q (U a))).valInf a b =
      (S.homOfLE (inf_le_right : q ⁻¹ᵁ U a ⊓ q ⁻¹ᵁ U b ≤ q ⁻¹ᵁ U b)).appTop (u b).val)
    (a b : κ) :
    (q ∣_ (U a ⊓ U b)).appTop
      ((Z.homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).appTop (uZ a).val * c.valInf a b) =
    (q ∣_ (U a ⊓ U b)).appTop
      ((Z.homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).appTop (uZ b).val) := by
  rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      morphismRestrict_homOfLE q (U a ⊓ U b) (U a) inf_le_left,
      morphismRestrict_homOfLE q (U a ⊓ U b) (U b) inf_le_right,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, hspec a, hspec b,
      ← UnitCocycle.pull_valInf_eq_appTop q c (fun k ↦ q ∣_ U k)
        (fun k ↦ morphismRestrict_ι q (U k)) a b
        (q ∣_ (U a ⊓ U b)) (morphismRestrict_homOfLE q (U a ⊓ U b) (U a) inf_le_left)
        (morphismRestrict_homOfLE q (U a ⊓ U b) (U b) inf_le_right)]
  exact hov a b

/-- Units on `Z` whose restrictions to `X` and `Y` satisfy the pulled-back cocycle overlap
equations satisfy the cocycle overlap equation on `Z`. -/
private lemma cocycle_overlap_of_pullback {κ : Type u} {U : κ → Z.Opens}
    (h : CommSq i j f g)
    (hp : ∀ V : Z.Opens, IsPullback (f ∣_ V).appTop (g ∣_ V).appTop (i ∣_ f ⁻¹ᵁ V).appTop
      (j.resLE (g ⁻¹ᵁ V) (i ⁻¹ᵁ f ⁻¹ᵁ V) (h.preimage_preimage_eq V).le).appTop)
    (c : UnitCocycle fun a ↦ (U a).ι)
    {uX : ∀ a, Γ((f ⁻¹ᵁ U a).toScheme, ⊤)ˣ} {uY : ∀ a, Γ((g ⁻¹ᵁ U a).toScheme, ⊤)ˣ}
    {uZ : ∀ a, Γ((U a).toScheme, ⊤)ˣ}
    (hspec : ∀ a, (f ∣_ U a).appTop (uZ a).val = (uX a).val ∧
      (g ∣_ U a).appTop (uZ a).val = (uY a).val)
    (hovX : ∀ a b,
      (X.homOfLE (inf_le_left : f ⁻¹ᵁ U a ⊓ f ⁻¹ᵁ U b ≤ f ⁻¹ᵁ U a)).appTop (uX a).val *
        (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (f ⁻¹ᵁ U a).ι) (α := id)
          (p' := fun a ↦ f ∣_ U a) (fun a ↦ morphismRestrict_ι f (U a))).valInf a b =
      (X.homOfLE (inf_le_right : f ⁻¹ᵁ U a ⊓ f ⁻¹ᵁ U b ≤ f ⁻¹ᵁ U b)).appTop (uX b).val)
    (hovY : ∀ a b,
      (Y.homOfLE (inf_le_left : g ⁻¹ᵁ U a ⊓ g ⁻¹ᵁ U b ≤ g ⁻¹ᵁ U a)).appTop (uY a).val *
        (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (g ⁻¹ᵁ U a).ι) (α := id)
          (p' := fun a ↦ g ∣_ U a) (fun a ↦ morphismRestrict_ι g (U a))).valInf a b =
      (Y.homOfLE (inf_le_right : g ⁻¹ᵁ U a ⊓ g ⁻¹ᵁ U b ≤ g ⁻¹ᵁ U b)).appTop (uY b).val)
    (a b : κ) :
    (Z.homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).appTop (uZ a).val * c.valInf a b =
      (Z.homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).appTop (uZ b).val := by
  apply Limits.Types.ext_of_isPullback
    ((forget CommRingCat.{u}).map_isPullback (hp (U a ⊓ U b)))
  · exact overlap_of_restriction f c (fun k ↦ (hspec k).1) hovX a b
  · exact overlap_of_restriction g c (fun k ↦ (hspec k).2) hovY a b

/-- **Uniqueness of glued line bundles.** Two invertible sheaves on `Z` whose pullbacks to `X`
and `Y` are identified with `(L_X, L_Y)` compatibly with `φ` on `W` are isomorphic. -/
theorem _root_.CategoryTheory.CommSq.nonempty_iso_of_pullback_compatible
    (h : CommSq i j f g)
    (hp : ∀ V : Z.Opens, IsPullback (f ∣_ V).appTop (g ∣_ V).appTop (i ∣_ f ⁻¹ᵁ V).appTop
      (j.resLE (g ⁻¹ᵁ V) (i ⁻¹ᵁ f ⁻¹ᵁ V) (h.preimage_preimage_eq V).le).appTop)
    {L_X : X.Modules} {L_Y : Y.Modules}
    (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    {eX₁ : L_X ≅ (pullback f).obj L₁} {eY₁ : L_Y ≅ (pullback g).obj L₁}
    {eX₂ : L_X ≅ (pullback f).obj L₂} {eY₂ : L_Y ≅ (pullback g).obj L₂}
    (h₁ : h.IsCompatibleGluing φ L₁ eX₁ eY₁)
    (h₂ : h.IsCompatibleGluing φ L₂ eX₂ eY₂) :
    Nonempty (L₁ ≅ L₂) := by
  let αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂ := eX₁.symm ≪≫ eX₂
  let αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂ := eY₁.symm ≪≫ eY₂
  have hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom := by
    rw [← cancel_epi ((pullback i).map eX₁.hom)]
    dsimp only [αX, αY, Iso.trans_hom, Iso.symm_hom]
    rw [← Functor.map_comp_assoc, ← Category.assoc eX₁.hom, Iso.hom_inv_id, Category.id_comp,
      h₂, ← Category.assoc, h₁, Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← Category.assoc eY₁.hom, Iso.hom_inv_id, Category.id_comp]
  choose U _ hzU hU₁ hU₂ using exists_isAffineOpen_mem_trivializations L₁ L₂
  have hcov : ⨆ z, U z = ⊤ := eq_top_iff.mpr fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hzU z⟩
  let fZ z := (U z).ι
  let D₁ := (qcohPseudofunctor.toDescentData fZ).obj
    ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)
  let D₂ := (qcohPseudofunctor.toDescentData fZ).obj
    ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)
  have hinv (z : Z) : SheafOfModules.isInvertible (U z).toScheme (D₂.obj z).obj :=
    @SheafOfModules.isInvertible_pullback _ _ (U z).ι L₂ inferInstance
  let σQ (z : Z) : D₁.obj z ≅ D₂.obj z := ObjectProperty.isoMk _
    (((restrictFunctorIsoPullback (U z).ι).app L₁).symm ≪≫ (hU₁ z).some.symm ≪≫
      (hU₂ z).some ≪≫ (restrictFunctorIsoPullback (U z).ι).app L₂)
  let c := UnitCocycle.ofIso D₁ D₂ σQ hinv
  obtain ⟨uX, huX, hovX⟩ := UnitCocycle.exists_units_of_iso_twist
    (U := fun z ↦ f ⁻¹ᵁ U z)
    (fun z ↦ @SheafOfModules.isInvertible_pullback _ _ (f ∣_ U z) (D₂.obj z).obj (hinv z))
    (descentDataComparisonIso f αX σQ hinv)
  obtain ⟨uY, huY, hovY⟩ := UnitCocycle.exists_units_of_iso_twist
    (U := fun z ↦ g ⁻¹ᵁ U z)
    (fun z ↦ @SheafOfModules.isInvertible_pullback _ _ (g ∣_ U z) (D₂.obj z).obj (hinv z))
    (descentDataComparisonIso g αY σQ hinv)
  have hagree (z : Z) : (i ∣_ f ⁻¹ᵁ U z).appTop (uX z).val =
      (j.resLE (g ⁻¹ᵁ U z) (i ⁻¹ᵁ f ⁻¹ᵁ U z) (h.preimage_preimage_eq (U z)).le).appTop
        (uY z).val :=
    units_agree_of_pullback_compatible h αX αY hα z ((ObjectProperty.ι _).mapIso (σQ z))
      ((huX z).trans (descentDataComparisonIso_hom_app f αX σQ hinv z))
      ((huY z).trans (descentDataComparisonIso_hom_app g αY σQ hinv z))
  choose uZ huZ_spec _ using fun z ↦
    (hp (U z)).existsUnique_unit_of_isPullback_commRingCat (uX z) (uY z) (hagree z)
  let ψZ : D₂ ⟶ c.twist D₂ := c.smulToTwistHom D₂ (fun z ↦ (uZ z).val)
      (cocycle_overlap_of_pullback h hp c huZ_spec hovX hovY)
  have _ (z : Z) : IsIso (ψZ.hom z) := by
    apply (ObjectProperty.isIso_hom_iff (ψZ.hom z)).mp
    rw [UnitCocycle.smulToTwistHom_hom_hom]
    exact isIso_globalSectionsSmul_units _ (uZ z)
  let eD₂ : D₂ ≅ c.twist D₂ := Pseudofunctor.DescentData.isoMk (fun z ↦ asIso (ψZ.hom z)) ψZ.comm
  exact ⟨(ObjectProperty.ι (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).mapIso
    ((qcohPseudofunctor.fullyFaithfulToDescentData fZ
      (Scheme.ofArrows_opens_mem_fpqcTopology U hcov)).preimageIso
        (UnitCocycle.isoTwistOfIso D₁ D₂ σQ hinv ≪≫ eD₂.symm))⟩

end GluingUniqueness

end TauCeti.AlgebraicGeometry
