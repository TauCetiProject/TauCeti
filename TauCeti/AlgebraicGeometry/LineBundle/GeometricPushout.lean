/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout
public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle.Comparison
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Gluing.Unit
public import TauCeti.AlgebraicGeometry.Modules.Pullback.CompatibleGluing
public import TauCeti.AlgebraicGeometry.Scheme.Opens

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Uniqueness of line-bundle descent on geometric pushouts

Let `W → X`, `W → Y`, `X → Z` and `Y → Z` form a commutative square of schemes for which
the induced rings of sections form a pullback on each open of `Z`. Geometric pushouts satisfy
this condition. Two invertible sheaves on `Z` whose pullbacks to `X` and `Y` are identified
compatibly with the gluing on `W` are isomorphic
(`CategoryTheory.CommSq.nonempty_iso_of_pullback_iso` and
`CategoryTheory.CommSq.nonempty_iso_of_isCompatibleGluing`). For arbitrary identifications,
`CategoryTheory.CommSq.nonempty_iso_iff_gluingUnit_mem_range` tests whether their discrepancy
can be removed by rescaling. If moreover every unit on `W`
extends to `X`, no compatibility is needed: a line-bundle class on `Z` is determined by its
restrictions to `X` and `Y` (`CategoryTheory.CommSq.lineBundleClass_eq_of_pullback_eq`).

Global units exactness for scheme pushouts is proved in
`TauCeti.AlgebraicGeometry.Limits.Pushout`. Local unit lifting along a closed immersion over an
integral morphism is proved in
`TauCeti.AlgebraicGeometry.Morphisms.Integral.UnitLifting`.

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

/-- Diagram chase comparing the pulled-back endomorphisms around the restricted square. -/
private lemma pullbackCompIsoOfCommSq_restrict_comp_eq
    (h : CommSq i j f g) {L₁ L₂ : Z.Modules}
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom)
    (V : Z.Opens) (σ : (pullback V.ι).obj L₁ ≅ (pullback V.ι).obj L₂) :
    (pullback (i ∣_ f ⁻¹ᵁ V)).map
        ((pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f V))).hom.app L₂ ≫
      (pullback (f ⁻¹ᵁ V).ι).map αX.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f V))).inv.app L₁ ≫
      (pullback (f ∣_ V)).map σ.hom) ≫
        (pullbackCompIsoOfCommSq (h.restrict V)).hom.app ((pullback V.ι).obj L₂) =
      (pullbackCompIsoOfCommSq (h.restrict V)).hom.app ((pullback V.ι).obj L₂) ≫
        (pullback (j.resLE (g ⁻¹ᵁ V) (i ⁻¹ᵁ f ⁻¹ᵁ V)
          (h.preimage_preimage_eq V).le)).map
        ((pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g V))).hom.app L₂ ≫
      (pullback (g ⁻¹ᵁ V).ι).map αY.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g V))).inv.app L₁ ≫
      (pullback (g ∣_ V)).map σ.hom) := by
  have hr := pullbackCompIsoOfCommSq_restrict_hom_comm h αX αY hα V
  have hn := (pullbackCompIsoOfCommSq (h.restrict V)).hom.naturality σ.hom
  simp only [Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc] at hr ⊢
  rw [hn, reassoc_of% hr]

/-- The comparison equation `hα` makes the chart units in
`nonempty_iso_of_pullback_iso` agree on `W`. -/
private lemma units_agree_of_isCompatibleGluing {κ : Type*} {U : κ → Z.Opens}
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
  have hcomp_eq := pullbackCompIsoOfCommSq_restrict_comp_eq h αX αY hα (U a) σ
  rw [← huX, ← huY] at hcomp_eq
  let iU : (i ⁻¹ᵁ f ⁻¹ᵁ U a).toScheme ⟶ (f ⁻¹ᵁ U a).toScheme := i ∣_ f ⁻¹ᵁ U a
  let L := (pullback (U a).ι).obj L₂
  let LX := (pullback (f ∣_ U a)).obj L
  let LY := (pullback (g ∣_ U a)).obj L
  let e : (pullback iU).obj LX ≅ (pullback jU).obj LY :=
    (pullbackCompIsoOfCommSq (h.restrict (U a))).app L
  have hc : (pullback iU).map (globalSectionsSmul LX uX.val) ≫ e.hom =
      e.hom ≫ (pullback jU).map (globalSectionsSmul LY uY.val) := by
    simpa only [e, Iso.app_hom] using hcomp_eq
  rw [pullback_map_globalSectionsSmul iU LX uX.val,
    pullback_map_globalSectionsSmul jU LY uY.val, globalSectionsSmul_naturality e.hom] at hc
  have : SheafOfModules.isInvertible (i ⁻¹ᵁ f ⁻¹ᵁ U a).toScheme ((pullback jU).obj LY) :=
    @SheafOfModules.isInvertible_pullback _ _ jU _
      (@SheafOfModules.isInvertible_pullback _ _ (g ∣_ U a) _
        (@SheafOfModules.isInvertible_pullback _ _ (U a).ι L₂ inferInstance))
  exact globalSectionsSmul_injective ((pullback jU).obj LY) ((cancel_epi e.hom).mp hc)

/-- Units on `Z` whose restrictions to `X` and `Y` satisfy the pulled-back cocycle overlap
equations satisfy the cocycle overlap equation on `Z`. -/
private lemma cocycle_overlap_of_pullback {κ : Type*} {U : κ → Z.Opens}
    (h : CommSq i j f g)
    (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le))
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
    ((forget CommRingCat.{u}).map_isPullback
      ((h.isPullback_appTop_restrict_iff _).mpr (hp (U a ⊓ U b))))
  · simp only [TypeCat.ofHom_apply]
    rw [map_mul, appTop_morphismRestrict_homOfLE_apply, appTop_morphismRestrict_homOfLE_apply,
      (hspec a).1, (hspec b).1, ← c.pull_valInf_eq_appTop f a b]
    exact hovX a b
  · simp only [TypeCat.ofHom_apply]
    rw [map_mul, appTop_morphismRestrict_homOfLE_apply, appTop_morphismRestrict_homOfLE_apply,
      (hspec a).2, (hspec b).2, ← c.pull_valInf_eq_appTop g a b]
    exact hovY a b

/-- Two invertible sheaves with pullback isomorphisms on the two sides of a sectionwise
pullback square are isomorphic if the isomorphisms agree on the overlap. -/
theorem _root_.CategoryTheory.CommSq.nonempty_iso_of_pullback_iso
    (h : CommSq i j f g)
    (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le))
    {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom) :
    Nonempty (L₁ ≅ L₂) := by
  choose U _ hzU hU₁ hU₂ using exists_isAffineOpen_mem_trivializations L₁ L₂
  have hcov : ⨆ z, U z = ⊤ := eq_top_iff.mpr fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hzU z⟩
  let fZ z := (U z).ι
  let Q₁ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩
  let Q₂ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩
  let D₁ := (qcohPseudofunctor.toDescentData fZ).obj Q₁
  let D₂ := (qcohPseudofunctor.toDescentData fZ).obj Q₂
  have hinv (z : Z) : SheafOfModules.isInvertible (U z).toScheme (D₂.obj z).obj :=
    SheafOfModules.isInvertible_pullback (U z).ι L₂
  let σQ (z : Z) : D₁.obj z ≅ D₂.obj z := ObjectProperty.isoMk _
    (((restrictFunctorIsoPullback (U z).ι).app L₁).symm ≪≫ (hU₁ z).some.symm ≪≫
      (hU₂ z).some ≪≫ (restrictFunctorIsoPullback (U z).ι).app L₂)
  let c := UnitCocycle.ofIso D₁ D₂ σQ hinv
  obtain ⟨uX, huX, hovX⟩ := UnitCocycle.exists_units_of_iso_twist
    (U := fun z ↦ f ⁻¹ᵁ U z)
    (fun z ↦ @SheafOfModules.isInvertible_pullback _ _ (f ∣_ U z) (D₂.obj z).obj (hinv z))
    (descentDataComparisonIso fZ (fun a ↦ (f ⁻¹ᵁ U a).ι) f (fun a ↦ f ∣_ U a)
        (fun a ↦ morphismRestrict_ι f (U a)) Q₁ Q₂ hinv αX σQ)
  obtain ⟨uY, huY, hovY⟩ := UnitCocycle.exists_units_of_iso_twist
    (U := fun z ↦ g ⁻¹ᵁ U z)
    (fun z ↦ @SheafOfModules.isInvertible_pullback _ _ (g ∣_ U z) (D₂.obj z).obj (hinv z))
    (descentDataComparisonIso fZ (fun a ↦ (g ⁻¹ᵁ U a).ι) g (fun a ↦ g ∣_ U a)
        (fun a ↦ morphismRestrict_ι g (U a)) Q₁ Q₂ hinv αY σQ)
  have hagree (z : Z) : (i ∣_ f ⁻¹ᵁ U z).appTop (uX z).val =
      (j.resLE (g ⁻¹ᵁ U z) (i ⁻¹ᵁ f ⁻¹ᵁ U z) (h.preimage_preimage_eq (U z)).le).appTop
        (uY z).val :=
    units_agree_of_isCompatibleGluing h αX αY hα z ((ObjectProperty.ι _).mapIso (σQ z))
      ((huX z).trans (descentDataComparisonIso_hom_app
        fZ (fun a ↦ (f ⁻¹ᵁ U a).ι) f (fun a ↦ f ∣_ U a)
        (fun a ↦ morphismRestrict_ι f (U a)) Q₁ Q₂ hinv αX σQ z))
      ((huY z).trans (descentDataComparisonIso_hom_app
        fZ (fun a ↦ (g ⁻¹ᵁ U a).ι) g (fun a ↦ g ∣_ U a)
        (fun a ↦ morphismRestrict_ι g (U a)) Q₁ Q₂ hinv αY σQ z))
  have hunit (z : Z) :=
    ((h.isPullback_appTop_restrict_iff _).mpr (hp (U z))).existsUnique_unit_of_commRingCat
      (uX z) (uY z)
  choose uZ huZ_spec _ using fun z ↦ hunit z (hagree z)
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

/-- **Uniqueness of glued line bundles.** For a commutative square whose rings of sections over
every open of `Z` form a pullback, two invertible sheaves on `Z` whose pullbacks to `X` and `Y`
are identified with `(L_X, L_Y)` compatibly with `φ` on `W` are isomorphic. -/
theorem _root_.CategoryTheory.CommSq.nonempty_iso_of_isCompatibleGluing
    (h : CommSq i j f g)
    (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le))
    {L_X : X.Modules} {L_Y : Y.Modules}
    (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    {eX₁ : L_X ≅ (pullback f).obj L₁} {eY₁ : L_Y ≅ (pullback g).obj L₁}
    {eX₂ : L_X ≅ (pullback f).obj L₂} {eY₂ : L_Y ≅ (pullback g).obj L₂}
    (h₁ : h.IsCompatibleGluing φ L₁ eX₁ eY₁)
    (h₂ : h.IsCompatibleGluing φ L₂ eX₂ eY₂) :
    Nonempty (L₁ ≅ L₂) :=
  h.nonempty_iso_of_pullback_iso hp (eX₁.symm ≪≫ eX₂) (eY₁.symm ≪≫ eY₂)
    (CommSq.IsCompatibleGluing.comparison_comm h φ h₁ h₂)

/-- Compatible gluings of two invertible sheaves on a geometric pushout are isomorphic. -/
theorem IsGeometricPushout.nonempty_iso_of_isCompatibleGluing
    (h : IsGeometricPushout i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules}
    (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    {eX₁ : L_X ≅ (pullback f).obj L₁} {eY₁ : L_Y ≅ (pullback g).obj L₁}
    {eX₂ : L_X ≅ (pullback f).obj L₂} {eY₂ : L_Y ≅ (pullback g).obj L₂}
    (h₁ : h.toCommSq.IsCompatibleGluing φ L₁ eX₁ eY₁)
    (h₂ : h.toCommSq.IsCompatibleGluing φ L₂ eX₂ eY₂) :
    Nonempty (L₁ ≅ L₂) :=
  h.toCommSq.nonempty_iso_of_isCompatibleGluing h.isPullback_app φ h₁ h₂

/-- Two line bundles identified on both sides of the square are isomorphic exactly when
their comparison unit is a ratio of restrictions of global units. This requires only the
pullback property for rings of sections on opens. -/
theorem _root_.CategoryTheory.CommSq.nonempty_iso_iff_gluingUnit_mem_range
    (h : CommSq i j f g) {L M : Z.Modules} [SheafOfModules.isInvertible Z M]
    (a : (pullback f).obj L ≅ (pullback f).obj M)
    (b : (pullback g).obj L ≅ (pullback g).obj M)
    [SheafOfModules.isInvertible Z L]
    (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le)) :
    Nonempty (L ≅ M) ↔ h.gluingUnit a b ∈
      (MonoidHom.unitsDivHom i.appTop.hom.toMonoidHom j.appTop.hom.toMonoidHom).range := by
  constructor
  · rintro ⟨e⟩
    simpa only [CommSq.gluingUnit_mapIso, div_one] using
      h.gluingUnit_div_mem_range a b ((pullback f).mapIso e) ((pullback g).mapIso e)
  · rintro ⟨⟨x, y⟩, he⟩
    exact h.nonempty_iso_of_pullback_iso hp
      (a ≪≫ asIso (globalSectionsSmul _ x)) (b ≪≫ asIso (globalSectionsSmul _ y))
      (by rw [← h.gluingUnit_eq_one_iff, h.gluingUnit_trans_globalSectionsSmul, he]; simp)

/-- On a geometric pushout a pair of local identifications gives a global isomorphism
up to rescaling exactly when its comparison unit is a ratio of restrictions. -/
theorem IsGeometricPushout.nonempty_iso_iff_gluingUnit_mem_range
    (h : IsGeometricPushout i j f g) {L M : Z.Modules}
    [SheafOfModules.isInvertible Z L] [SheafOfModules.isInvertible Z M]
    (a : (pullback f).obj L ≅ (pullback f).obj M)
    (b : (pullback g).obj L ≅ (pullback g).obj M) :
    Nonempty (L ≅ M) ↔ h.toCommSq.gluingUnit a b ∈
      (MonoidHom.unitsDivHom i.appTop.hom.toMonoidHom j.appTop.hom.toMonoidHom).range :=
  h.toCommSq.nonempty_iso_iff_gluingUnit_mem_range a b h.isPullback_app

/-- **Line bundles on a square with units extending.** For a commutative square whose rings of
sections over every open of `Z` form a pullback, for instance two closed subschemes, their
intersection and their union, and such that every unit on `W` extends to `X`, a line-bundle class
on `Z` is determined by its restrictions to `X` and to `Y`. -/
theorem _root_.CategoryTheory.CommSq.lineBundleClass_eq_of_pullback_eq (h : CommSq i j f g)
    (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le))
    (hi : Function.Surjective (Units.map i.appTop.hom.toMonoidHom)) {a b : LineBundleClass Z}
    (hf : LineBundleClass.pullback f a = LineBundleClass.pullback f b)
    (hg : LineBundleClass.pullback g a = LineBundleClass.pullback g b) : a = b := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective b
  simp only [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj] at hf hg ⊢
  apply (h.nonempty_iso_iff_gluingUnit_mem_range hf.some hg.some hp).mpr
  obtain ⟨x, hx⟩ := hi (h.gluingUnit hf.some hg.some)
  exact ⟨(x, 1), by simpa using hx⟩

end GluingUniqueness

end TauCeti.AlgebraicGeometry
