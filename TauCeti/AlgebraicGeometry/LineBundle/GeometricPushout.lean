/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle.Comparison
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.Algebra.Category.Ring.Pullback
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Uniqueness of line-bundle descent on geometric pushouts

Let `W → X`, `W → Y`, `X → Z` and `Y → Z` form a commutative square of schemes for which
the induced rings of sections form a pullback on each open of `Z`. In particular, geometric
pushouts satisfy this condition. Two invertible sheaves on `Z` whose pullbacks to `X` and `Y`
are identified compatibly with the gluing on `W` are isomorphic
(`CategoryTheory.CommSq.nonempty_iso_of_pullback_compatible`).

Global units exactness for scheme pushouts is proved in
`TauCeti.AlgebraicGeometry.Limits.Pushout`. Local unit lifting along a closed immersion over a
finite morphism is proved in `TauCeti.AlgebraicGeometry.Morphisms.Finite.UnitLifting`.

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
  have hcomp_eq := pullbackCompIsoOfCommSq_restrict_comp_eq h αX αY hα a σ huX huY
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
  · exact c.appTop_overlap_eq_of_restriction f (fun k ↦ (hspec k).1) hovX a b
  · exact c.appTop_overlap_eq_of_restriction g (fun k ↦ (hspec k).2) hovY a b

private lemma compatibleGluing_comparison (h : CommSq i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules}
    (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    {L₁ L₂ : Z.Modules}
    {eX₁ : L_X ≅ (pullback f).obj L₁} {eY₁ : L_Y ≅ (pullback g).obj L₁}
    {eX₂ : L_X ≅ (pullback f).obj L₂} {eY₂ : L_Y ≅ (pullback g).obj L₂}
    (h₁ : h.IsCompatibleGluing φ L₁ eX₁ eY₁)
    (h₂ : h.IsCompatibleGluing φ L₂ eX₂ eY₂) :
    (pullback i).map (eX₁.symm ≪≫ eX₂).hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map (eY₁.symm ≪≫ eY₂).hom := by
  rw [CommSq.isCompatibleGluing_iff] at h₁ h₂
  have sq₁ := CommSq.horiz_inv (f := (pullback i).mapIso eX₁)
    (i := (pullback j).mapIso eY₁) (g := φ.hom)
    (h := (pullbackCompIsoOfCommSq h).hom.app L₁) ⟨h₁⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
  exact (sq₁.horiz_comp (CommSq.mk h₂)).w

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
  have hα := compatibleGluing_comparison h φ h₁ h₂
  choose U _ hzU hU₁ hU₂ using exists_isAffineOpen_mem_trivializations L₁ L₂
  have hcov : ⨆ z, U z = ⊤ := eq_top_iff.mpr fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hzU z⟩
  let fZ z := (U z).ι
  let D₁ := (qcohPseudofunctor.toDescentData fZ).obj
    ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)
  let D₂ := (qcohPseudofunctor.toDescentData fZ).obj
    ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)
  have hinv (z : Z) : SheafOfModules.isInvertible (U z).toScheme (D₂.obj z).obj :=
    isInvertible_descentData_chart (U := U) L₂ z
  let σQ (z : Z) : D₁.obj z ≅ D₂.obj z := ObjectProperty.isoMk _
    (((restrictFunctorIsoPullback (U z).ι).app L₁).symm ≪≫ (hU₁ z).some.symm ≪≫
      (hU₂ z).some ≪≫ (restrictFunctorIsoPullback (U z).ι).app L₂)
  let c := UnitCocycle.ofIso D₁ D₂ σQ hinv
  obtain ⟨uX, huX, hovX⟩ := UnitCocycle.exists_units_of_iso_twist
    (U := fun z ↦ f ⁻¹ᵁ U z)
    (fun z ↦ @SheafOfModules.isInvertible_pullback _ _ (f ∣_ U z) (D₂.obj z).obj (hinv z))
    (descentDataComparisonIso f αX σQ)
  obtain ⟨uY, huY, hovY⟩ := UnitCocycle.exists_units_of_iso_twist
    (U := fun z ↦ g ⁻¹ᵁ U z)
    (fun z ↦ @SheafOfModules.isInvertible_pullback _ _ (g ∣_ U z) (D₂.obj z).obj (hinv z))
    (descentDataComparisonIso g αY σQ)
  have hagree (z : Z) : (i ∣_ f ⁻¹ᵁ U z).appTop (uX z).val =
      (j.resLE (g ⁻¹ᵁ U z) (i ⁻¹ᵁ f ⁻¹ᵁ U z) (h.preimage_preimage_eq (U z)).le).appTop
        (uY z).val :=
    units_agree_of_pullback_compatible h αX αY hα z ((ObjectProperty.ι _).mapIso (σQ z))
      ((huX z).trans (descentDataComparisonIso_hom_app f αX σQ z))
      ((huY z).trans (descentDataComparisonIso_hom_app g αY σQ z))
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
