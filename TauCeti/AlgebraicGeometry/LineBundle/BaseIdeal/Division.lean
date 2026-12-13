/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

/-!
# Dividing sections of a line bundle by an effective Cartier divisor

Let `D` be an effective Cartier divisor on a scheme `X`, with ideal sheaf `I`, and let `L` be a
line bundle. Tensoring the inclusion `I ⟶ 𝒪_X` with `L` embeds the twist `L(-D) = I ⊗ L` in `L`
(`InvertibleSheaf.idealTwistInclusion`). A morphism `ev : F ⟶ L` from a quasicoherent module
factors through this inclusion exactly when the image ideal of its pairing with the dual line
bundle is contained in `I`, and then the factorization is unique. For a global section `s` this
says that `s` is the image of a section of `L(-D)` exactly when the zero scheme of `s` contains
`D`; the quotient section is `InvertibleSheaf.divideSection`.

If the image ideal of `ev` is exactly `I`, its factorization through `L(-D)` is an epimorphism.
Applied to the base ideal of a family of sections, this says that dividing the family by its
base scheme, when that is an effective Cartier divisor, leaves a family without base points
(`InvertibleSheaf.iSup_nonvanishingLocus_divideSection`). In particular, on an integral scheme a
nonzero section divided by its own zero divisor vanishes nowhere
(`InvertibleSheaf.nonvanishingLocus_divideSection_self`).

## References

* The Stacks Project, Tag 01X0, for the correspondence between effective Cartier divisors and
  invertible sheaves with a regular section.
* Adapted from `QPainleve/AlgebraicGeometry/CartierDivisor/SectionDivision.lean` in
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/CartierDivisor/SectionDivision.lean)
  (Apache-2.0).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I : X.IdealSheafData}

/-- The underlying sheaf of the twist `L(-D)` of a line bundle `L` by an effective Cartier divisor
`D` with ideal sheaf `I` is `I ⊗ L`. -/
def idealTwistIso (hI : I.IsEffectiveCartier) :
    (hI.toInvertibleSheaf.tensorProduct L).obj ≅ I.sheaf ⊗ L.obj :=
  tensorProductObjIso _ _ ≪≫ whiskerRightIso (eqToIso hI.toInvertibleSheaf_obj) _

/-- The inclusion `L(-D) ⟶ L` of the twist of `L` by an effective Cartier divisor `D`, induced by
the inclusion of the ideal sheaf `I` of `D` into the structure sheaf. -/
def idealTwistInclusion (hI : I.IsEffectiveCartier) :
    (hI.toInvertibleSheaf.tensorProduct L).obj ⟶ L.obj :=
  (L.idealTwistIso hI).hom ≫ I.sheafιUnit ▷ L.obj ≫ (λ_ L.obj).hom

/-- The inclusion `L(-D) ⟶ L` is `I ⊗ L ⟶ 𝒪_X ⊗ L ≅ L`. -/
@[reassoc]
theorem idealTwistInclusion_def (hI : I.IsEffectiveCartier) :
    L.idealTwistInclusion hI = (L.idealTwistIso hI).hom ≫ I.sheafιUnit ▷ L.obj ≫ (λ_ L.obj).hom :=
  (rfl)

/-- The inclusion `L(-D) ⟶ L` is a monomorphism: tensoring with the line bundle `L` preserves the
monomorphism `I ⟶ 𝒪_X`. -/
instance mono_idealTwistInclusion (hI : I.IsEffectiveCartier) :
    Mono (L.idealTwistInclusion hI) := by
  have h := (tensorRightDualEquivalence L).inverse.map_mono I.sheafιUnit
  rw [tensorRightDualEquivalence_inverse] at h
  have : Mono (I.sheafιUnit ▷ L.obj) := h
  rw [idealTwistInclusion_def]
  infer_instance

/-- The inclusion `L(-D) ⟶ L` is injective on global sections. -/
theorem idealTwistInclusion_app_injective (hI : I.IsEffectiveCartier) :
    Function.Injective ((L.idealTwistInclusion hI).app ⊤) := by
  let H := hI.toInvertibleSheaf.tensorProduct L
  have key (u : Γ(H.obj, ⊤)) : L.obj.unitHomEquivTop (H.obj.unitHomEquivTop.symm u ≫
      L.idealTwistInclusion hI) = (L.idealTwistInclusion hI).app ⊤ u :=
    (unitHomEquivTop_comp H.obj _ _).trans (congrArg _ (H.obj.unitHomEquivTop.apply_symm_apply u))
  intro t t' h
  apply H.obj.unitHomEquivTop.symm.injective
  apply (cancel_mono (L.idealTwistInclusion hI)).mp
  exact L.obj.unitHomEquivTop.injective ((key t).trans (h.trans (key t').symm))

/-- Pairing the inclusion `L(-D) ⟶ L` with the dual line bundle factors through the inclusion
`I ⟶ 𝒪_X`. -/
private theorem dualEvaluation_idealTwistInclusion (hI : I.IsEffectiveCartier) :
    L.dualEvaluation (L.idealTwistInclusion hI) =
      ((L.idealTwistIso hI).hom ▷ _ ≫ (α_ _ _ _).hom ≫ I.sheaf ◁ (ihom.ev L.obj).app _ ≫
        (ρ_ _).hom) ≫ I.sheafιUnit := by
  -- Move `I ⟶ 𝒪_X` past the unitors and the evaluation by naturality. The evaluation lands in
  -- `(𝟭 X.Modules).obj (𝟙_ X.Modules)`, which `Functor.id_obj` unfolds.
  simp only [dualEvaluation_def, idealTwistInclusion_def, comp_whiskerRight,
    leftUnitor_whiskerRight, Category.assoc, ← leftUnitor_naturality,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, Functor.id_obj, unitors_equal,
    rightUnitor_naturality]

/-- **Division by an effective Cartier divisor.** A morphism `ev : F ⟶ L` from a quasicoherent
module factors through the inclusion `L(-D) ⟶ L` exactly when the image ideal of its pairing
with the dual line bundle is contained in the ideal sheaf `I` of `D`. -/
theorem exists_comp_idealTwistInclusion_eq_iff (hI : I.IsEffectiveCartier) {F : X.Modules}
    [F.IsQuasicoherent] (ev : F ⟶ L.obj) :
    (∃ g, g ≫ L.idealTwistInclusion hI = ev) ↔ (L.dualEvaluation ev).imageIdealSheaf ≤ I := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [dualEvaluation_comp, dualEvaluation_idealTwistInclusion, ← Category.assoc,
      Scheme.IdealSheafData.sheafιUnit_def]
    exact Hom.imageIdealSheaf_le_of_factor _ I _ rfl
  · intro h
    refine ⟨L.toImageIdealSheafTensor ev ≫ (Scheme.IdealSheafData.sheafHomOfLE _ h) ▷ L.obj ≫
      (L.idealTwistIso hI).inv, ?_⟩
    rw [idealTwistInclusion_def, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← comp_whiskerRight_assoc, Scheme.IdealSheafData.sheafιUnit_def,
      Scheme.IdealSheafData.sheafHomOfLE_sheafι, ← Scheme.IdealSheafData.sheafιUnit_def,
      toImageIdealSheafTensor_comp]

/-- If the image ideal of the pairing of `ev : F ⟶ L` with the dual line bundle is exactly the
ideal sheaf `I` of `D`, the factorization of `ev` through `L(-D)` is an epimorphism. -/
theorem epi_of_comp_idealTwistInclusion_eq (hI : I.IsEffectiveCartier) {F : X.Modules}
    [F.IsQuasicoherent] {ev : F ⟶ L.obj} (g : F ⟶ (hI.toInvertibleSheaf.tensorProduct L).obj)
    (hg : g ≫ L.idealTwistInclusion hI = ev) (h : (L.dualEvaluation ev).imageIdealSheaf = I) :
    Epi g := by
  have hq : g = L.toImageIdealSheafTensor ev ≫
      eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ▷ L.obj ≫ (L.idealTwistIso hI).inv := by
    apply (cancel_mono (L.idealTwistInclusion hI)).mp
    rw [hg, idealTwistInclusion_def, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← comp_whiskerRight_assoc, Scheme.IdealSheafData.eqToHom_sheafιUnit h,
      toImageIdealSheafTensor_comp]
  rw [hq]
  infer_instance

/-- A global section `s` of `L` is the image of a section of `L(-D)` exactly when the zero scheme
of `s` contains `D`, that is, when the zero ideal sheaf of `s` is contained in the ideal sheaf `I`
of `D`. -/
theorem exists_idealTwistInclusion_app_eq_iff (hI : I.IsEffectiveCartier) (s : Γ(L.obj, ⊤)) :
    (∃ t, (L.idealTwistInclusion hI).app ⊤ t = s) ↔ L.zeroIdealSheaf s ≤ I := by
  let H := hI.toInvertibleSheaf.tensorProduct L
  rw [zeroIdealSheaf_eq_imageIdealSheaf_dualEvaluation]
  refine Iff.trans ?_ (L.exists_comp_idealTwistInclusion_eq_iff hI (F := 𝟙_ X.Modules)
    (L.obj.unitHomEquivTop.symm s))
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨H.obj.unitHomEquivTop.symm t, L.obj.unitHomEquivTop.injective ?_⟩
    exact (unitHomEquivTop_comp H.obj _ _).trans
      ((congrArg _ (H.obj.unitHomEquivTop.apply_symm_apply t)).trans
        (L.obj.unitHomEquivTop.apply_symm_apply _).symm)
  · rintro ⟨g, hg⟩
    refine ⟨H.obj.unitHomEquivTop g, ?_⟩
    exact (unitHomEquivTop_comp H.obj g _).symm.trans
      ((congrArg L.obj.unitHomEquivTop hg).trans (L.obj.unitHomEquivTop.apply_symm_apply s))

/-- The quotient `s / D ∈ Γ(L(-D))` of a global section `s` of `L` whose zero scheme contains the
effective Cartier divisor `D`: the unique section of `L(-D)` mapping to `s`. -/
def divideSection (hI : I.IsEffectiveCartier) (s : Γ(L.obj, ⊤)) (hs : L.zeroIdealSheaf s ≤ I) :
    Γ((hI.toInvertibleSheaf.tensorProduct L).obj, ⊤) :=
  ((L.exists_idealTwistInclusion_app_eq_iff hI s).mpr hs).choose

/-- The quotient `s / D` maps to `s` under the inclusion `L(-D) ⟶ L`. -/
@[simp]
theorem idealTwistInclusion_app_divideSection (hI : I.IsEffectiveCartier) (s : Γ(L.obj, ⊤))
    (hs : L.zeroIdealSheaf s ≤ I) :
    (L.idealTwistInclusion hI).app ⊤ (L.divideSection hI s hs) = s :=
  ((L.exists_idealTwistInclusion_app_eq_iff hI s).mpr hs).choose_spec

/-- The quotient `s / D` is the only section of `L(-D)` mapping to `s`. -/
theorem eq_divideSection_iff (hI : I.IsEffectiveCartier) (s : Γ(L.obj, ⊤))
    (hs : L.zeroIdealSheaf s ≤ I) (t : Γ((hI.toInvertibleSheaf.tensorProduct L).obj, ⊤)) :
    t = L.divideSection hI s hs ↔ (L.idealTwistInclusion hI).app ⊤ t = s := by
  rw [← (L.idealTwistInclusion_app_injective hI).eq_iff, idealTwistInclusion_app_divideSection]

/-- Dividing the image of a section of `L(-D)` by `D` recovers that section. -/
@[simp]
theorem divideSection_idealTwistInclusion_app (hI : I.IsEffectiveCartier)
    (t : Γ((hI.toInvertibleSheaf.tensorProduct L).obj, ⊤))
    (ht : L.zeroIdealSheaf ((L.idealTwistInclusion hI).app ⊤ t) ≤ I) :
    L.divideSection hI ((L.idealTwistInclusion hI).app ⊤ t) ht = t :=
  ((L.eq_divideSection_iff hI _ ht t).mpr rfl).symm

/-- If the base ideal of a family of sections of `L` is the ideal sheaf `I` of an effective
Cartier divisor `D`, the evaluation of the sections divided by `D` is an epimorphism onto
`L(-D)`. -/
theorem epi_sectionEvaluation_divideSection {ι : Type u} (s : ι → Γ(L.obj, ⊤))
    (hI : I.IsEffectiveCartier) (h : L.baseIdeal s = I) :
    Epi ((hI.toInvertibleSheaf.tensorProduct L).obj.sectionEvaluation
      fun i ↦ L.divideSection hI (s i) ((L.baseIdeal_le_iff s I).mp h.le i)) := by
  refine L.epi_of_comp_idealTwistInclusion_eq hI _ ?_
    ((L.baseIdeal_eq_imageIdealSheaf_dualEvaluation s).symm.trans h)
  refine (sectionEvaluation_comp _ _ _).trans ?_
  simp only [idealTwistInclusion_app_divideSection]

/-- **Removing a Cartier fixed part.** If the base ideal of a family of sections of `L` is the
ideal sheaf `I` of an effective Cartier divisor `D`, the sections divided by `D` have no common
zero: their nonvanishing loci cover `X`. -/
theorem iSup_nonvanishingLocus_divideSection {ι : Type u} (s : ι → Γ(L.obj, ⊤))
    (hI : I.IsEffectiveCartier) (h : L.baseIdeal s = I) :
    ⨆ i, (hI.toInvertibleSheaf.tensorProduct L).obj.nonvanishingLocus
      (L.divideSection hI (s i) ((L.baseIdeal_le_iff s I).mp h.le i)) = ⊤ := by
  rw [← baseIdeal_eq_top_iff, baseIdeal_eq_top_iff_epi_sectionEvaluation]
  exact L.epi_sectionEvaluation_divideSection s hI h

/-- On an integral scheme, a nonzero section `s` of `L`, divided by its own zero divisor `Z(s)`,
is a nowhere vanishing section of `L(-Z(s))`. -/
theorem nonvanishingLocus_divideSection_self [IsIntegral X] {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    Scheme.Modules.nonvanishingLocus
      ((L.isEffectiveCartier_zeroIdealSheaf hs).toInvertibleSheaf.tensorProduct L).obj
      (L.divideSection (L.isEffectiveCartier_zeroIdealSheaf hs) s le_rfl) = ⊤ := by
  have hbase : L.baseIdeal (fun _ : PUnit.{u + 1} ↦ s) = L.zeroIdealSheaf s :=
    le_antisymm ((L.baseIdeal_le_iff _ _).mpr fun _ ↦ le_rfl)
      ((L.baseIdeal_le_iff (fun _ : PUnit.{u + 1} ↦ s) _).mp le_rfl PUnit.unit)
  exact (iSup_unique _).symm.trans (L.iSup_nonvanishingLocus_divideSection
    (fun _ : PUnit.{u + 1} ↦ s) (L.isEffectiveCartier_zeroIdealSheaf hs) hbase)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
