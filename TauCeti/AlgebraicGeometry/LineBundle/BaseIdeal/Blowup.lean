/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic

/-!
# Resolving section evaluation by blowing up the base ideal

On the blowup of the common zero ideal of a family of sections of a line bundle,
the pullbacks of the sections factor through the pulled-back line bundle twisted by
the exceptional ideal. The resulting sections generate the twisted line bundle
everywhere, so they can be used to construct a morphism to projective space.

The division by the exceptional ideal is adapted from
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`AlgebraicGeometry/CartierDivisor/SectionDivision.lean` and
`AlgebraicGeometry/ProjectiveSpectrum/Sections/Extension.lean`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- On the blowup of the base ideal, the pulled-back sections lift to a generating family of
the pullback line bundle twisted by the exceptional ideal. The displayed equality identifies the
evaluation of the lifted family followed by the inclusion with evaluation of the original
pulled-back sections. -/
theorem exists_sections_blowupBaseIdeal {X : Scheme.{u}} (L : InvertibleSheaf X)
    {ι : Type u} (s : ι → Γ(L.obj, ⊤)) :
    let I := L.baseIdeal s
    let π := I.blowupToBase
    let M := (InvertibleSheaf.pullback π).obj L
    let E := I.comap π
    let hE := I.isEffectiveCartier_comap_blowupToBase
    let K := hE.toInvertibleSheaf.tensorProduct M
    let e : K.obj ≅ E.sheaf ⊗ M.obj :=
      tensorProductObjIso _ _ ≪≫ whiskerRightIso (eqToIso hE.toInvertibleSheaf_obj) _
    ∃ t : ι → Γ(K.obj, ⊤), (⨆ i, K.obj.nonvanishingLocus (t i)) = ⊤ ∧
      K.obj.freeHomEquiv.symm (fun i ↦ K.obj.sectionsEquivTop.symm (t i)) ≫ e.hom ≫
          E.sheafιUnit ▷ M.obj ≫ (λ_ M.obj).hom =
        M.obj.freeHomEquiv.symm (fun i ↦
          M.obj.sectionsEquivTop.symm (π.pullbackSections L.obj ⊤ (s i))) := by
  let I := L.baseIdeal s
  let π := I.blowupToBase
  let M := (InvertibleSheaf.pullback π).obj L
  let E := I.comap π
  let hE := I.isEffectiveCartier_comap_blowupToBase
  let K := hE.toInvertibleSheaf.tensorProduct M
  let e : K.obj ≅ E.sheaf ⊗ M.obj :=
    tensorProductObjIso _ _ ≪≫ whiskerRightIso (eqToIso hE.toInvertibleSheaf_obj) _
  let s' (i : ι) := π.pullbackSections L.obj ⊤ (s i)
  have he := M.exists_epi_baseIdealLift s'
  dsimp only at he
  rw [L.baseIdeal_pullbackSections π s] at he
  obtain ⟨q, hq, hcomp⟩ := he
  let F : I.blowup.Modules := SheafOfModules.free (R := I.blowup.ringCatSheaf) ι
  let q' : F ⟶ K.obj := q ≫ e.inv
  let t (i : ι) := K.obj.sectionsEquivTop (K.obj.freeHomEquiv q' i)
  have ht : K.obj.freeHomEquiv.symm (fun i ↦ K.obj.sectionsEquivTop.symm (t i)) = q' :=
    (congrArg K.obj.freeHomEquiv.symm
      (funext fun i ↦ K.obj.sectionsEquivTop.symm_apply_apply (K.obj.freeHomEquiv q' i))).trans
        (K.obj.freeHomEquiv.symm_apply_apply q')
  have hEpi : Epi (K.obj.freeHomEquiv.symm (fun i ↦ K.obj.sectionsEquivTop.symm (t i))) :=
    ht.symm ▸ inferInstanceAs (Epi q')
  refine ⟨t, (K.baseIdeal_eq_top_iff t).mp (K.baseIdeal_eq_top_of_epi_sectionEvaluation t hEpi), ?_⟩
  exact (congrArg (fun a : F ⟶ K.obj ↦
    a ≫ e.hom ≫ E.sheafιUnit ▷ M.obj ≫ (λ_ M.obj).hom) ht).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (q ≫ ·) (e.inv_hom_id_assoc _)).trans hcomp))

end TauCeti.AlgebraicGeometry.InvertibleSheaf
