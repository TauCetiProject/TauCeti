/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
import TauCeti.AlgebraicGeometry.Curves.Node.Conductor
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cokernel
import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence.BaseChange
import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence.RankTwo

/-!
# The normalization sequence of a nodal curve

Let `ν` be the normalization of a nodal curve over a field, realized by blowing up
its singular subscheme. If there are finitely many nodes, the quotient of `ν_*𝒪` by `𝒪`
is a sum of residue-field skyscrapers even when the branches do not split. Quasi-compact
curves have finitely many nodes because their singular subschemes are Artinian.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise IV.1.8 (the normalization sequence).
* [Stacks Project, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46) (nodal curves).
* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter IV, §1 (the conductor).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- **The normalization exact sequence.** On a nodal curve over any field with finitely many
nodes, the natural inclusion `𝒪_X ⟶ ν_*𝒪` extends to a short exact sequence ending in the
direct sum of the residue fields of the nodes, indexed by points of the singular subscheme. -/
theorem exists_shortExact_blowupToBase_singularLocus_of_finite
    {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)))
    [hfin : letI := hnodal.syntomic; Finite (X.singularLocus K).subscheme] :
    letI := hnodal.syntomic
    ∃ e : (cokernel (SheafOfModules.unitToPushforwardObjUnit
        (X.singularLocus K).blowupToBase.toRingCatSheafHom) : X.Modules) ≅
        ⨁ fun y : (X.singularLocus K).subscheme ↦
          skyscraperResidueField ((X.singularLocus K).subschemeι y),
      (ShortComplex.mk (SheafOfModules.unitToPushforwardObjUnit
          (X.singularLocus K).blowupToBase.toRingCatSheafHom) (cokernel.π _ ≫ e.hom)
        ((cokernel.condition_assoc _ e.hom).trans zero_comp)).ShortExact := by
  have := hnodal.syntomic
  have := X.etale_singularLocus_subschemeι_comp hnodal
  let I := X.singularLocus K
  let f := I.blowupToBase
  let φ : 𝟙_ X.Modules ⟶ (Modules.pushforward f).obj (𝟙_ _) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : IsLocallyArtinian I.subscheme := X.isLocallyArtinian_singularLocus_subscheme hnodal
  have : IsReduced I.subscheme := (I.subschemeι ≫ X ↘ Spec (.of K)).isReduced_of_smooth
  have : IsFinite f := X.isFinite_blowupToBase_singularLocus hnodal
  have : IsFinite (X.branchSchemeToSingularLocus K) := X.isFinite_branchSchemeToSingularLocus hnodal
  -- The conductor cuts out the singular subscheme, so the adjunction unit recovers the
  -- quotient from its restriction. The pullback square identifies the cover there.
  have : IsIso ((Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app (cokernel φ)) :=
    f.isIso_unit_app_cokernel_unitToPushforwardObjUnit_of_ker_le_conductor I.subschemeι
      (by rw [I.ker_subschemeι, X.conductor_blowupToBase_singularLocus hnodal])
  let a := (X.isPullback_branchScheme K).flip.pullbackCokernelUnitToPushforwardIso
  obtain ⟨b⟩ := Hom.nonempty_pushforward_cokernel_unitToPushforwardObjUnit_iso_biproduct
    (X.branchSchemeToSingularLocus K) (X.finrank_branchSchemeToSingularLocus hnodal) I.subschemeι
    (fun y ↦ I.subschemeι.isIso_residueFieldMap_of_surjectiveOnStalks y)
  -- The source of `b` is the target of `a` by definition: `𝟙_` is the unit sheaf, and `X.Modules`
  -- has the morphisms of `SheafOfModules`. No rewrite applies, as only the presentations differ.
  let e := asIso ((Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app (cokernel φ)) ≪≫
    (Modules.pushforward I.subschemeι).mapIso a ≪≫ b
  have : IsModification f := X.isModification_blowupToBase_singularLocus hnodal
  have : IsReduced X := hnodal.isReduced
  have : IsSchemeTheoreticallyDominant f := .of_isDominant _
  have : Mono φ := f.mono_unitToPushforwardObjUnit
  refine ⟨e, ShortComplex.shortExact_of_iso ?_ (TauCeti.cokernelSequence_shortExact φ)⟩
  -- By the same identifications the first map of the sequence in the statement is `φ`.
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    ((Category.id_comp φ).trans (Category.comp_id φ).symm) (Category.id_comp _)

/-- On a quasi-compact nodal curve over a field, the normalization sequence ends in
the sum of the residue fields of all nodes. -/
theorem exists_shortExact_blowupToBase_singularLocus
    {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [CompactSpace X]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    letI := X.isArtinianScheme_singularLocus_subscheme hnodal
    ∃ e : (cokernel (SheafOfModules.unitToPushforwardObjUnit
        (X.singularLocus K).blowupToBase.toRingCatSheafHom) : X.Modules) ≅
        ⨁ fun y : (X.singularLocus K).subscheme ↦
          skyscraperResidueField ((X.singularLocus K).subschemeι y),
      (ShortComplex.mk (SheafOfModules.unitToPushforwardObjUnit
          (X.singularLocus K).blowupToBase.toRingCatSheafHom) (cokernel.π _ ≫ e.hom)
        ((cokernel.condition_assoc _ e.hom).trans zero_comp)).ShortExact := by
  have := X.isArtinianScheme_singularLocus_subscheme hnodal
  exact X.exists_shortExact_blowupToBase_singularLocus_of_finite hnodal

end AlgebraicGeometry.Scheme
