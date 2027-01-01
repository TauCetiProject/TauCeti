/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.UniversalProperty
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Uniqueness of normal modifications

Two integral modifications with normal sources are uniquely isomorphic over the base
when the inverse images of their isomorphism loci have quasi-compact inclusions.
This holds in particular for locally noetherian sources, even when disconnected.

An integral modification `q : X ⟶ Y` with normal source is the normalization of `Y`: if `Y` is
locally Noetherian, the lift of `q` to the normalization of `Y` in its generic residue fields is an
isomorphism. Neither finiteness of the normalization nor reducedness of `Y` is assumed. If the
target is normal instead, `q` itself is an isomorphism, as soon as its source is reduced and the
inclusion of its iso locus is quasi-compact, for instance if `Y` is locally Noetherian.

## Main results

* `AlgebraicGeometry.Scheme.Hom.existsUnique_iso_of_isNormalScheme_of_isModification`: uniqueness
  of integral modifications with normal source.
* `TauCeti.AlgebraicGeometry.IsModification.isIso_of_isIntegralHom`: an integral modification with
  reduced source and normal target is an isomorphism, if the inclusion of its iso locus is
  quasi-compact.
* `TauCeti.AlgebraicGeometry.IsModification.isIso_normalizationLift`: an integral modification with
  normal source is the normalization of its target.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.IsModification

/-- A modification with normal source lifts uniquely through an integral modification
if the inclusion of the inverse image of the isomorphism locus is quasi-compact. -/
theorem existsUnique_comp_eq_of_isNormalScheme_of_isModification [IsNormalScheme X]
    (f : X ⟶ S) (q : Y ⟶ S) [IsModification f] [IsModification q] [IsIntegralHom q]
    [QuasiCompact (f ⁻¹ᵁ q.isoLocus).ι] :
    ∃! a : X ⟶ Y, a ≫ q = f :=
  q.existsUnique_comp_eq_of_dense_preimage_isoLocus f
    (IsModification.dense_preimage inferInstance (dense_isoLocus q))
    (fun _ _ ↦ ⟨inferInstance, inferInstance⟩)

/-- Integral modifications with normal sources are uniquely isomorphic over their common
base. The quasi-compactness conditions hold automatically for locally noetherian sources. -/
theorem existsUnique_iso_of_isNormalScheme_of_isModification [IsNormalScheme X] [IsNormalScheme Y]
    (f : X ⟶ S) (q : Y ⟶ S) [IsModification f] [IsIntegralHom f]
    [IsModification q] [IsIntegralHom q]
    [QuasiCompact (f ⁻¹ᵁ q.isoLocus).ι] [QuasiCompact (q ⁻¹ᵁ f.isoLocus).ι] :
    ∃! a : X ≅ Y, a.hom ≫ q = f := by
  obtain ⟨a, ha, hu⟩ :=
    f.existsUnique_comp_eq_of_isNormalScheme_of_isModification q
  obtain ⟨b, hb, -⟩ :=
    q.existsUnique_comp_eq_of_isNormalScheme_of_isModification f
  have hab : a ≫ b = 𝟙 X :=
    f.ext_of_dense_preimage_isoLocus (by rw [Category.assoc, hb, ha, Category.id_comp])
      (by rw [Category.assoc, hb, ha]; exact (witness_isoLocus f).dense_preimage)
  have hba : b ≫ a = 𝟙 Y :=
    q.ext_of_dense_preimage_isoLocus (by rw [Category.assoc, ha, hb, Category.id_comp])
      (by rw [Category.assoc, ha, hb]; exact (witness_isoLocus q).dense_preimage)
  exact ⟨⟨a, b, hab, hba⟩, ha, fun e he ↦ Iso.ext (hu e.hom he)⟩

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.IsModification

/-- **An integral modification of a normal scheme is an isomorphism.** Let `q : X ⟶ Y` be an
integral modification with reduced source and normal target, whose iso locus has quasi-compact
inclusion into `Y`; the last condition is automatic if `Y` is locally Noetherian. Then `q` is an
isomorphism. The target may be disconnected; for integral `Y` and finite `q` see
`TauCeti.AlgebraicGeometry.IsModification.isIso_of_isFinite`. -/
theorem isIso_of_isIntegralHom [IsReduced X] [IsNormalScheme Y] (q : X ⟶ Y) [IsModification q]
    [IsIntegralHom q] [QuasiCompact q.isoLocus.ι] : IsIso q := by
  have : QuasiCompact ((𝟙 Y) ⁻¹ᵁ q.isoLocus).ι := by rwa [Scheme.Hom.id_preimage]
  -- the identity of `Y` lifts to a section `s` of `q`
  obtain ⟨s, hs, -⟩ := Scheme.Hom.existsUnique_comp_eq_of_isNormalScheme_of_isModification (𝟙 Y) q
  refine ⟨s, q.ext_of_dense_preimage_isoLocus (by simp [hs]) ?_, hs⟩
  simpa [hs] using dense_preimage inferInstance (dense_isoLocus q)

/-- **An integral modification with normal source is the normalization of its target.** For an
integral modification `q : X ⟶ Y` of a locally Noetherian scheme with `X` normal, the lift of `q`
to the normalization of `Y` in its generic residue fields is an isomorphism. -/
instance isIso_normalizationLift [IsNormalScheme X] [QuasiCompact X.fromGenericPointScheme]
    [IsLocallyNoetherian Y] (q : X ⟶ Y) [IsModification q] [IsIntegralHom q]
    (hq : q.IsMaximallyDominating) : IsIso hq.normalizationLift := by
  let ν := Y.fromGenericPointScheme.fromNormalization
  have hν : ν.IsMaximallyDominating :=
    Y.isMaximallyDominating_fromNormalization_fromGenericPointScheme
  -- the component-generic points of the normalization lie over the iso locus of `q`
  have hd : Dense (ν ⁻¹ᵁ q.isoLocus : Set Y.fromGenericPointScheme.normalization) :=
    (dense_iff_closure_eq.mpr genericPoints.closure).mono fun _ hx ↦
      q.isoLocus.genericPoints_subset_of_dense (dense_isoLocus q)
        ((Scheme.Hom.isMaximallyDominating_iff ν).mp hν _ hx)
  have : QuasiCompact (ν ⁻¹ᵁ q.isoLocus).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict ν q.isoLocus) inferInstance
  -- so the normalization morphism lifts through `q`
  obtain ⟨b, hb, -⟩ := q.existsUnique_comp_eq_of_dense_preimage_isoLocus ν hd
    fun _ _ ↦ ⟨inferInstance, inferInstance⟩
  refine ⟨b, q.ext_of_dense_preimage_isoLocus (by simp [hb, ν]) ?_,
    (hν.eq_normalizationLift (by simp [hb, ν])).trans hν.normalizationLift_self⟩
  simpa [hb, ν] using dense_preimage inferInstance (dense_isoLocus q)

end TauCeti.AlgebraicGeometry.IsModification
