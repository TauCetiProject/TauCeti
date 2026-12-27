/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-!
# Lifts through integral morphisms and uniqueness of normal modifications

A morphism from a normal scheme lifts uniquely through an integral morphism if
the inverse image of the isomorphism locus is dense and quasi-compact over the source.
In particular, two finite modifications with normal locally noetherian sources
are uniquely isomorphic over the base, even for disconnected normalizations.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

/-- If the inverse image of the isomorphism locus of an integral morphism is dense
and quasi-compact over the source, normality outside this open suffices for unique lifting. -/
theorem AlgebraicGeometry.Scheme.Hom.existsUnique_lift_of_dense_preimage_isoLocus
    (q : Y ⟶ S) [IsIntegralHom q] (f : X ⟶ S)
    [QuasiCompact (f ⁻¹ᵁ q.isoLocus).ι] (hd : Dense (f ⁻¹ᵁ q.isoLocus : Set X))
    (hX : ∀ x ∉ (f ⁻¹ᵁ q.isoLocus : Set X), IsDomain (X.presheaf.stalk x) ∧
      IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃! a : X ⟶ Y, a ≫ q = f := by
  let U := f ⁻¹ᵁ q.isoLocus
  have := Opens.isDominant_ι hd
  have hr : Set.range (U.ι ≫ f) ⊆ q.isoLocus := Set.range_subset_iff.mpr fun x ↦ x.property
  obtain ⟨a, ha, hu⟩ := U.ι.existsUnique_extension_of_isOpenImmersion
    (by simpa only [Scheme.Opens.range_ι, U] using hX) f q
    (q.liftOfRangeSubsetIsoLocus _ hr) (q.liftOfRangeSubsetIsoLocus_comp _ hr)
  exact ⟨a, ha.1, fun b hb ↦ hu b ⟨hb,
    q.eq_liftOfRangeSubsetIsoLocus hr _ (by rw [Category.assoc, hb])⟩⟩

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.IsModification

/-- A modification with normal source lifts uniquely through an integral modification
if the inclusion of the inverse image of the isomorphism locus is quasi-compact. -/
theorem existsUnique_lift_of_isNormalScheme_of_isModification [IsNormalScheme X]
    (f : X ⟶ S) (q : Y ⟶ S) [IsModification f] [IsModification q] [IsIntegralHom q]
    [QuasiCompact (f ⁻¹ᵁ q.isoLocus).ι] :
    ∃! a : X ⟶ Y, a ≫ q = f :=
  q.existsUnique_lift_of_dense_preimage_isoLocus f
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
    f.existsUnique_lift_of_isNormalScheme_of_isModification q
  obtain ⟨b, hb, -⟩ :=
    q.existsUnique_lift_of_isNormalScheme_of_isModification f
  have hab : a ≫ b = 𝟙 X :=
    f.ext_of_dense_preimage_isoLocus (by rw [Category.assoc, hb, ha, Category.id_comp])
      (by rw [Category.assoc, hb, ha]; exact (witness_isoLocus f).dense_preimage)
  have hba : b ≫ a = 𝟙 Y :=
    q.ext_of_dense_preimage_isoLocus (by rw [Category.assoc, ha, hb, Category.id_comp])
      (by rw [Category.assoc, ha, hb]; exact (witness_isoLocus q).dense_preimage)
  exact ⟨⟨a, b, hab, hba⟩, ha, fun e he ↦ Iso.ext (hu e.hom he)⟩

end AlgebraicGeometry.Scheme.Hom
