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
# Uniqueness of normal modifications

Two integral modifications with normal sources are uniquely isomorphic over the base
when the inverse images of their isomorphism loci have quasi-compact inclusions.
This holds in particular for locally noetherian sources, even when disconnected.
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
