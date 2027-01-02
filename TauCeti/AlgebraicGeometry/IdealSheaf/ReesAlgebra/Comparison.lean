/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Spectrum

/-!
# Comparison of Rees schemes for nested ideals

An inclusion of ideal sheaves induces a degree-preserving map of Rees algebras and a
contravariant affine morphism of their relative spectra. Taking the larger ideal to be the unit
ideal gives the comparison from the affine line over the base used to construct the Rees module
sheaf.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)

/-- The map from the affine Rees scheme of the larger ideal to that of the smaller ideal. -/
def reesSpecMapOfLE : J.reesSpec ⟶ I.reesSpec :=
  eqToHom J.reesSpec_def ≫ CommMon.relativeSpecMap
    (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map (reesAlgebraHomOfLE h)).hom ≫
      eqToHom I.reesSpec_def.symm

/-- The comparison of affine Rees schemes is induced by the map of their total Rees algebras. -/
theorem reesSpecMapOfLE_def :
    reesSpecMapOfLE h = eqToHom J.reesSpec_def ≫
      CommMon.relativeSpecMap
        (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map (reesAlgebraHomOfLE h)).hom ≫
        eqToHom I.reesSpec_def.symm :=
  (rfl)

/-- The comparison of an affine Rees scheme with itself is the identity. -/
@[simp]
theorem reesSpecMapOfLE_refl : reesSpecMapOfLE (le_rfl : I ≤ I) = 𝟙 _ := by
  rw [reesSpecMapOfLE_def, reesAlgebraHomOfLE_refl,
    GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map_id]
  simp

/-- Affine Rees scheme comparisons compose in the reverse direction of the ideal inclusions. -/
@[simp, reassoc (attr := simp)]
theorem reesSpecMapOfLE_comp {K : X.IdealSheafData} (h' : J ≤ K) :
    reesSpecMapOfLE h' ≫ reesSpecMapOfLE h = reesSpecMapOfLE (h.trans h') := by
  rw [reesSpecMapOfLE_def (h.trans h'), ← reesAlgebraHomOfLE_comp h h']
  simp only [reesSpecMapOfLE_def, Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
    CommMon.relativeSpecMap_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- The comparison of affine Rees schemes lies over the base scheme. -/
@[reassoc (attr := simp)]
theorem reesSpecMapOfLE_toBase :
    reesSpecMapOfLE h ≫ I.reesSpecToBase = J.reesSpecToBase := by
  rw [reesSpecMapOfLE_def, I.reesSpecToBase_def, J.reesSpecToBase_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    CommMon.relativeSpecMap_relativeSpecToBase]

/-- The comparison of affine Rees schemes for nested ideals is affine. -/
instance isAffineHom_reesSpecMapOfLE : IsAffineHom (reesSpecMapOfLE h) := by
  have : IsAffineHom (reesSpecMapOfLE h ≫ I.reesSpecToBase) := by
    rw [reesSpecMapOfLE_toBase]
    infer_instance
  exact IsAffineHom.of_comp _ I.reesSpecToBase

local notation "total" => GradedQuasicoherentAlgebra.toQuasicoherentAlgebra

/-- Under the function algebra identifications, comparison pulls functions back by
the inclusion of total Rees algebras. -/
@[reassoc]
theorem reesSpecPushforwardIso_hom_naturality :
    I.reesSpecPushforwardIso.hom ≫
      Hom.pushforwardStructureAlgebraMap (reesSpecMapOfLE h) (reesSpecMapOfLE_toBase h) =
    ((total).map (reesAlgebraHomOfLE h)).hom ≫ J.reesSpecPushforwardIso.hom := by
  let f := ((total).map (reesAlgebraHomOfLE h)).hom
  have he : reesSpecMapOfLE h ≫ eqToHom I.reesSpec_def =
      eqToHom J.reesSpec_def ≫ CommMon.relativeSpecMap f := by
    simp [reesSpecMapOfLE_def, f]
  rw [reesSpecPushforwardIso_hom, reesSpecPushforwardIso_hom, Category.assoc,
    Iso.inv_comp_eq, ← CommMon.relativeSpecPushforwardIso_hom_naturality_assoc]
  simp only [Iso.hom_inv_id_assoc, ← Hom.pushforwardStructureAlgebraMap_comp]
  congr 1

end

end AlgebraicGeometry.Scheme.IdealSheafData
