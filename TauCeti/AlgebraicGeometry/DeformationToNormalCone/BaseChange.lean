/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.DeformationToNormalCone.Basic
import TauCeti.AlgebraicGeometry.DeformationToNormalCone.Lift
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant.BasicOpen

/-!
# Base change of the deformation space of a closed subscheme

Let `I` be an ideal sheaf on `Y`, let `g : Y' ⟶ Y` be a morphism and let `I'` be the pullback of `I`
to `Y'`, that is, the ideal sheaf of the inverse image of the closed subscheme of `I`. The universal
property of the deformation space of `I` gives a morphism `M(I') ⟶ M(I)` over `g` which is the
identity on the parameter. This file shows that the square with the projections to `Y'` and `Y` is
cartesian when `g` is flat. More precisely it is cartesian if the parameter remains a
nonzerodivisor on `M(I) ×_Y Y'`, as in the case of a flat morphism.

For a general morphism `g` the fibre product `M(I) ×_Y Y'` can have functions killed by a power of
the parameter, and then it differs from `M(I')`: the powers of an ideal do not commute with base
change.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.deformationSpaceMap`: the morphism `M(I') ⟶ M(I)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_deformationSpaceMap_of_flat`: flat base
  change of the deformation space.
* `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_deformationSpaceMap_toAffineLine_of_flat`:
  the same over the affine lines.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (g : Y' ⟶ Y)

private lemma comap_toBase_comp_le :
    I.comap ((I.comap g).deformationSpaceToBase ≫ g) ≤
      ofIdealTop (Ideal.span {(I.comap g).deformationSpaceParameter}) := by
  rw [comap_comp]
  exact (I.comap g).comap_deformationSpaceToBase_le

/-- For a morphism `g : Y' ⟶ Y`, the morphism over `g` from the deformation space of the pullback of
`I` to that of `I` which is compatible with the parameters. -/
def deformationSpaceMap : (I.comap g).deformationSpace ⟶ I.deformationSpace :=
  I.deformationSpaceLift ((I.comap g).deformationSpaceToBase ≫ g)
    (I.comap g).deformationSpaceParameter (I.comap_toBase_comp_le g)

/-- The morphism `deformationSpaceMap I g` lies over `g`. -/
@[reassoc (attr := simp)]
lemma deformationSpaceMap_toBase :
    I.deformationSpaceMap g ≫ I.deformationSpaceToBase =
      (I.comap g).deformationSpaceToBase ≫ g :=
  I.deformationSpaceLift_toBase _ _ _

/-- The morphism `deformationSpaceMap I g` pulls the parameter back to the parameter. -/
@[simp]
lemma deformationSpaceMap_appTop_parameter :
    (I.deformationSpaceMap g).appTop I.deformationSpaceParameter =
      (I.comap g).deformationSpaceParameter :=
  I.deformationSpaceLift_appTop_parameter _ _ _

/-- The morphism `deformationSpaceMap I g` is compatible with the morphisms to the affine lines. -/
@[reassoc (attr := simp)]
lemma deformationSpaceMap_toAffineLine :
    I.deformationSpaceMap g ≫ I.deformationSpaceToAffineLine =
      (I.comap g).deformationSpaceToAffineLine ≫ AffineSpace.map (ULift.{u} Unit) g := by
  refine AffineSpace.hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, Category.assoc, deformationSpaceToAffineLine_over, AffineSpace.map_over,
      deformationSpaceToAffineLine_over_assoc, deformationSpaceMap_toBase]
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, AffineSpace.map_appTop_coord,
      deformationSpaceToAffineLine_appTop_coord, deformationSpaceToAffineLine_appTop_coord,
      deformationSpaceMap_appTop_parameter]

/-- **Base change of the deformation space.** If the parameter is a nonzerodivisor on `M(I) ×_Y Y'`,
then this fibre product is the deformation space of the pullback of `I` to `Y'`. -/
theorem isPullback_deformationSpaceMap [IsSchemeTheoreticallyDominant
      ((pullback I.deformationSpaceToBase g).basicOpen
        ((pullback.fst I.deformationSpaceToBase g).appTop I.deformationSpaceParameter)).ι] :
    IsPullback (I.deformationSpaceMap g) (I.comap g).deformationSpaceToBase
      I.deformationSpaceToBase g := by
  let s := (pullback.fst I.deformationSpaceToBase g).appTop I.deformationSpaceParameter
  have h : (I.comap g).comap (pullback.snd I.deformationSpaceToBase g) ≤
      ofIdealTop (Ideal.span {s}) := by
    rw [← comap_comp, ← pullback.condition]
    exact I.comap_comp_deformationSpaceToBase_le _
  let l := (I.comap g).deformationSpaceLift (pullback.snd I.deformationSpaceToBase g) s h
  let c := pullback.lift _ _ (I.deformationSpaceMap_toBase g)
  have hl₁ : l ≫ (I.comap g).deformationSpaceToBase = pullback.snd _ _ :=
    deformationSpaceLift_toBase _ _ _ _
  have hl₂ : l.appTop (I.comap g).deformationSpaceParameter = s :=
    deformationSpaceLift_appTop_parameter _ _ _ _
  have hlc : l ≫ c = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine (I.deformationSpace_hom_ext_of_parameter ?_ ?_).symm
      · rw [Category.assoc, deformationSpaceMap_toBase, reassoc_of% hl₁, pullback.condition]
      · rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
          deformationSpaceMap_appTop_parameter, hl₂]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, hl₁]
  have hcl : 𝟙 _ = c ≫ l := by
    have : IsSchemeTheoreticallyDominant ((I.comap g).deformationSpace.basicOpen
        ((𝟙 (I.comap g).deformationSpace : _ ⟶ _).appTop
          (I.comap g).deformationSpaceParameter)).ι := by
      rw [Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
      infer_instance
    refine (I.comap g).deformationSpace_hom_ext_of_parameter ?_ ?_
    · rw [Category.assoc, hl₁, pullback.lift_snd, Category.id_comp]
    · rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hl₂, ← ConcreteCategory.comp_apply,
        ← Scheme.Hom.comp_appTop, pullback.lift_fst, deformationSpaceMap_appTop_parameter,
        Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
  exact .of_iso_pullback ⟨I.deformationSpaceMap_toBase g⟩ ⟨c, l, hcl.symm, hlc⟩
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- **Flat base change of the deformation space.** For a flat morphism `g : Y' ⟶ Y`, the deformation
space of the pullback of `I` to `Y'` is the base change of the deformation space of `I`. -/
theorem isPullback_deformationSpaceMap_of_flat [Flat g] :
    IsPullback (I.deformationSpaceMap g) (I.comap g).deformationSpaceToBase
      I.deformationSpaceToBase g :=
  have := isSchemeTheoreticallyDominant_ι_basicOpen_of_flat
    (pullback.fst I.deformationSpaceToBase g) I.deformationSpaceParameter
  I.isPullback_deformationSpaceMap g

/-- For a flat morphism `g : Y' ⟶ Y`, the morphism from the deformation space of the pullback of `I`
to the affine line over `Y'` is the base change of that from the deformation space of `I` to the
affine line over `Y`. -/
theorem isPullback_deformationSpaceMap_toAffineLine_of_flat [Flat g] :
    IsPullback (I.deformationSpaceMap g) (I.comap g).deformationSpaceToAffineLine
      I.deformationSpaceToAffineLine (AffineSpace.map (ULift.{u} Unit) g) := by
  refine .of_bot ?_ (I.deformationSpaceMap_toAffineLine g)
    (AffineSpace.isPullback_map (n := ULift.{u} Unit) g)
  simpa using I.isPullback_deformationSpaceMap_of_flat g

end

end AlgebraicGeometry.Scheme.IdealSheafData
