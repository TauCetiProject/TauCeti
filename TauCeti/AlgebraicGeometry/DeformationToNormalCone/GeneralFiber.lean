/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DeformationToNormalCone.Basic
import TauCeti.AlgebraicGeometry.DeformationToNormalCone.Lift
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant.BasicOpen
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# The general fibre of the deformation space of a closed subscheme

Let `I` be an ideal sheaf on `Y` with deformation space `M`. Away from the zero section, the
morphism from `M` to the affine line over `Y` is an isomorphism: the part of `M` where the parameter
is invertible is `Y` times the punctured affine line. In particular the fibre of `M` over every
invertible value of the parameter is `Y`.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.isIso_snd_deformationSpaceToAffineLine_homOfVector`:
  for every morphism `q : T ⟶ Y` and every invertible function `s` on `T`, the fibre product of `M`
  and `T` over the affine line over `Y` is `T`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isIso_deformationSpaceToAffineLine_morphismRestrict`:
  the morphism to the affine line over `Y` is an isomorphism over the punctured line.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {Y T : Scheme.{u}} (I : Y.IdealSheafData)

/-- **The general fibre of the deformation space.** Let `q : T ⟶ Y` be a morphism and `s` an
invertible function on `T`. The base change of the deformation space along the morphism from `T` to
the affine line over `Y` given by `q` and `s` is `T`. -/
theorem isIso_snd_deformationSpaceToAffineLine_homOfVector (q : T ⟶ Y) {s : Γ(T, ⊤)}
    (hs : IsUnit s) :
    IsIso (pullback.snd I.deformationSpaceToAffineLine (AffineSpace.homOfVector q fun _ ↦ s)) := by
  have := isSchemeTheoreticallyDominant_ι_basicOpen_of_isUnit hs
  let l := I.deformationSpaceLift q s
    (by rw [Ideal.span_singleton_eq_top.mpr hs, ofIdealTop_top]; exact le_top)
  have hl : l ≫ I.deformationSpaceToAffineLine = 𝟙 T ≫ AffineSpace.homOfVector q fun _ ↦ s := by
    rw [Category.id_comp]
    exact I.deformationSpaceLift_toAffineLine _ _ _
  refine ⟨pullback.lift l (𝟙 T) hl, ?_, pullback.lift_snd _ _ _⟩
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    have hu : IsUnit ((pullback.snd I.deformationSpaceToAffineLine
        (AffineSpace.homOfVector q fun _ ↦ s) ≫ l).appTop I.deformationSpaceParameter) := by
      rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
      refine IsUnit.map _ ?_
      rwa [deformationSpaceLift_appTop_parameter]
    have := isSchemeTheoreticallyDominant_ι_basicOpen_of_isUnit hu
    refine I.deformationSpace_hom_ext ?_
    rw [Category.assoc, hl, Category.id_comp, pullback.condition]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

/-- **The deformation space over the punctured affine line.** The morphism from the deformation
space to the affine line over `Y` is an isomorphism over the open where the coordinate is
invertible. -/
theorem isIso_deformationSpaceToAffineLine_morphismRestrict :
    IsIso (I.deformationSpaceToAffineLine ∣_
      (𝔸(ULift.{u} Unit; Y)).basicOpen (AffineSpace.coord Y (ULift.up ()))) := by
  let c := AffineSpace.coord Y (ULift.up.{u} ())
  let U := (𝔸(ULift.{u} Unit; Y)).basicOpen c
  -- The inclusion of the punctured line is given by the projection to `Y` and the coordinate.
  have hU : AffineSpace.homOfVector (U.ι ≫ 𝔸(ULift.{u} Unit; Y) ↘ Y) (fun _ ↦ U.ι.appTop c) =
      U.ι := by
    refine AffineSpace.hom_ext ?_ fun i ↦ ?_
    · rw [AffineSpace.homOfVector_over]
    · rw [AffineSpace.homOfVector_appTop_coord]
  have h := I.isIso_snd_deformationSpaceToAffineLine_homOfVector
    (U.ι ≫ 𝔸(ULift.{u} Unit; Y) ↘ Y) (isUnit_basicOpen_ι_appTop c)
  rw [hU] at h
  rw [← (isPullback_morphismRestrict I.deformationSpaceToAffineLine U).flip.isoPullback_hom_snd]
  infer_instance

end

end AlgebraicGeometry.Scheme.IdealSheafData
