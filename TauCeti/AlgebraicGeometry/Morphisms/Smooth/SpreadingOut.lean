/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Generic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber

/-!
# Spreading out smoothness from the generic fibre

If `S` is integral and `f : X ⟶ S` is quasi-compact and locally of finite presentation with smooth
generic fibre, then `f` is smooth over a dense open subset of `S`. By generic flatness we may
assume that `f` is flat, and then `f` is smooth at every point of its generic fibre; the result
then follows from
`AlgebraicGeometry.Scheme.Hom.exists_dense_preimage_le_of_preimage_genericPoint_subset`.

The file `TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.GenericFiber` treats closed maps whose
smooth locus contains the generic fibre. Here `f` need not be closed.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_dense_smooth_restrict_of_smooth_fiberToSpecResidueField_genericPoint`:
  a morphism with smooth generic fibre is smooth over a dense open.

## References

* A. Grothendieck, *EGA IV₃*, Proposition 9.9.4 and Corollary 9.9.5.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]

/-- **Smoothness spreads out from the generic fibre.** Let `f` be quasi-compact and locally of
finite presentation with integral target `S`. If the generic fibre of `f` is smooth, then `f` is
smooth over a dense open subset of `S`. -/
theorem exists_dense_smooth_restrict_of_smooth_fiberToSpecResidueField_genericPoint [IsIntegral S]
    [LocallyOfFinitePresentation f]
    (h : Smooth (f.fiberToSpecResidueField (genericPoint S))) :
    ∃ U : S.Opens, Dense (U : Set S) ∧ Smooth (f ∣_ U) := by
  obtain ⟨U, hU, hflat⟩ := f.exists_dense_open_flat_of_isIntegral
  have : Nonempty U := hU.nonempty.to_subtype
  have hη : U.ι (genericPoint U) = genericPoint S := U.ι.genericPoint_eq_of_isDominant
  -- The generic fibre of the flat morphism `f ∣_ U` is that of `f`.
  have h' : Smooth ((f ∣_ U).fiberToSpecResidueField (genericPoint U)) :=
    MorphismProperty.of_isPullback (isPullback_fiberToSpecResidueField_of_isPullback
      (isPullback_morphismRestrict f U).flip (genericPoint U)) (hη ▸ h)
  obtain ⟨V, hV, hVs⟩ := (f ∣_ U).exists_dense_preimage_le_of_preimage_genericPoint_subset
    ((f ∣_ U).smooth_fiberToSpecResidueField_iff.mp h')
  refine ⟨U.ι ''ᵁ V, ?_, ?_⟩
  · exact (U.ι ''ᵁ V).isOpen.dense (hV.nonempty.image U.ι)
  · have : MorphismProperty.RespectsIso @Smooth :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.arrow_mk_iso_iff @Smooth (morphismRestrictRestrict f U V)).mp
      (((f ∣_ U).smooth_restrict_iff_preimage_le_smoothLocus V).mpr hVs)

end AlgebraicGeometry.Scheme.Hom
