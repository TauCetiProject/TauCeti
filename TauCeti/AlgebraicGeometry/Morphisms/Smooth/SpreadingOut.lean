/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Generic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber

/-!
# Spreading out smoothness from the generic fibre

Let `f : X ⟶ S` be quasi-compact with `S` irreducible. An open subset of `X` that contains the
generic fibre contains the preimage of a dense open subset of `S`: its complement is closed, and by
quasi-compactness every point in the closure of the image of a closed subset is a specialization of
a point of that image, so the generic point of `S` is not in this closure.

If `S` is integral and `f` is locally of finite presentation with smooth generic fibre, then `f` is
smooth over a dense open subset of `S`. By generic flatness we may assume that `f` is flat, and then
`f` is smooth at every point of its generic fibre.

The file `TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.GenericFiber` treats closed maps whose
smooth locus contains the generic fibre. Here `f` need not be closed.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_dense_preimage_le_of_preimage_genericPoint_subset`: an open
  neighbourhood of the generic fibre contains the preimage of a dense open.
* `AlgebraicGeometry.Scheme.Hom.exists_dense_smooth_restrict_of_smooth_fiber_genericPoint`: a
  morphism with smooth generic fibre is smooth over a dense open.

## References

* A. Grothendieck, *EGA IV₃*, Proposition 9.9.4 and Corollary 9.9.5.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]

/-- **An open neighbourhood of the generic fibre contains the fibres over a dense open.** Let `f` be
quasi-compact with irreducible target `S`. If an open `W` contains the fibre over the generic point
of `S`, then it contains the preimage of a dense open subset of `S`. -/
theorem exists_dense_preimage_le_of_preimage_genericPoint_subset [IrreducibleSpace S]
    {W : X.Opens} (hW : f ⁻¹' {genericPoint S} ⊆ W) :
    ∃ U : S.Opens, Dense (U : Set S) ∧ f ⁻¹ᵁ U ≤ W := by
  let Z : Closeds X := W.compl
  let i := (IdealSheafData.vanishingIdeal Z).subschemeι
  have hi : Set.range i = (W : Set X)ᶜ := by
    rw [IdealSheafData.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hη : genericPoint S ∉ closure (Set.range (i ≫ f)) := fun h ↦ by
    obtain ⟨z, hz⟩ := (i ≫ f).exists_specializes_of_mem_closure_range h
    have hz' : i z ∈ (W : Set X)ᶜ := hi.subset ⟨z, rfl⟩
    exact hz' (hW (hz.antisymm (genericPoint_specializes _)).eq)
  refine ⟨⟨(closure (Set.range (i ≫ f)))ᶜ, isClosed_closure.isOpen_compl⟩,
    isClosed_closure.isOpen_compl.dense ⟨_, hη⟩, fun x hx ↦ ?_⟩
  by_contra hxW
  obtain ⟨z, rfl⟩ := hi.symm.subset hxW
  exact hx (subset_closure ⟨z, rfl⟩)

/-- **Smoothness spreads out from the generic fibre.** Let `f` be quasi-compact and locally of
finite presentation with integral target `S`. If the generic fibre of `f` is smooth, then `f` is
smooth over a dense open subset of `S`. -/
theorem exists_dense_smooth_restrict_of_smooth_fiber_genericPoint [IsIntegral S]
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
