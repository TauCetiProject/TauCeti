/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.Topology.Maps.SpecializingMap

/-!
# Smoothness along the generic fibre and over a dense open

For a specializing morphism locally of finite presentation over an irreducible base,
the generic fibre is smooth if the non-smooth points above one non-generic point
have no strict non-smooth generizations in the source.

If the morphism is a closed map and its smooth locus contains the generic fibre,
it is smooth over a dense open of the base. If the base is also Noetherian of
dimension at most one, only finitely many fibres can be non-smooth.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f]

variable [IrreducibleSpace S] {s : S}

/-- For a specializing morphism, the generic fibre is smooth if non-smooth points
over one non-generic point have no strict non-smooth generizations. -/
theorem smooth_fiberToSpecResidueField_genericPoint_of_strict_generalizations_mem
    (hsp : SpecializingMap f)
    (hs : s ≠ genericPoint S)
    (h : ∀ y : X, f y = s → y ∉ f.smoothLocus →
      ∀ x : X, x ⤳ y → x ≠ y → x ∈ f.smoothLocus) :
    Smooth (f.fiberToSpecResidueField (genericPoint S)) := by
  exact f.smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus
    (hsp.preimage_genericPoint_subset_of_strict_generalizations_mem
      f.smoothLocus.isOpen.stableUnderGeneralization hs h)

/-- A closed map over an irreducible Noetherian curve smooth over the generic point
has only finitely many non-smooth fibres. -/
theorem finite_setOf_not_smooth_fiberToSpecResidueField_of_preimage_genericPoint_subset_smoothLocus
    [NoetherianSpace S] (hcl : IsClosedMap f) (hd : topologicalKrullDim S ≤ 1)
    (hg : f ⁻¹' {genericPoint S} ⊆ f.smoothLocus) :
    {t : S | ¬ Smooth (f.fiberToSpecResidueField t)}.Finite := by
  refine (f.finite_image_compl_of_preimage_genericPoint_subset hcl hd
    (U := f.smoothLocus) hg).subset fun t ht ↦ ?_
  obtain ⟨x, hxt, hx⟩ := Set.not_subset.mp
    (mt (f.smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus (s := t)) ht)
  exact ⟨x, hx, hxt⟩

/-- A closed map over an irreducible base smooth over the generic point is smooth
over a dense open. -/
theorem exists_dense_smooth_restrict_of_preimage_genericPoint_subset_smoothLocus
    (hcl : IsClosedMap f) (hg : f ⁻¹' {genericPoint S} ⊆ f.smoothLocus) :
    ∃ U : S.Opens, Dense (U : Set S) ∧ Smooth (f ∣_ U) := by
  have ho := isClosedMap_iff_kernImage.mp hcl f.smoothLocus.isOpen
  have hd := ho.dense ⟨genericPoint S, fun _ hx ↦ hg hx⟩
  exact ⟨⟨_, ho⟩, hd, (f.smooth_restrict_iff_preimage_le_smoothLocus _).mpr
    (Set.preimage_kernImage.l_u_le _)⟩

end AlgebraicGeometry.Scheme.Hom
