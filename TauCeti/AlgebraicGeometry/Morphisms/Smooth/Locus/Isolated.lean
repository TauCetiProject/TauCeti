/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.Topology.SpecializingMap

/-!
# Smooth generic fibres from isolated non-smooth points

For a specializing morphism, a non-smooth point above a generization of `s` specializes
to a non-smooth point over `s`. Thus if the latter points have no strict non-smooth
generizations in the source, the morphism is smooth over every strict generization
of `s`. This applies in any characteristic, even when the fibre over `s` is nodal.
Isolation inside that fibre alone would allow a curve of non-smooth points dominating
the base.

For an irreducible base and a non-generic chosen point, a closed map satisfying
this criterion is smooth over a dense open. If the base is an irreducible
Noetherian curve the exceptional set is finite. Flatness is unnecessary since the
argument only passes from smoothness of the morphism to smoothness of a fibre.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f]

variable [IrreducibleSpace S] {s : S}

/-- For a specializing morphism, the generic fibre is smooth if non-smooth points
over one non-generic point have no strict non-smooth generizations. -/
theorem smooth_fiberToSpecResidueField_genericPoint_of_isolated (hsp : SpecializingMap f)
    (hs : s ≠ genericPoint S)
    (h : ∀ y : X, f y = s → y ∉ f.smoothLocus →
      ∀ x : X, x ⤳ y → x ≠ y → x ∈ f.smoothLocus) :
    Smooth (f.fiberToSpecResidueField (genericPoint S)) := by
  exact f.smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus
    (hsp.preimage_genericPoint_subset_of_isolated
      f.smoothLocus.isOpen.stableUnderGeneralization hs h)

omit [LocallyOfFinitePresentation f] in
/-- For a closed map to an irreducible Noetherian curve, the complement of an open
containing the generic fibre maps to a finite set. -/
theorem finite_image_compl_of_preimage_genericPoint_subset [NoetherianSpace S]
    (hcl : IsClosedMap f) (hd : topologicalKrullDim S ≤ 1) {U : X.Opens}
    (h : f ⁻¹' {genericPoint S} ⊆ U) : (f '' (U : Set X)ᶜ).Finite := by
  apply TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem hd
    (hcl _ U.isOpen.isClosed_compl)
  rintro ⟨x, hx, e⟩
  exact hx (h (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr e)))

/-- A closed map over an irreducible Noetherian curve smooth over the generic point
has only finitely many non-smooth fibres. -/
theorem finite_not_smooth_fiber_of_preimage_genericPoint_subset_smoothLocus
    [NoetherianSpace S] (hcl : IsClosedMap f) (hd : topologicalKrullDim S ≤ 1)
    (hg : f ⁻¹' {genericPoint S} ⊆ f.smoothLocus) :
    {t : S | ¬ Smooth (f.fiberToSpecResidueField t)}.Finite := by
  refine (f.finite_image_compl_of_preimage_genericPoint_subset hcl hd
    (U := f.smoothLocus) hg).subset fun t ht ↦ ?_
  by_contra hn
  apply ht
  apply f.smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus
  intro x hx
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  exact by_contra fun hm ↦ hn ⟨x, hm, hx⟩

/-- A closed map over an irreducible base smooth over the generic point is smooth
over a dense open. -/
theorem exists_dense_smooth_restrict_of_preimage_genericPoint_subset_smoothLocus
    (hcl : IsClosedMap f) (hg : f ⁻¹' {genericPoint S} ⊆ f.smoothLocus) :
    ∃ U : S.Opens, Dense (U : Set S) ∧ Smooth (f ∣_ U) := by
  have ho := isClosedMap_iff_kernImage.mp hcl f.smoothLocus.isOpen
  have hd := Set.dense_kernImage_of_preimage_genericPoint_subset hg
  exact ⟨⟨_, ho⟩, hd, (f.smooth_restrict_iff_preimage_le_smoothLocus _).mpr
    (Set.preimage_kernImage.l_u_le _)⟩

end AlgebraicGeometry.Scheme.Hom
