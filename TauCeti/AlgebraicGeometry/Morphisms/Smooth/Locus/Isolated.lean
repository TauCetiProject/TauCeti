/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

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

/-- For a specializing map, if non-smooth points over `s` are isolated among their
generizations in the source, then the morphism is smooth at every point mapping
to a strict generization of `s`. -/
theorem mem_smoothLocus_of_strict_specialization (hsp : SpecializingMap f)
    {s : S} (h : ∀ y : X, f y = s → y ∉ f.smoothLocus →
      ∀ x : X, x ⤳ y → x ≠ y → x ∈ f.smoothLocus)
    {x : X} (hx : f x ⤳ s) (hne : f x ≠ s) : x ∈ f.smoothLocus := by
  obtain ⟨y, hxy, hy⟩ := hsp hx
  by_contra hn
  exact hn (h y hy (fun hm ↦ hn (hxy.mem_open f.smoothLocus.isOpen hm))
    x hxy (fun e ↦ hne (e ▸ hy)))

variable [IrreducibleSpace S] {s : S}

/-- All points over the generic point are smooth if each non-smooth point
above one non-generic point is isolated among its generizations. -/
theorem preimage_genericPoint_subset_smoothLocus_of_isolated (hsp : SpecializingMap f)
    (hs : s ≠ genericPoint S)
    (h : ∀ y : X, f y = s → y ∉ f.smoothLocus →
      ∀ x : X, x ⤳ y → x ≠ y → x ∈ f.smoothLocus) :
    f ⁻¹' {genericPoint S} ⊆ f.smoothLocus := by
  intro x hx
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  exact f.mem_smoothLocus_of_strict_specialization hsp h
    (hx.symm ▸ genericPoint_specializes s) (hx ▸ hs.symm)

/-- A special fibre whose non-smooth points are isolated in the source suffices
for smoothness of the generic fibre, in arbitrary characteristic. -/
theorem smooth_fiberToSpecResidueField_genericPoint_of_isolated (hsp : SpecializingMap f)
    (hs : s ≠ genericPoint S)
    (h : ∀ y : X, f y = s → y ∉ f.smoothLocus →
      ∀ x : X, x ⤳ y → x ≠ y → x ∈ f.smoothLocus) :
    Smooth (f.fiberToSpecResidueField (genericPoint S)) := by
  exact f.smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus
    (f.preimage_genericPoint_subset_smoothLocus_of_isolated hsp hs h)

/-- For a closed map over an irreducible Noetherian curve, the image of the non-smooth
locus is finite if the morphism is smooth over the generic point. -/
theorem finite_image_compl_smoothLocus [NoetherianSpace S] (hcl : IsClosedMap f)
    (hd : topologicalKrullDim S ≤ 1) (h : f ⁻¹' {genericPoint S} ⊆ f.smoothLocus) :
    (f '' (f.smoothLocus : Set X)ᶜ).Finite := by
  apply TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem hd
    (hcl _ f.smoothLocus.isOpen.isClosed_compl)
  rintro ⟨x, hx, e⟩
  exact hx (h (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr e)))

/-- A closed map over an irreducible Noetherian curve smooth over the generic point
has only finitely many non-smooth fibres. -/
theorem finite_not_smooth_fiber_of_preimage_genericPoint_subset_smoothLocus
    [NoetherianSpace S] (hcl : IsClosedMap f) (hd : topologicalKrullDim S ≤ 1)
    (hg : f ⁻¹' {genericPoint S} ⊆ f.smoothLocus) :
    {t : S | ¬ Smooth (f.fiberToSpecResidueField t)}.Finite := by
  refine (f.finite_image_compl_smoothLocus hcl hd hg).subset fun t ht ↦ ?_
  by_contra hn
  apply ht
  apply f.smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus
  intro x hx
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  exact by_contra fun hm ↦ hn ⟨x, hm, hx⟩

/-- A closed map over an irreducible Noetherian curve has only finitely many non-smooth
fibres when the non-smooth points over one non-generic point are isolated in the source. -/
theorem finite_not_smooth_fiber_of_isolated [NoetherianSpace S] (hcl : IsClosedMap f)
    (hd : topologicalKrullDim S ≤ 1) (hs : s ≠ genericPoint S)
    (h : ∀ y : X, f y = s → y ∉ f.smoothLocus →
      ∀ x : X, x ⤳ y → x ≠ y → x ∈ f.smoothLocus) :
    {t : S | ¬ Smooth (f.fiberToSpecResidueField t)}.Finite := by
  exact f.finite_not_smooth_fiber_of_preimage_genericPoint_subset_smoothLocus hcl hd
    (f.preimage_genericPoint_subset_smoothLocus_of_isolated hcl.specializingMap hs h)

/-- A closed map over an irreducible base smooth over the generic point is smooth
over a dense open. -/
theorem exists_dense_smooth_restrict_of_preimage_genericPoint_subset_smoothLocus
    (hcl : IsClosedMap f) (hg : f ⁻¹' {genericPoint S} ⊆ f.smoothLocus) :
    ∃ U : S.Opens, Dense (U : Set S) ∧ Smooth (f ∣_ U) := by
  let U : S.Opens := ⟨Set.kernImage f f.smoothLocus,
    isClosedMap_iff_kernImage.mp hcl f.smoothLocus.isOpen⟩
  refine ⟨U, U.isOpen.dense ⟨genericPoint S, ?_⟩,
    (f.smooth_restrict_iff_preimage_le_smoothLocus U).mpr (Set.preimage_kernImage.l_u_le _)⟩
  exact (Set.singleton_subset_iff.mp (Set.subset_kernImage_iff.mpr hg))

/-- A closed map over an irreducible base with isolated non-smooth points over
one non-generic point is smooth over a dense open. -/
theorem exists_dense_smooth_restrict_of_isolated (hcl : IsClosedMap f)
    (hs : s ≠ genericPoint S)
    (h : ∀ y : X, f y = s → y ∉ f.smoothLocus →
      ∀ x : X, x ⤳ y → x ≠ y → x ∈ f.smoothLocus) :
    ∃ U : S.Opens, Dense (U : Set S) ∧ Smooth (f ∣_ U) := by
  exact f.exists_dense_smooth_restrict_of_preimage_genericPoint_subset_smoothLocus hcl
    (f.preimage_genericPoint_subset_smoothLocus_of_isolated hcl.specializingMap hs h)

end AlgebraicGeometry.Scheme.Hom
