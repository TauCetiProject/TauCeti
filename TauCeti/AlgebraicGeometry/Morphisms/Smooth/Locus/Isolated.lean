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

For a closed map this gives a dense open over which the morphism is smooth. On a
Noetherian curve the exceptional set is finite. Flatness is unnecessary since the
argument only passes from smoothness of the morphism to smoothness of a fibre.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f]

/-- A non-smooth point above a strict generization would specialize to a non-smooth
point in the chosen fibre, contradicting isolation in the source. -/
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
  change f x = genericPoint S at hx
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

/-- Over a Noetherian curve the image of the non-smooth locus is finite once the
morphism is smooth at every point over the generic point. -/
theorem finite_image_compl_smoothLocus [NoetherianSpace S] (hcl : IsClosedMap f)
    (hd : topologicalKrullDim S ≤ 1) (h : f ⁻¹' {genericPoint S} ⊆ f.smoothLocus) :
    (f '' (f.smoothLocus : Set X)ᶜ).Finite := by
  apply TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem hd
    (hcl _ f.smoothLocus.isOpen.isClosed_compl)
  rintro ⟨x, hx, e⟩
  exact hx (h e)

/-- Only finitely many fibres can be non-smooth when the non-smooth points over
one non-generic point are isolated in the source. -/
theorem finite_not_smooth_fiber_of_isolated [NoetherianSpace S] (hcl : IsClosedMap f)
    (hd : topologicalKrullDim S ≤ 1) (hs : s ≠ genericPoint S)
    (h : ∀ y : X, f y = s → y ∉ f.smoothLocus →
      ∀ x : X, x ⤳ y → x ≠ y → x ∈ f.smoothLocus) :
    {t : S | ¬ Smooth (f.fiberToSpecResidueField t)}.Finite := by
  have hg := f.preimage_genericPoint_subset_smoothLocus_of_isolated hcl.specializingMap hs h
  refine (f.finite_image_compl_smoothLocus hcl hd hg).subset fun t ht ↦ ?_
  by_contra hn
  exact ht (f.smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus
    fun x hx ↦ by_contra fun hm ↦ hn ⟨x, hm, hx⟩)

/-- A dense open supporting a smooth restriction in arbitrary characteristic. -/
theorem exists_dense_smooth_restrict_of_isolated (hcl : IsClosedMap f)
    (hs : s ≠ genericPoint S)
    (h : ∀ y : X, f y = s → y ∉ f.smoothLocus →
      ∀ x : X, x ⤳ y → x ≠ y → x ∈ f.smoothLocus) :
    ∃ U : S.Opens, Dense (U : Set S) ∧ Smooth (f ∣_ U) := by
  let U : S.Opens := ⟨(f '' (f.smoothLocus : Set X)ᶜ)ᶜ,
    (hcl _ f.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U, U.isOpen.dense ⟨genericPoint S, ?_⟩,
    (f.smooth_restrict_iff_preimage_le_smoothLocus U).mpr ?_⟩
  · rintro ⟨x, hx, e⟩
    exact hx (f.preimage_genericPoint_subset_smoothLocus_of_isolated hcl.specializingMap hs h e)
  · intro x hx
    by_contra hn
    exact hx ⟨x, hn, rfl⟩

end AlgebraicGeometry.Scheme.Hom
