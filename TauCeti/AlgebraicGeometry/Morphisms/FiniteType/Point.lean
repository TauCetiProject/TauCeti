/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField

import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Topology.Separation.Basic
import TauCeti.RingTheory.Spectrum.Prime.GenericPoint

/-!
# Points of a scheme represented by a field of finite type

A point `x` of a scheme `X` is the image of a morphism `Spec K ⟶ X` locally of finite type, for
some field `K`, exactly when `{x}` is locally closed in `X`, and then `Spec κ(x) ⟶ X` is such a
morphism. For a Jacobson scheme, for instance a scheme locally of finite type over a field, these
are the closed points. In general there are more of them: the generic point of the spectrum of a
discrete valuation ring is one.

These points are the finite type points of `X` (Stacks, Definition 29.16.3 (02J1)).

## Main results

* `AlgebraicGeometry.LocallyOfFiniteType.isLocallyClosed_singleton_apply`: the image of a morphism
  locally of finite type from the spectrum of a field is a locally closed point.
* `AlgebraicGeometry.Scheme.locallyOfFiniteType_fromSpecResidueField_iff`: `Spec κ(x) ⟶ X` is
  locally of finite type exactly when `{x}` is locally closed.
* `AlgebraicGeometry.Scheme.exists_isAffineOpen_isClosed_singleton`: a locally closed point is a
  closed point of an affine open subscheme.
* `AlgebraicGeometry.Scheme.exists_isLocallyClosed_singleton_mem`: every nonempty locally closed
  subset of a scheme contains a locally closed point.

## References

* [Stacks Project, Section 01T9](https://stacks.math.columbia.edu/tag/01T9)
-/

public section

open CategoryTheory Topology

namespace AlgebraicGeometry

universe u

/-- The image of a morphism locally of finite type from the spectrum of a field is a locally closed
point. -/
theorem LocallyOfFiniteType.isLocallyClosed_singleton_apply {X : Scheme.{u}} {K : Type u} [Field K]
    (f : Spec (.of K) ⟶ X) [LocallyOfFiniteType f] (s : Spec (.of K)) :
    IsLocallyClosed {f s} := by
  wlog hX : ∃ R, X = Spec R generalizing X
  · -- Replace `X` by an affine open neighbourhood of the point.
    obtain ⟨i, x, hx⟩ := X.affineCover.exists_eq (f s)
    let j := X.affineCover.f i
    have hf : Set.range f ⊆ Set.range j := by
      rintro _ ⟨t, rfl⟩
      exact Subsingleton.elim s t ▸ ⟨x, hx⟩
    let g : Spec (.of K) ⟶ X.affineCover.X i := IsOpenImmersion.lift j f hf
    have hg : g ≫ j = f := IsOpenImmersion.lift_fac j f hf
    have hgj : LocallyOfFiniteType (g ≫ j) := hg ▸ ‹_›
    have hg' : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g j
    have h := (this g ⟨_, rfl⟩).image j.isOpenEmbedding.isInducing
      j.isOpenEmbedding.isOpen_range.isLocallyClosed
    rwa [Set.image_singleton, ← Scheme.Hom.comp_apply, hg] at h
  obtain ⟨R, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have hφ : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.1 ‹LocallyOfFiniteType (Spec.map φ)›
  rw [Spec.map_apply]
  exact hφ.isLocallyClosed_singleton_comap s

namespace Scheme

variable {X : Scheme.{u}}

/-- The morphism `Spec κ(x) ⟶ X` is locally of finite type exactly when the point `x` is locally
closed. -/
theorem locallyOfFiniteType_fromSpecResidueField_iff {x : X} :
    LocallyOfFiniteType (X.fromSpecResidueField x) ↔ IsLocallyClosed {x} := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
    exact X.fromSpecResidueField_apply x s ▸
      LocallyOfFiniteType.isLocallyClosed_singleton_apply (K := X.residueField x)
        (X.fromSpecResidueField x) s
  · have : IsImmersion (X.fromSpecResidueField x) :=
      ⟨by rwa [X.range_fromSpecResidueField x]⟩
    infer_instance

/-- **Points of finite type.** A point `x` of a scheme is the image of a morphism locally of finite
type from the spectrum of a field exactly when it is locally closed. -/
theorem exists_locallyOfFiniteType_apply_eq_iff {x : X} :
    (∃ (K : Type u) (_ : Field K) (f : Spec (.of K) ⟶ X) (s : Spec (.of K)),
      LocallyOfFiniteType f ∧ f s = x) ↔ IsLocallyClosed {x} := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨K, _, f, s, _, rfl⟩
    exact LocallyOfFiniteType.isLocallyClosed_singleton_apply f s
  · obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
    exact ⟨X.residueField x, inferInstance, X.fromSpecResidueField x, s,
      locallyOfFiniteType_fromSpecResidueField_iff.2 h, X.fromSpecResidueField_apply x s⟩

/-- Every point of a locally closed subset `S` of a scheme has an affine open neighbourhood in which
`S` is closed. -/
theorem exists_isAffineOpen_isClosed_preimage {S : Set X} (hS : IsLocallyClosed S) {x : X}
    (hx : x ∈ S) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ IsClosed (V.ι ⁻¹' S) := by
  obtain ⟨O, C, hO, hC, rfl⟩ := hS
  obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨O, hO⟩) hx.1
  have h : V.ι ⁻¹' O = Set.univ := Set.eq_univ_of_forall fun y ↦ hVO y.property
  refine ⟨V, hV, hxV, ?_⟩
  rw [Set.preimage_inter, h, Set.univ_inter]
  exact hC.preimage V.ι.continuous

/-- A locally closed point of a scheme is a closed point of an affine open subscheme. -/
theorem exists_isAffineOpen_isClosed_singleton {x : X} (hx : IsLocallyClosed {x}) :
    ∃ V : X.Opens, IsAffineOpen V ∧ ∃ y : V.toScheme, V.ι y = x ∧ IsClosed {y} := by
  obtain ⟨V, hV, hxV, h⟩ := exists_isAffineOpen_isClosed_preimage hx rfl
  obtain ⟨y, rfl⟩ : x ∈ Set.range V.ι := V.range_ι.symm ▸ hxV
  refine ⟨V, hV, y, rfl, ?_⟩
  rwa [← V.ι.isOpenEmbedding.injective.preimage_image {y}, Set.image_singleton]

/-- Every nonempty locally closed subset of a scheme contains a locally closed point. -/
theorem exists_isLocallyClosed_singleton_mem {S : Set X} (hS : IsLocallyClosed S)
    (hne : S.Nonempty) : ∃ x ∈ S, IsLocallyClosed {x} := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, hV, hxV, h⟩ := exists_isAffineOpen_isClosed_preimage hS hx
  have : IsAffine V := hV
  obtain ⟨y, hyS, hy⟩ := h.exists_closed_singleton ⟨⟨x, hxV⟩, hx⟩
  refine ⟨V.ι y, hyS, ?_⟩
  rw [← Set.image_singleton]
  exact hy.isLocallyClosed.image V.ι.isOpenEmbedding.isInducing
    V.ι.isOpenEmbedding.isOpen_range.isLocallyClosed

end Scheme

end AlgebraicGeometry
