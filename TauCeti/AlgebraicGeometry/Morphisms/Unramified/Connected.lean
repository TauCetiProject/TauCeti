/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer

/-!
# Rigidity of morphisms into an unramified scheme

Let `s : Y ⟶ Z` be separated, unramified and locally of finite type, for instance finite étale.
Two morphisms `f, g : X ⟶ Y` over `Z` agree on an open and closed subscheme of `X`, their
equalizer (`TauCeti.AlgebraicGeometry.exists_isClopen_forall_comp_eq_iff_range_subset`). If `X` is
connected, `f` and `g` are therefore equal as soon as they agree on one nonempty test scheme
`W ⟶ X`, for instance at one residue field point of `X`
(`TauCeti.AlgebraicGeometry.ext_of_preconnectedSpace_of_formallyUnramified`). More generally, this
holds for morphisms invariant under an endomorphism `φ` of `X` if `X` has no nontrivial open and
closed subset stable under `φ`
(`TauCeti.AlgebraicGeometry.ext_of_comp_eq_self_of_formallyUnramified`). For any `X` it is enough
that `f` and `g` agree on a dominant test scheme
(`TauCeti.AlgebraicGeometry.ext_of_isDominant_of_formallyUnramified`).

## References

* The Stacks Project, [Tag 024T](https://stacks.math.columbia.edu/tag/024T).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {W X Y Z : Scheme.{u}}

/-- **Two morphisms into a separated unramified scheme agree on an open and closed subset.** If
`f, g : X ⟶ Y` lie over the same morphism to `Z`, there is an open and closed subset `E` of `X` such
that a morphism `q : W ⟶ X` satisfies `q ≫ f = q ≫ g` if and only if its image lies in `E`. -/
theorem exists_isClopen_forall_comp_eq_iff_range_subset {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s]
    [FormallyUnramified s] [LocallyOfFiniteType s] (h : f ≫ s = g ≫ s) :
    ∃ E : Set X, IsClopen E ∧ ∀ {W : Scheme.{u}} (q : W ⟶ X), q ≫ f = q ≫ g ↔ Set.range q ⊆ E := by
  -- the equalizer is an open and closed subscheme of `X`
  have := isClosedImmersion_equalizer_ι s h
  have : IsOpenImmersion (equalizer.ι f g) :=
    MorphismProperty.of_isPullback (isPullback_equalizer_diagonal s h).flip inferInstance
  refine ⟨Set.range (equalizer.ι f g), ⟨(equalizer.ι f g).isClosedEmbedding.isClosed_range,
    (equalizer.ι f g).isOpenEmbedding.isOpen_range⟩, fun {W} q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨equalizer.lift q hq w, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩
  · rw [← IsOpenImmersion.lift_fac (equalizer.ι f g) q hq, Category.assoc, Category.assoc,
      equalizer.condition]

/-- **Rigidity of invariant morphisms.** Let `φ` be an endomorphism of `X` such that the only open
and closed subsets of `X` stable under `φ` are `∅` and `X`, and let `Y ⟶ Z` be separated, unramified
and locally of finite type. Two morphisms `X ⟶ Y` over the same morphism to `Z` which are invariant
under `φ` are equal if they agree on some nonempty test scheme. -/
theorem ext_of_comp_eq_self_of_formallyUnramified [Nonempty W] {φ : X ⟶ X}
    (hφ : ∀ E : Set X, IsClopen E → φ ⁻¹' E = E → E = ∅ ∨ E = Set.univ) {f g : X ⟶ Y} (s : Y ⟶ Z)
    [IsSeparated s] [FormallyUnramified s] [LocallyOfFiniteType s] (h : f ≫ s = g ≫ s)
    (hf : φ ≫ f = f) (hg : φ ≫ g = g) (q : W ⟶ X) (hq : q ≫ f = q ≫ g) : f = g := by
  -- The two morphisms agree on an open and closed subset stable under `φ`.
  obtain ⟨E, hE, hEq⟩ := exists_isClopen_forall_comp_eq_iff_range_subset s h
  have hmem (x : X) {T : Scheme.{u}} (t : T ⟶ X) (ht : Set.range t = {x}) :
      x ∈ E ↔ t ≫ f = t ≫ g := by rw [hEq, ht, Set.singleton_subset_iff]
  have hstable : φ ⁻¹' E = E := by
    ext x
    let t := X.fromSpecResidueField x
    have ht : Set.range (t ≫ φ) = {φ x} := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, X.range_fromSpecResidueField,
        Set.image_singleton]
    rw [Set.mem_preimage, hmem _ (t ≫ φ) ht, hmem x t (X.range_fromSpecResidueField x),
      Category.assoc, Category.assoc, hf, hg]
  obtain rfl | rfl := hφ E hE hstable
  · exact absurd ((hEq q).mp hq (Set.mem_range_self (Classical.arbitrary W))) (Set.notMem_empty _)
  · simpa using (hEq (𝟙 X)).mpr (Set.subset_univ _)

/-- **Morphisms from a connected scheme into a separated unramified scheme are determined on any
nonempty test scheme.** Let `X` be connected and `Y ⟶ Z` separated, unramified and locally of finite
type. Two morphisms `X ⟶ Y` over the same morphism to `Z` are equal if they agree on some nonempty
test scheme. Neither a reduced source nor a dominant test morphism is needed. -/
theorem ext_of_preconnectedSpace_of_formallyUnramified [PreconnectedSpace X] [Nonempty W]
    {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] [FormallyUnramified s] [LocallyOfFiniteType s]
    (h : f ≫ s = g ≫ s) (q : W ⟶ X) (hq : q ≫ f = q ≫ g) : f = g :=
  ext_of_comp_eq_self_of_formallyUnramified (φ := 𝟙 X) (fun _ hE _ ↦ isClopen_iff.mp hE) s h
    (Category.id_comp f) (Category.id_comp g) q hq

/-- Two morphisms into a scheme separated and unramified over `Z`, with the same composite to `Z`,
are equal if they agree on a dominant test scheme. The source need not be reduced, since they agree
on an open and closed subscheme. -/
theorem ext_of_isDominant_of_formallyUnramified {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s]
    [FormallyUnramified s] [LocallyOfFiniteType s] (h : f ≫ s = g ≫ s) (q : W ⟶ X) [IsDominant q]
    (hq : q ≫ f = q ≫ g) : f = g := by
  obtain ⟨E, hE, hEq⟩ := exists_isClopen_forall_comp_eq_iff_range_subset s h
  have hE' : E = Set.univ :=
    hE.isClosed.closure_eq.symm.trans (q.denseRange.mono ((hEq q).mp hq)).closure_eq
  simpa [hE'] using hEq (𝟙 X)

end TauCeti.AlgebraicGeometry
