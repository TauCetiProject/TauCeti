/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing

/-!
# Proper schemes with valuation rings as local rings sharing a dense open

Let `Y` and `Z` be integral schemes proper over `S` whose local rings are all valuation rings, for
instance regular proper curves over a field, and let `U` be a nonempty `S`-scheme with open
immersions `j : U ⟶ Y` and `i : U ⟶ Z` over `S`. Then there is exactly one isomorphism
`e : Y ≅ Z` over `S` with `j ≫ e.hom = i`.

The morphism `Y ⟶ Z` is the extension (`AlgebraicGeometry.Scheme.homOfFunctionField`) of the
morphism `Spec K(Y) ⟶ U ⟶ Z` through the generic point of `Y`, which lies in the dense open image
of `j`; its inverse is constructed in the same way. Two `S`-morphisms into a separated `S`-scheme
that agree on a dense open subscheme of a reduced scheme are equal, which gives both the
compatibility with `j` and `i` and the uniqueness.

For curves this says that a normal curve has, up to unique isomorphism, at most one open immersion
with dense image into a regular proper curve: the compactification of a normal curve is unique.

## Main results

* `AlgebraicGeometry.Scheme.exists_isOver_and_comp_eq_of_isOpenImmersion`: an `S`-morphism from a
  nonempty open subscheme of `Y` into a proper `S`-scheme extends to `Y`.
* `AlgebraicGeometry.Scheme.existsUnique_iso_comp_hom_eq_of_isOpenImmersion`: open immersions over
  `S` of a nonempty scheme into two such schemes are related by a unique isomorphism.

## References

* [Stacks Project, Tag 0BY1](https://stacks.math.columbia.edu/tag/0BY1)
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary I.6.12.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable {S U Y Z : Scheme.{u}} [U.Over S] [Y.Over S] [Z.Over S] [Nonempty U]
  [IsIntegral Y] [IsIntegral Z] [IsProper (Y ↘ S)] [IsProper (Z ↘ S)]

omit [IsIntegral Z] [IsProper (Y ↘ S)] in
/-- **A morphism on a dense open extends**: if `j : U ⟶ Y` is an open immersion over `S` of a
nonempty scheme into an integral scheme whose local rings are valuation rings, every `S`-morphism
`i : U ⟶ Z` into a proper `S`-scheme extends along `j` to an `S`-morphism `Y ⟶ Z`. The extension
is that of the morphism `Spec K(Y) ⟶ U ⟶ Z` through the generic point of `Y`. -/
theorem exists_isOver_and_comp_eq_of_isOpenImmersion
    (hY : ∀ y : Y, ValuationRing (Y.presheaf.stalk y)) (j : U ⟶ Y) (i : U ⟶ Z)
    [IsOpenImmersion j] [j.IsOver S] [i.IsOver S] :
    ∃ f : Y ⟶ Z, f.IsOver S ∧ j ≫ f = i := by
  have := isReduced_of_isOpenImmersion j
  -- The generic point of `Y` lies in the nonempty open image of `j`, and so does every
  -- generization of it.
  have hη : genericPoint Y ∈ Set.range j :=
    ((genericPoint_spec Y).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
      (by simpa using Set.range_nonempty j)
  have hrange : Set.range (Y.fromSpecStalk (genericPoint Y)) ⊆ Set.range j := by
    rw [range_fromSpecStalk]
    exact fun y hy ↦ hy.mem_open j.isOpenEmbedding.isOpen_range hη
  let l := IsOpenImmersion.lift j (Y.fromSpecStalk (genericPoint Y)) hrange
  have hl : l ≫ j = Y.fromSpecStalk (genericPoint Y) := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (l ≫ j) := by
    rw [hl]
    infer_instance
  have : IsDominant l := IsDominant.of_comp_of_isOpenImmersion l j
  have hφ : (l ≫ i) ≫ Z ↘ S = Y.fromSpecStalk _ ≫ Y ↘ S := by
    rw [Category.assoc, comp_over (f := i) (S := S), ← hl, Category.assoc,
      comp_over (f := j) (S := S)]
  refine ⟨homOfFunctionField hY (l ≫ i) hφ, inferInstance, ?_⟩
  refine ext_of_isDominant_of_isSeparated' S l ?_
  rw [← Category.assoc, hl, fromSpecStalk_homOfFunctionField]

/-- **Proper schemes with valuation rings as local rings are determined by a dense open**: let `Y`
and `Z` be integral schemes proper over `S` all of whose local rings are valuation rings, for
instance regular proper curves over a field. Open immersions `j : U ⟶ Y` and `i : U ⟶ Z` over `S`
of a nonempty `S`-scheme `U` are related by exactly one isomorphism `e : Y ≅ Z` over `S`, the one
with `j ≫ e.hom = i`. For curves, this is the uniqueness of the regular compactification of a normal
curve. -/
theorem existsUnique_iso_comp_hom_eq_of_isOpenImmersion
    (hY : ∀ y : Y, ValuationRing (Y.presheaf.stalk y))
    (hZ : ∀ z : Z, ValuationRing (Z.presheaf.stalk z)) (j : U ⟶ Y) (i : U ⟶ Z)
    [IsOpenImmersion j] [IsOpenImmersion i] [j.IsOver S] [i.IsOver S] :
    ∃! e : Y ≅ Z, e.hom.IsOver S ∧ j ≫ e.hom = i := by
  have := isReduced_of_isOpenImmersion j
  obtain ⟨f, hfS, hf⟩ := exists_isOver_and_comp_eq_of_isOpenImmersion (S := S) hY j i
  obtain ⟨g, hgS, hg⟩ := exists_isOver_and_comp_eq_of_isOpenImmersion (S := S) hZ i j
  -- Both composites restrict to the identity on the dense open images of `j` and `i`.
  have hfg : f ≫ g = 𝟙 Y := ext_of_isDominant_of_isSeparated' S j (by rw [reassoc_of% hf, hg,
    Category.comp_id])
  have hgf : g ≫ f = 𝟙 Z := ext_of_isDominant_of_isSeparated' S i (by rw [reassoc_of% hg, hf,
    Category.comp_id])
  refine ⟨⟨f, g, hfg, hgf⟩, ⟨hfS, hf⟩, fun e ⟨_, he⟩ ↦ Iso.ext ?_⟩
  exact ext_of_isDominant_of_isSeparated' S j (he.trans hf.symm)

end AlgebraicGeometry.Scheme
