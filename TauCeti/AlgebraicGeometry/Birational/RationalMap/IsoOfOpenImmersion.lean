/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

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

The same two facts say that restriction along `j` is a bijection from the `S`-morphisms `Y ⟶ Z` onto
the `S`-morphisms `U ⟶ Z`, for any `Z` proper over `S`
(`AlgebraicGeometry.Scheme.homEquivOfIsOpenImmersion`): a morphism from a regular curve into a
proper scheme is determined by its restriction to any nonempty open subscheme, and every morphism
on such an open subscheme extends to the whole curve. Separatedness of `Z` cannot be dropped: the
double of `Y` along a nonempty open subscheme other than `Y` is universally closed and locally of
finite type over `S` when `Y` is. The two inclusions of `Y` into it are distinct `S`-morphisms
which agree on that open subscheme (`AlgebraicGeometry.Scheme.pushout_inl_ne_inr`).

## Main definitions

* `AlgebraicGeometry.Scheme.homEquivOfIsOpenImmersion`: for `Z` proper over `S`, restriction along
  an open immersion `j : U ⟶ Y` of a nonempty scheme identifies the `S`-morphisms `Y ⟶ Z` with the
  `S`-morphisms `U ⟶ Z`.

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
`i : U ⟶ Z` into a proper `S`-scheme extends along `j` to an `S`-morphism `Y ⟶ Z`. -/
theorem exists_isOver_and_comp_eq_of_isOpenImmersion
    (hY : ∀ y : Y, ValuationRing (Y.presheaf.stalk y)) (j : U ⟶ Y) (i : U ⟶ Z)
    [IsOpenImmersion j] [j.IsOver S] [i.IsOver S] :
    ∃ f : Y ⟶ Z, f.IsOver S ∧ j ≫ f = i := by
  have := isReduced_of_isOpenImmersion j
  -- The generic point of `Y` lies in the nonempty open image of `j`, and so does every
  -- generization of it.
  have hη : genericPoint Y ∈ Set.range j := by
    have : Nonempty j.opensRange := (Set.range_nonempty j).to_subtype
    exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem j.opensRange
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

omit [IsIntegral Z] [IsProper (Y ↘ S)] in
/-- **Morphisms into a proper scheme are determined by their restriction to a dense open, and every
morphism on it extends**: if `j : U ⟶ Y` is an open immersion over `S` of a nonempty scheme into
an integral scheme whose local rings are valuation rings (for instance a regular curve over a
field), restriction along `j` is a bijection from the `S`-morphisms `Y ⟶ Z` onto the
`S`-morphisms `U ⟶ Z`, for `Z` proper over `S`. -/
noncomputable def homEquivOfIsOpenImmersion (hY : ∀ y : Y, ValuationRing (Y.presheaf.stalk y))
    (j : U ⟶ Y) [IsOpenImmersion j] [j.IsOver S] :
    {f : Y ⟶ Z // f.IsOver S} ≃ {i : U ⟶ Z // i.IsOver S} :=
  Equiv.ofBijective (fun f ↦ ⟨j ≫ f.val, by have := f.property; infer_instance⟩)
    ⟨fun f g hfg ↦ by
      have := f.property
      have := g.property
      exact Subtype.ext (ext_of_isDominant_of_isSeparated' S j (congrArg Subtype.val hfg)),
    fun i ↦ by
      have := i.property
      obtain ⟨f, hfS, hf⟩ := exists_isOver_and_comp_eq_of_isOpenImmersion (S := S) hY j i.val
      exact ⟨⟨f, hfS⟩, Subtype.ext hf⟩⟩

omit [IsIntegral Z] [IsProper (Y ↘ S)] in
/-- `homEquivOfIsOpenImmersion` restricts a morphism along the open immersion. -/
@[simp]
theorem homEquivOfIsOpenImmersion_apply_coe (hY : ∀ y : Y, ValuationRing (Y.presheaf.stalk y))
    (j : U ⟶ Y) [IsOpenImmersion j] [j.IsOver S] (f : {f : Y ⟶ Z // f.IsOver S}) :
    (homEquivOfIsOpenImmersion hY j f : U ⟶ Z) = j ≫ f.val :=
  (rfl)

omit [IsIntegral Z] [IsProper (Y ↘ S)] in
/-- The inverse of `homEquivOfIsOpenImmersion` extends a morphism along the open immersion. -/
@[reassoc (attr := simp)]
theorem comp_homEquivOfIsOpenImmersion_symm_apply_coe
    (hY : ∀ y : Y, ValuationRing (Y.presheaf.stalk y)) (j : U ⟶ Y) [IsOpenImmersion j]
    [j.IsOver S] (i : {i : U ⟶ Z // i.IsOver S}) :
    j ≫ ((homEquivOfIsOpenImmersion hY j).symm i).val = i.val := by
  rw [← homEquivOfIsOpenImmersion_apply_coe hY j, Equiv.apply_symm_apply]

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
