/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Abstract blowup squares

An *abstract blowup square* is a cartesian square of schemes
```
E --e--> X
|        |
q        f
v        v
Z --i--> Y
```
in which `i` is a closed immersion, `f` is proper, and `f` is an isomorphism over the complement
of the image of `i`. The last condition is expressed with the centre of `f`, the closed set of
points of `Y` over which `f` is not an isomorphism: it is contained in the image of `i`.

This is the general form of the notion. Bhatt and Scholze use it for schemes of finite presentation
over a base, with `Y` affine, and assume in addition that `i` and `f` are of finite presentation and
that `f` is surjective. Neither condition is part of the definition here. When `i` and `f` are of
finite presentation, the pair `{f, i}` is a covering for the h-topology, and a statement about that
topology has to assume this separately. Surjectivity of `f` is not needed for it, because `f` and
`i` are always jointly surjective.

The scheme `X` need not be the blowup of an ideal sheaf, and the complement of `Z` need not be
dense. So `f` need not be a modification, and `X` may be empty when `i` is surjective.

To compare descent data for the pair `{f, i}` with triples consisting of an object on `X`, an
object on `Z` and an isomorphism of their restrictions to `E`, one needs that the fibre product
`X ×_Y X` is covered by the diagonal and by the part lying over `Z`. This holds because the first
projection `X ×_Y X ⟶ X` is injective over the locus where `f` is an isomorphism.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare`: the predicate on four morphisms forming a
  square.

## Main results

* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.isIso_morphismRestrict`: the morphism `f` is an
  isomorphism over every open that does not meet the image of `i`.
* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.of_isPullback`,
  `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.baseChange`,
  `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.restrict`: abstract blowup squares are stable
  under base change, in particular under restriction to an open of the base.
* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.of_range_subset`: the condition depends on `Z`
  only through the image of `i`, and the centre `Z` may be enlarged.
* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.mem_range_or_mem_range`: the morphisms `f` and
  `i` are jointly surjective.
* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.mem_range_or_mem_range_of_isPullback`: for any
  fibre product `P` of `f` with itself, the diagonal `X ⟶ P` and the base change `P ×_Y Z ⟶ P` of
  `i` are jointly surjective. By `CategoryTheory.IsPullback.pullback_map`, one may take for the
  second the morphism `E ×_Z E ⟶ X ×_Y X`.

The blowup of a scheme along an ideal sheaf is an example whenever it is proper; see
`AlgebraicGeometry.Scheme.IdealSheafData.isAbstractBlowupSquare_blowupToBase` in
`TauCeti/AlgebraicGeometry/Blowup/Modification.lean`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 2, in particular Proposition 2.8 and Theorem 2.9.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

/-- An *abstract blowup square* is a cartesian square with `i : Z ⟶ Y` a closed immersion and
`f : X ⟶ Y` a proper morphism that is an isomorphism over the complement of the image of `i`.
The last condition says that the centre of `f` is contained in the image of `i`.

Neither `i` nor `f` is required to be of finite presentation. The h-topology on schemes of finite
presentation over a base uses the squares in which both are. -/
structure IsAbstractBlowupSquare (e : E ⟶ X) (q : E ⟶ Z) (f : X ⟶ Y) (i : Z ⟶ Y) : Prop where
  /-- The square is cartesian: `E` is the fibre product `X ×_Y Z`. -/
  isPullback : IsPullback e q f i
  /-- The morphism `i` is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion i
  /-- The morphism `f` is proper. -/
  isProper : IsProper f
  /-- The morphism `f` is an isomorphism over the complement of the image of `i`. -/
  centre_subset_range : f.centre ⊆ Set.range i

namespace IsAbstractBlowupSquare

/-- The complement of the image of `i` lies in the iso locus of `f`. -/
theorem compl_range_subset_isoLocus (h : IsAbstractBlowupSquare e q f i) :
    (Set.range i)ᶜ ⊆ f.isoLocus := by
  rw [← f.compl_centre]
  exact Set.compl_subset_compl.mpr h.centre_subset_range

/-- In an abstract blowup square, `f` is an isomorphism over every open that does not meet the
image of `i`. -/
theorem isIso_morphismRestrict (h : IsAbstractBlowupSquare e q f i) {U : Y.Opens}
    (hU : Disjoint (U : Set Y) (Set.range i)) : IsIso (f ∣_ U) :=
  f.disjoint_centre_iff.mp (hU.mono_right h.centre_subset_range)

/-- A cartesian square with `i` a closed immersion and `f` proper is an abstract blowup square as
soon as `f` is an isomorphism over one open containing the complement of the image of `i`. -/
theorem of_isIso_morphismRestrict (hp : IsPullback e q f i) [IsClosedImmersion i] [IsProper f]
    {U : Y.Opens} (hU : (Set.range i)ᶜ ⊆ U) [hf : IsIso (f ∣_ U)] :
    IsAbstractBlowupSquare e q f i where
  isPullback := hp
  isClosedImmersion := inferInstance
  isProper := inferInstance
  centre_subset_range := by
    rw [f.centre_def]
    exact Set.compl_subset_comm.mp (hU.trans (f.le_isoLocus_iff.mpr hf))

/-- A cartesian square with `i` a closed immersion and `f` an isomorphism is an abstract blowup
square. -/
theorem of_isIso (hp : IsPullback e q f i) [IsClosedImmersion i] [IsIso f] :
    IsAbstractBlowupSquare e q f i where
  isPullback := hp
  isClosedImmersion := inferInstance
  isProper := inferInstance
  centre_subset_range := by simp [f.centre_eq_empty_iff.mpr inferInstance]

/-- A cartesian square with `i` a surjective closed immersion, for instance a nilimmersion or the
identity, and `f` proper is an abstract blowup square. The scheme `X` may be empty. -/
theorem of_surjective (hp : IsPullback e q f i) [IsClosedImmersion i] [Surjective i] [IsProper f] :
    IsAbstractBlowupSquare e q f i where
  isPullback := hp
  isClosedImmersion := inferInstance
  isProper := inferInstance
  centre_subset_range := by simp [i.surjective.range_eq]

/-- If the centre `Z` of an abstract blowup square is empty, then `f` is an isomorphism. -/
theorem isIso_of_isEmpty (h : IsAbstractBlowupSquare e q f i) [IsEmpty Z] : IsIso f := by
  rw [← f.centre_eq_empty_iff]
  exact Set.subset_empty_iff.mp (h.centre_subset_range.trans (Set.range_eq_empty i).subset)

/-- The morphism `e : E ⟶ X` of an abstract blowup square is a closed immersion. -/
theorem isClosedImmersion_fst (h : IsAbstractBlowupSquare e q f i) : IsClosedImmersion e :=
  MorphismProperty.of_isPullback h.isPullback.flip h.isClosedImmersion

/-- The morphism `q : E ⟶ Z` of an abstract blowup square is proper. -/
theorem isProper_snd (h : IsAbstractBlowupSquare e q f i) : IsProper q :=
  MorphismProperty.of_isPullback h.isPullback h.isProper

/-- **Independence of the scheme structure on the centre.** An abstract blowup square remains
one when `Z` is replaced by a closed subscheme of `Y` with the same or a larger underlying set,
and `E` by the corresponding fibre product. -/
theorem of_range_subset (h : IsAbstractBlowupSquare e q f i) {E' Z' : Scheme.{u}} {e' : E' ⟶ X}
    {q' : E' ⟶ Z'} {i' : Z' ⟶ Y} (hp : IsPullback e' q' f i') [IsClosedImmersion i']
    (hr : Set.range i ⊆ Set.range i') : IsAbstractBlowupSquare e' q' f i' where
  isPullback := hp
  isClosedImmersion := inferInstance
  isProper := h.isProper
  centre_subset_range := h.centre_subset_range.trans hr

section BaseChange

variable {E' X' Z' Y' : Scheme.{u}} {e' : E' ⟶ X'} {q' : E' ⟶ Z'} {f' : X' ⟶ Y'} {i' : Z' ⟶ Y'}

/-- **Abstract blowup squares are stable under base change.** If `f'` and `i'` are the base
changes of `f` and `i` along `p : Y' ⟶ Y`, then every cartesian square on `f'` and `i'` is an
abstract blowup square. -/
theorem of_isPullback (h : IsAbstractBlowupSquare e q f i) {p : Y' ⟶ Y} {pX : X' ⟶ X}
    {pZ : Z' ⟶ Z} (hX : IsPullback pX f' f p) (hZ : IsPullback pZ i' i p)
    (hE : IsPullback e' q' f' i') : IsAbstractBlowupSquare e' q' f' i' where
  isPullback := hE
  isClosedImmersion := MorphismProperty.of_isPullback hZ h.isClosedImmersion
  isProper := MorphismProperty.of_isPullback hX h.isProper
  centre_subset_range := by
    rw [Scheme.Pullback.range_snd_of_isPullback hZ]
    intro y hy
    by_contra hyi
    exact f'.mem_isoLocus_iff_notMem_centre.mp
      (f.preimage_isoLocus_le_of_isPullback hX.flip (h.compl_range_subset_isoLocus hyi)) hy

/-- The base change of an abstract blowup square along a morphism `p : Y' ⟶ Y`, formed with the
chosen fibre products. -/
theorem baseChange (h : IsAbstractBlowupSquare e q f i) (p : Y' ⟶ Y) :
    IsAbstractBlowupSquare (pullback.fst (pullback.snd f p) (pullback.snd i p))
      (pullback.snd (pullback.snd f p) (pullback.snd i p)) (pullback.snd f p)
      (pullback.snd i p) :=
  h.of_isPullback (.of_hasPullback f p) (.of_hasPullback i p) (.of_hasPullback _ _)

/-- The restriction of an abstract blowup square to an open of its base. -/
theorem restrict (h : IsAbstractBlowupSquare e q f i) (U : Y.Opens) :
    IsAbstractBlowupSquare (e ∣_ f ⁻¹ᵁ U)
      (q.resLE (i ⁻¹ᵁ U) (e ⁻¹ᵁ f ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.isPullback.w]))
      (f ∣_ U) (i ∣_ U) := by
  have he : e ⁻¹ᵁ f ⁻¹ᵁ U = e ⁻¹ᵁ f ⁻¹ᵁ U ⊓ q ⁻¹ᵁ i ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.isPullback.w, inf_idem]
  have hr := Scheme.Hom.isPullback_resLE h.isPullback (US := U) (UT := i ⁻¹ᵁ U)
    (UX := f ⁻¹ᵁ U) le_rfl le_rfl he
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at hr
  exact h.of_isPullback (isPullback_morphismRestrict f U).flip
    (isPullback_morphismRestrict i U).flip hr

end BaseChange

/-- **The morphisms `f` and `i` of an abstract blowup square are jointly surjective.** -/
theorem mem_range_or_mem_range (h : IsAbstractBlowupSquare e q f i) (y : Y) :
    y ∈ Set.range f ∨ y ∈ Set.range i := by
  by_cases hy : y ∈ Set.range i
  · exact .inr hy
  · obtain ⟨x, hx, -⟩ := f.existsUnique_apply_eq_of_isIso_morphismRestrict f.isoLocus
      (h.compl_range_subset_isoLocus hy)
    exact .inl ⟨x, hx⟩

variable {P W : Scheme.{u}} {p₁ p₂ : P ⟶ X} {δ : X ⟶ P} {w : W ⟶ P} {z : W ⟶ Z}

/-- **The fibre product `X ×_Y X` of an abstract blowup square is covered by the diagonal and by
the part over the centre.** For any fibre product `P` of `f` with itself, with projections `p₁`
and `p₂`, every point of `P` lies in the image of a section `δ` of `p₁`, for instance the
diagonal, or in the image of the base change `w : P ×_Y Z ⟶ P` of `i`. -/
theorem mem_range_or_mem_range_of_isPullback (h : IsAbstractBlowupSquare e q f i)
    (hP : IsPullback p₁ p₂ f f) (h₁ : δ ≫ p₁ = 𝟙 X) (hW : IsPullback w z (p₁ ≫ f) i) (c : P) :
    c ∈ Set.range δ ∨ c ∈ Set.range w := by
  by_cases hc : (p₁ ≫ f) c ∈ Set.range i
  · exact .inr ((Scheme.Pullback.range_fst_of_isPullback hW).ge hc)
  · -- over the iso locus of `f` the projection `p₁` is an isomorphism, hence injective
    have hmem (c' : P) (hc' : p₁ c' = p₁ c) : p₁ c' ∈ p₁.isoLocus := by
      rw [hc']
      exact f.preimage_isoLocus_le_of_isPullback hP (h.compl_range_subset_isoLocus hc)
    have hδ : p₁ (δ (p₁ c)) = p₁ c := by
      rw [← Scheme.Hom.comp_apply, h₁]
      simp
    exact .inl ⟨p₁ c, p₁.injOn_preimage_isoLocus (hmem _ hδ) (hmem c rfl) hδ⟩

end IsAbstractBlowupSquare

end TauCeti.AlgebraicGeometry
