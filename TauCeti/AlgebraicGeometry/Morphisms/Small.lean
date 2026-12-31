/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint

/-!
# Small morphisms and divisorial morphisms

The exceptional locus of a morphism of schemes `f : X ⟶ Y`
(`AlgebraicGeometry.Scheme.Hom.exceptionalLocus`) is the closed set of points of `X` lying over the
centre of `f`, the complement of the largest open of `Y` over which `f` is an isomorphism. The
morphism is *small* when every point of its exceptional locus has codimension at least two in `X`,
and *divisorial* when its exceptional locus contains a point of codimension one, the generic point
of a prime divisor. A small morphism is not divisorial, and small morphisms are stable under
composition. No hypothesis on the morphisms is needed for this.

For modifications, which are either small or divisorial when the source is locally Noetherian, see
`TauCeti.AlgebraicGeometry.Morphisms.Modification.Small`.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsSmall f`: every exceptional point has codimension at least two.
* `TauCeti.AlgebraicGeometry.IsDivisorial f`: some exceptional point has codimension one.

## Main results

* `TauCeti.AlgebraicGeometry.IsSmall.comp` and `TauCeti.AlgebraicGeometry.IsSmall.of_comp`: a
  composite of small morphisms is small, and if `f ≫ g` is small with `f` surjective onto a reduced
  scheme, then `f` is small.
* `TauCeti.AlgebraicGeometry.IsSmall.not_isDivisorial`: a small morphism is not divisorial.
* `AlgebraicGeometry.Scheme.Hom.notMem_exceptionalLocus_of_isSmall`: a small morphism contracts no
  prime divisor.

## References

* B. Bhatt, L. Ma, Z. Patakfalvi, K. Schwede, K. Tucker, J. Waldron, J. Witaszek, *Globally
  +-regular varieties and the minimal model program for threefolds in mixed characteristic*,
  [arXiv:2012.15801](https://arxiv.org/abs/2012.15801), Definition 2.24.
-/

public section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ Y` is *small* if every point of its exceptional locus, that is,
every point of `X` whose image lies outside the largest open of `Y` over which `f` is an
isomorphism, has codimension at least two in `X`. -/
@[mk_iff]
class IsSmall (f : X ⟶ Y) : Prop where
  two_le_coheight (f) : ∀ x ∈ f.exceptionalLocus, 2 ≤ coheight x

/-- A morphism of schemes is *divisorial* if its exceptional locus contains a point of codimension
one, that is, the generic point of a prime divisor. -/
@[mk_iff]
class IsDivisorial (f : X ⟶ Y) : Prop where
  exists_coheight_eq_one (f) : ∃ x ∈ f.exceptionalLocus, coheight x = 1

/-- An isomorphism is small. -/
instance (priority := 100) IsSmall.of_isIso (f : X ⟶ Y) [IsIso f] : IsSmall f where
  two_le_coheight := by simp

/-- A composite of small morphisms is small. -/
instance IsSmall.comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSmall f] [IsSmall g] : IsSmall (f ≫ g) where
  two_le_coheight x hx := by
    by_cases hf : x ∈ f.exceptionalLocus
    · exact IsSmall.two_le_coheight f x hf
    · rw [f.mem_exceptionalLocus_iff, not_not] at hf
      rw [← f.coheight_apply_of_mem_isoLocus hf]
      exact IsSmall.two_le_coheight g _ <|
        (f.exceptionalLocus_comp_subset g hx).resolve_left (by simpa using hf)

/-- Smallness is invariant under isomorphism. -/
instance IsSmall.respectsIso :
    MorphismProperty.RespectsIso (fun _ _ f ↦ IsSmall f : MorphismProperty Scheme.{u}) :=
  .mk _ (fun _ _ _ ↦ inferInstance) fun _ _ _ ↦ inferInstance

/-- Divisoriality is invariant under isomorphism. -/
instance IsDivisorial.respectsIso :
    MorphismProperty.RespectsIso (fun _ _ f ↦ IsDivisorial f : MorphismProperty Scheme.{u}) := by
  refine .mk _ (fun e f hf ↦ ?_) fun e f hf ↦ ?_
  · obtain ⟨y, hy, hy1⟩ := hf
    have h := e.inv.exceptionalLocus_comp_subset (e.hom ≫ f) (by simpa using hy)
    exact ⟨e.inv y, by simpa using h, (e.inv.isOpenEmbedding.coheight_eq e.inv).trans hy1⟩
  · obtain ⟨x, hx, hx1⟩ := hf
    have h := (f ≫ e.hom).exceptionalLocus_comp_subset e.inv (by simpa using hx)
    exact ⟨x, by simpa using h, hx1⟩

/-- Small morphisms contain identities and are stable under composition. -/
instance IsSmall.isMultiplicative :
    MorphismProperty.IsMultiplicative (fun _ _ f ↦ IsSmall f : MorphismProperty Scheme.{u}) where
  id_mem _ := .of_isIso _
  comp_mem f g _ _ := .comp f g

/-- A small morphism is not divisorial. -/
theorem IsSmall.not_isDivisorial (f : X ⟶ Y) [IsSmall f] : ¬ IsDivisorial f := by
  rintro ⟨x, hx, h⟩
  have := h ▸ IsSmall.two_le_coheight f x hx
  norm_num at this

/-- If a composite `f ≫ g` is small and `f` is surjective onto a reduced scheme, for instance a
modification of a reduced scheme, then `f` is small. -/
theorem IsSmall.of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f] [IsReduced Y]
    [IsSmall (f ≫ g)] : IsSmall f where
  two_le_coheight x hx := IsSmall.two_le_coheight (f ≫ g) x <| by
    rw [f.exceptionalLocus_comp g]
    exact Or.inl hx

/-- The image of a prime divisor outside the exceptional locus of a morphism is a prime divisor. -/
theorem CodimensionOnePoint.coheight_apply_eq_one {f : X ⟶ Y} {x : CodimensionOnePoint X}
    (hx : (x : X) ∉ f.exceptionalLocus) : coheight (f x) = 1 := by
  rw [f.mem_exceptionalLocus_iff, not_not] at hx
  rw [f.coheight_apply_of_mem_isoLocus hx, x.property]

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

/-- No prime divisor lies in the exceptional locus of a small morphism. -/
theorem notMem_exceptionalLocus_of_isSmall {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSmall f]
    (x : CodimensionOnePoint X) : (x : X) ∉ f.exceptionalLocus := fun hx ↦
  IsSmall.not_isDivisorial f ⟨x, hx, x.property⟩

end AlgebraicGeometry.Scheme.Hom
