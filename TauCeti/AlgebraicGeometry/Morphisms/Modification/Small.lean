/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Dimension
import TauCeti.Topology.KrullDimension.Basic

/-!
# Small morphisms and divisorial morphisms

The exceptional locus of a morphism of schemes `f : X ⟶ Y`
(`AlgebraicGeometry.Scheme.Hom.exceptionalLocus`) is the closed set of points of `X` lying over the
centre of `f`, the complement of the largest open of `Y` over which `f` is an isomorphism. The
morphism is *small* when every point of its exceptional locus has codimension at least two in `X`,
and *divisorial* when its exceptional locus contains a point of codimension one, the generic point
of a prime divisor. A modification with locally Noetherian source is either small or divisorial, and
not both.

The codimension is measured on the source. On the target the condition would be empty: every point
of the centre of a modification with reduced source of a normal, locally Noetherian, integral scheme
has codimension at least two (`AlgebraicGeometry.Scheme.Hom.two_le_coheight_of_mem_centre`).

Small morphisms are stable under composition, without any hypothesis on the morphisms, and a
composite of modifications of integral, locally Noetherian schemes is small exactly when both
factors are. A small modification of a normal surface with reduced source is an isomorphism.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsSmall f`: every exceptional point has codimension at least two.
* `TauCeti.AlgebraicGeometry.IsDivisorial f`: some exceptional point has codimension one.

## Main results

* `TauCeti.AlgebraicGeometry.isSmall_iff_not_isDivisorial`: a modification with locally Noetherian
  source is small exactly when it is not divisorial.
* `TauCeti.AlgebraicGeometry.isSmall_comp_iff`: a composite of modifications of integral,
  locally Noetherian schemes is small exactly when both factors are.
* `TauCeti.AlgebraicGeometry.isSmall_iff_isIso_of_topologicalKrullDim_le_two`: on a normal,
  locally Noetherian, integral scheme of dimension at most two, a modification with reduced source
  is small exactly when it is an isomorphism.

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

/-- **A modification is either small or divisorial.** A modification with locally Noetherian source
is small exactly when its exceptional locus contains no prime divisor. -/
theorem isSmall_iff_not_isDivisorial [IsLocallyNoetherian X] (f : X ⟶ Y) [IsModification f] :
    IsSmall f ↔ ¬ IsDivisorial f := by
  refine ⟨fun _ ↦ IsSmall.not_isDivisorial f, fun h ↦ ⟨fun x hx ↦ ?_⟩⟩
  have h1 := f.one_le_coheight_of_mem_exceptionalLocus hx
  have hne : 1 ≠ coheight x := fun hx1 ↦ h ⟨x, hx, hx1.symm⟩
  simpa [one_add_one_eq_two] using add_one_le_of_lt (lt_of_le_of_ne h1 hne)

/-- If a composite `f ≫ g` is small and `f` is surjective onto a reduced scheme, for instance a
modification, then `f` is small. -/
theorem IsSmall.of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f] [IsReduced Y]
    [IsSmall (f ≫ g)] : IsSmall f where
  two_le_coheight x hx := IsSmall.two_le_coheight (f ≫ g) x <| by
    rw [f.exceptionalLocus_comp g]
    exact Or.inl hx

/-- **Smallness of a composite.** For a modification `f : X ⟶ Y` onto a locally Noetherian integral
scheme and any `g : Y ⟶ Z`, for instance a second modification, the composite
`f ≫ g` is small exactly when `f` and `g` are. -/
theorem isSmall_comp_iff (f : X ⟶ Y) (g : Y ⟶ Z) [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsModification f] :
    IsSmall (f ≫ g) ↔ IsSmall f ∧ IsSmall g := by
  refine ⟨fun _ ↦ ⟨.of_comp f g, ⟨fun y hy ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  refine (IsSmall.two_le_coheight (f ≫ g) x ?_).trans
    (IsModification.coheight_le_coheight_apply f x)
  rw [f.exceptionalLocus_comp g]
  exact Or.inr hy

/-- **Small modifications of normal surfaces are isomorphisms.** A modification with reduced source
of a normal, locally Noetherian, integral scheme of dimension at most two is small exactly when it
is an isomorphism. -/
theorem isSmall_iff_isIso_of_topologicalKrullDim_le_two [IsReduced X] [IsIntegral Y]
    [IsNormalScheme Y] [IsLocallyNoetherian Y] (hY : topologicalKrullDim Y ≤ 2) (f : X ⟶ Y)
    [IsModification f] : IsSmall f ↔ IsIso f := by
  refine ⟨fun _ ↦ f.centre_eq_empty_iff.mp (Set.eq_empty_of_forall_notMem fun y hy ↦ ?_),
    fun _ ↦ inferInstance⟩
  -- The fibre over a point of the centre contains a point which is not closed, and such a point
  -- has codimension at most one.
  obtain ⟨x, rfl, hx⟩ := f.exists_not_isClosed_of_mem_centre hy
  exact hx (isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight
    ((IsModification.topologicalKrullDim_le f).trans hY) (IsSmall.two_le_coheight f x
      (f.mem_exceptionalLocus_iff_mem_centre.mpr hy)))

end TauCeti.AlgebraicGeometry
