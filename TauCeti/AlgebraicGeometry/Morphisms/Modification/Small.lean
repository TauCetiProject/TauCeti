/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Small
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Dimension
import TauCeti.Topology.KrullDimension.Basic

/-!
# Small modifications

A modification with locally Noetherian source is either small or divisorial, and not both: its
exceptional locus contains no generic point of a component, so it either contains a point of
codimension one or has codimension at least two (see `TauCeti.AlgebraicGeometry.IsSmall` and
`TauCeti.AlgebraicGeometry.IsDivisorial`).

The codimension is measured on the source. On the target the condition would be empty: every point
of the centre of a modification with reduced source of a normal, locally Noetherian, integral scheme
has codimension at least two (`AlgebraicGeometry.Scheme.Hom.two_le_coheight_of_mem_centre`).

A composite of modifications of integral, locally Noetherian schemes is small exactly when both
factors are. A small modification of a normal surface with reduced source is an isomorphism.

## Main results

All in the namespace `AlgebraicGeometry.Scheme.Hom`.

* `isSmall_iff_not_isDivisorial`: a modification with locally Noetherian source is small exactly
  when it is not divisorial.
* `isSmall_comp_iff`: a composite of modifications of integral, locally Noetherian schemes is small
  exactly when both factors are.
* `isSmall_iff_isIso_of_topologicalKrullDim_le_two`: a modification of a normal integral scheme with
  reduced source of dimension at most two is small exactly when it is an isomorphism. When the
  target is locally Noetherian it is enough to bound its dimension
  (`isSmall_iff_isIso_of_topologicalKrullDim_target_le_two`).
-/

public section

open CategoryTheory Order TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

/-- **A modification is either small or divisorial.** A modification with locally Noetherian source
is small exactly when its exceptional locus contains no prime divisor. -/
theorem isSmall_iff_not_isDivisorial [IsLocallyNoetherian X] (f : X ⟶ Y) [IsModification f] :
    IsSmall f ↔ ¬ IsDivisorial f := by
  refine ⟨fun _ ↦ IsSmall.not_isDivisorial f, fun h ↦ ⟨fun x hx ↦ ?_⟩⟩
  have h1 := f.one_le_coheight_of_mem_exceptionalLocus hx
  have hne : 1 ≠ coheight x := fun hx1 ↦ h ⟨x, hx, hx1.symm⟩
  simpa [one_add_one_eq_two] using add_one_le_of_lt (lt_of_le_of_ne h1 hne)

/-- **Smallness of a composite.** For a modification `f : X ⟶ Y` onto a locally Noetherian integral
scheme and any `g : Y ⟶ Z`, for instance a second modification, the composite
`f ≫ g` is small exactly when `f` and `g` are. -/
theorem isSmall_comp_iff (f : X ⟶ Y) (g : Y ⟶ Z) [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsModification f] :
    IsSmall (f ≫ g) ↔ IsSmall f ∧ IsSmall g := by
  refine ⟨fun _ ↦ ⟨.of_comp f g, ⟨fun y hy ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  refine (IsSmall.two_le_coheight (f ≫ g) x ?_).trans
    (f.coheight_le_coheight_apply_of_isModification x)
  rw [f.exceptionalLocus_comp g]
  exact Or.inr hy

/-- **Small modifications with source of dimension at most two are isomorphisms.** A modification of
a normal integral scheme whose source is reduced of dimension at most two is small exactly when it
is an isomorphism. -/
theorem isSmall_iff_isIso_of_topologicalKrullDim_le_two [IsReduced X] [IsIntegral Y]
    [IsNormalScheme Y] (f : X ⟶ Y) [IsModification f] (hX : topologicalKrullDim X ≤ 2) :
    IsSmall f ↔ IsIso f := by
  refine ⟨fun _ ↦ f.centre_eq_empty_iff.mp (Set.eq_empty_of_forall_notMem fun y hy ↦ ?_),
    fun _ ↦ inferInstance⟩
  -- The fibre over a point of the centre contains a point which is not closed, and such a point
  -- has codimension at most one.
  obtain ⟨x, rfl, hx⟩ := f.exists_not_isClosed_of_mem_centre hy
  exact hx (isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight hX
    (IsSmall.two_le_coheight f x (f.mem_exceptionalLocus_iff_mem_centre.mpr hy)))

/-- **Small modifications of normal surfaces are isomorphisms.** A modification with reduced source
of a normal, locally Noetherian, integral scheme of dimension at most two is small exactly when it
is an isomorphism. -/
theorem isSmall_iff_isIso_of_topologicalKrullDim_target_le_two [IsReduced X] [IsIntegral Y]
    [IsNormalScheme Y] [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsModification f]
    (hY : topologicalKrullDim Y ≤ 2) : IsSmall f ↔ IsIso f :=
  f.isSmall_iff_isIso_of_topologicalKrullDim_le_two
    ((IsModification.topologicalKrullDim_le f).trans hY)

end AlgebraicGeometry.Scheme.Hom
