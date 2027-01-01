/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
import Mathlib.Algebra.Category.ModuleCat.Images
import Mathlib.Order.Preorder.Finite

/-!
# Detecting orthogonality to a support condition on the socle

If every nonzero submodule of the target contains a simple submodule, maps from
modules supported on a set of labels vanish precisely when the socle of the target
contains none of those labels. The source modules can have infinite length. For a preorder
on the labels, a minimal socle label gives orthogonality to all strictly lower labels.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.LabelledCovers

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

/-- Test right orthogonality to a support condition on its simple objects when
every nonzero submodule of the target contains a simple submodule. -/
theorem rightOrthogonal_supportedOn_iff (s : Set I) (M : ModuleCat.{v} R)
    [IsAtomic (Submodule R M)] :
    (D.supportedOn s).rightOrthogonal M ↔ ∀ i ∈ s, ∀ f : D.L i ⟶ M, f = 0 := by
  refine ⟨fun h i hi f ↦ h f ((D.supportedOn_simple_iff s i).mpr hi), ?_⟩
  intro h X f hX
  rcases eq_bot_or_exists_atom_le (LinearMap.range f.hom) with hf | ⟨N, hN, hle⟩
  · exact ModuleCat.hom_ext (LinearMap.range_eq_bot.mp hf)
  have := isSimpleModule_iff_isAtom.mpr hN
  obtain ⟨i, ⟨e⟩⟩ := D.complete (ModuleCat.of R N)
  have hs := (D.supportedOn s).prop_of_iso (ModuleCat.imageIsoRange f)
    ((D.supportedOn s).prop_of_epi (factorThruImage f) hX)
  have : Mono (ModuleCat.ofHom (Submodule.inclusion hle)) :=
    (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective hle)
  have hsub := (D.supportedOn s).prop_of_mono (ModuleCat.ofHom (Submodule.inclusion hle)) hs
  have hi := (D.supportedOn_simple_iff s i).mp ((D.supportedOn s).prop_of_iso e hsub)
  exact (Simple.not_isZero (D.L i) (IsZero.of_mono_eq_zero
    (e.inv ≫ ModuleCat.ofHom N.subtype) (h i hi _))).elim

/-- A nonzero module with essential socle contains a simple submodule such that
every map to the module from a source supported strictly below its label vanishes. -/
theorem exists_hom_ne_zero_and_rightOrthogonal_Iio [Preorder I] {M : ModuleCat.{v} R}
    [IsAtomic (Submodule R M)] (hne : ¬ IsZero M) :
    ∃ j, ∃ f : D.L j ⟶ M, f ≠ 0 ∧ (D.supportedOn (Set.Iio j)).rightOrthogonal M := by
  have : Finite I := D.finite
  let s := {i | ∃ f : D.L i ⟶ M, f ≠ 0}
  have hs : s.Nonempty := by
    by_contra hs
    apply hne
    rw [← ObjectProperty.rightOrthogonal_top, ← D.supportedOn_univ]
    exact (D.rightOrthogonal_supportedOn_iff Set.univ M).mpr fun i _ f ↦ by
      by_contra hf
      exact hs ⟨i, f, hf⟩
  obtain ⟨j, hj⟩ := s.toFinite.exists_minimal hs
  obtain ⟨f, hf⟩ := hj.prop
  refine ⟨j, f, hf, (D.rightOrthogonal_supportedOn_iff (Set.Iio j) M).mpr ?_⟩
  intro i hi g
  by_contra hg
  exact hj.not_lt ⟨g, hg⟩ hi

end TauCeti.LabelledCovers
