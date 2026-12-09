/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Presentation.Basic
public import TauCeti.Algebra.Module.MinimalProjectivePresentation.Basic
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite

/-!
# Projective dimension and finite projective presentations

A minimal presentation of a module of projective dimension at most one is a resolution of
length one. Over a semiperfect ring, where minimal presentations exist, every finitely presented
module of projective dimension at most one therefore has a resolution
`0 → P₁ → P₀ → M → 0` by finitely generated projective modules.
-/

public section

namespace TauCeti.FiniteProjectivePresentation

open CategoryTheory

universe u v

variable {A : Type u} [Ring A] {M : ModuleCat.{v} A} (P : FiniteProjectivePresentation M)

/-- If the presented module has projective dimension at most one, the relation map of a
minimal projective presentation is injective. -/
theorem p_injective_of_hasProjectiveDimensionLE_one [Small.{v} A]
    (hP : IsMinimalProjectivePresentation P.p P.π) (hM : HasProjectiveDimensionLE M 1) :
    Function.Injective P.p := by
  have hker := (LinearMap.hasProjectiveDimensionLE_succ_iff_ker P.surjective 0).mp hM
  have : Projective (ModuleCat.of A (LinearMap.ker P.π)) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr hker
  exact hP.p₁_injective_iff_projective_ker.mpr
    (ModuleCat.of A (LinearMap.ker P.π)).projective_of_module_projective

/-- **Finite projective resolutions of length one.** Over a semiperfect ring, a finitely
presented module of projective dimension at most one has a finite projective presentation whose
relation map is injective: a resolution `0 → P₁ → P₀ → M → 0` by finitely generated projectives. -/
theorem exists_injective_p_of_hasProjectiveDimensionLE_one [IsSemiperfectRing A] [Small.{v} A]
    [Module.FinitePresentation A M] (hM : HasProjectiveDimensionLE M 1) :
    ∃ P : FiniteProjectivePresentation M, Function.Injective P.p := by
  obtain ⟨P, hP⟩ := exists_isMinimal (M := M)
  exact ⟨P, P.p_injective_of_hasProjectiveDimensionLE_one hP hM⟩

end TauCeti.FiniteProjectivePresentation
