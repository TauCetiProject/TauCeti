/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.GenericRank
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GenericFrame
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Alteration.GenericFiniteness
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Local

/-!
# The generic rank of higher direct images

Let `f : X ⟶ Y` be a dominant morphism of integral schemes. If `f` is quasi-compact and
quasi-separated and the inverse image of some affine open containing the generic point of `Y` is
affine, then `f_* 𝒪_X` has generic rank `[K(X) : K(Y)]`
(`AlgebraicGeometry.Scheme.Hom.genericRank_pushforward_unit_of_isAffineOpen`).

This applies when `f` is proper and `K(X)` is a finite extension of `K(Y)`, since then `f` is finite
over a neighbourhood of the generic point of `Y`
(`AlgebraicGeometry.Scheme.Hom.genericRank_pushforward_unit`). In this case `R^q f_* M` has generic
rank zero for quasi-coherent `M` and `q > 0`
(`AlgebraicGeometry.Scheme.Hom.genericRank_higherDirectImage_succ`).

## References

* [Stacks Project, Lemma 33.45.7 (Tag 0BET)](https://stacks.math.columbia.edu/tag/0BET), whose
  proof uses these facts.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

variable [IsIntegral X] [IsIntegral Y] [IsDominant f]

/-- **The generic rank of the direct image of the structure sheaf is the degree.** Let `f : X ⟶ Y`
be a quasi-compact and quasi-separated dominant morphism of integral schemes, and `U` an affine open
containing the generic point of `Y` whose inverse image is affine. Then `f_* 𝒪_X` has generic rank
`[K(X) : f^* K(Y)]`. Both sides are zero if the extension is infinite. -/
theorem genericRank_pushforward_unit_of_isAffineOpen [QuasiCompact f] [QuasiSeparated f]
    {U : Y.Opens} (hU : IsAffineOpen U) (hηU : genericPoint Y ∈ U) (hfU : IsAffineOpen (f ⁻¹ᵁ U)) :
    ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).genericRank =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have := Scheme.Modules.isQuasicoherent_pushforward (𝟙_ X.Modules) f
  have h : letI := (f.app U).hom.toAlgebra
      Module.finrank Γ(Y, U) Γ(X, f ⁻¹ᵁ U) =
        ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).genericRank := by
    let := (f.app U).hom.toAlgebra
    rw [Scheme.Modules.genericRank_eq_finrank_sections _ hU hηU,
      (Scheme.Modules.pushforwardUnitSectionsLinearEquiv f U).finrank_eq]
  rw [f.app_eq_appLE] at h
  rw [← h, f.finrank_appLE_eq_finrank_fieldRange_functionFieldMap_of_isAffineOpen hU hfU]

variable [IsProper f] (hf : f.functionFieldMap.hom.Finite)

include hf

/-- **Positive higher direct images along a generically finite morphism have generic rank zero.**
Let `f : X ⟶ Y` be a proper dominant morphism of integral schemes such that `K(X)` is a finite
extension of `K(Y)`. Then `R^{q+1} f_* M` has generic rank zero for every quasi-coherent `M`. -/
theorem genericRank_higherDirectImage_succ (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    ((f.higherDirectImage (q + 1)).obj M).genericRank = 0 := by
  obtain ⟨V, hV, _⟩ :=
    f.exists_isFinite_morphismRestrict_of_isIntegral_functionFieldMap hf.to_isIntegral
  have := f.subsingleton_stalk_higherDirectImage_succ M q hV
  exact Scheme.Modules.genericRank_eq_zero_of_subsingleton _

/-- **The generic rank of the direct image of the structure sheaf is the degree.** Let `f : X ⟶ Y`
be a proper dominant morphism of integral schemes such that `K(X)` is a finite extension of `K(Y)`.
Then `f_* 𝒪_X` has generic rank `[K(X) : f^* K(Y)]`. -/
theorem genericRank_pushforward_unit :
    ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).genericRank =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by
  obtain ⟨V, hV, _⟩ :=
    f.exists_isFinite_morphismRestrict_of_isIntegral_functionFieldMap hf.to_isIntegral
  obtain ⟨U, hU, hηU, hUV⟩ := exists_isAffineOpen_mem_and_subset hV
  -- `f` is finite over `U`, so `f⁻¹ U` is affine.
  have : IsFinite (f ∣_ U) := f.isFinite_morphismRestrict_of_le hUV
  have : IsAffine U := hU
  have hfU : IsAffineOpen (f ⁻¹ᵁ U) := isAffine_of_isAffineHom (f ∣_ U)
  exact f.genericRank_pushforward_unit_of_isAffineOpen hU hηU hfU

end AlgebraicGeometry.Scheme.Hom
