/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria

/-!
# Isogenies onto images

A homomorphism `f : A ⟶ B` of abelian varieties factors as the faithfully flat map
`toImage f : A ⟶ image f` followed by the closed immersion `imageι f`. The first factor is an
isogeny exactly when `f` does not lower the dimension. This holds in particular when `f` has a
left inverse up to an isogeny: if `f ≫ g` is an isogeny, then so are `toImage f` and
`imageι f ≫ g`. In particular, if `g : B ⟶ A` satisfies `f ≫ g = [n]` with `[n]` an isogeny of
`A`, then `A` is isogenous to the abelian subvariety `image f` of `B`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_toImage_iff`: `toImage f` is an isogeny
  exactly when `image f` has the dimension of the source.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_toImage_of_isIsogeny_comp` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_imageι_comp_of_isIsogeny_comp`: if `f ≫ g`
  is an isogeny, then `toImage f` and `imageι f ≫ g` are isogenies.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-- The map from the source of a homomorphism onto its image is an isogeny exactly when the image
has the dimension of the source. -/
theorem isIsogeny_toImage_iff (f : A ⟶ B) : IsIsogeny (toImage f) ↔ A.dim = (image f).dim :=
  ⟨IsIsogeny.dim_eq, isIsogeny_of_surjective_of_dim_eq _⟩

/-- If a composite `f ≫ g` is an isogeny, then `f` is an isogeny onto its image. -/
theorem isIsogeny_toImage_of_isIsogeny_comp (f : A ⟶ B) (g : B ⟶ C) (h : IsIsogeny (f ≫ g)) :
    IsIsogeny (toImage f) := by
  rw [← toImage_imageι_assoc] at h
  exact ((isIsogeny_comp_iff _ _ (dim_le_of_surjective (toImage f))).mp h).1

/-- If a composite `f ≫ g` is an isogeny, then `g` restricted to the image of `f` is an
isogeny. -/
theorem isIsogeny_imageι_comp_of_isIsogeny_comp (f : A ⟶ B) (g : B ⟶ C)
    (h : IsIsogeny (f ≫ g)) : IsIsogeny (imageι f ≫ g) := by
  rw [← toImage_imageι_assoc] at h
  exact ((isIsogeny_comp_iff _ _ (dim_le_of_surjective (toImage f))).mp h).2

end TauCeti.AlgebraicGeometry.AbelianVariety
