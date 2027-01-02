/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Inverse images of ideal sheaves along a closed immersion

Let `j : X ⟶ Y` be a closed immersion. Pushing the inverse image of an ideal sheaf `J` of `Y`
forward along `j` recovers `J ⊔ j.ker`
(`AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isClosedImmersion`). Consequently, a closed
subscheme of `Y` contained in the image `V(j.ker)` of `j` is determined by its inverse image in `X`
(`AlgebraicGeometry.Scheme.IdealSheafData.comap_inj_of_isClosedImmersion`).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- **A closed subscheme inside the image of a closed immersion is determined by its inverse
image.** For a closed immersion `j : X ⟶ Y` and ideal sheaves `I` and `J` of `Y` containing
`j.ker`, the inverse images of `I` and `J` along `j` are equal exactly when `I = J`. -/
theorem comap_inj_of_isClosedImmersion {I J : Y.IdealSheafData} (j : X ⟶ Y)
    [IsClosedImmersion j] (hI : j.ker ≤ I) (hJ : j.ker ≤ J) :
    I.comap j = J.comap j ↔ I = J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← sup_eq_left.mpr hI, ← sup_eq_left.mpr hJ, ← map_comap_of_isClosedImmersion,
    ← map_comap_of_isClosedImmersion, h]

end AlgebraicGeometry.Scheme.IdealSheafData
