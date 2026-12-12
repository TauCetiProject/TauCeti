/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Circle
public import TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Obstruction

/-!
# Obstruction to point-retract smooth-chain transfer on the circle

Combining `TauCeti.homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero` (from
`TauCeti.Geometry.Manifold.SmoothSingular.Circle`) with the general obstruction in
`TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Obstruction` shows that for integral singular
chains (`ModuleCat.of ℤ ℤ`), the point-retract candidate `r_* ≫ s ≫ j_*` factoring through `PUnit`
cannot serve as either a left or right homotopy inverse of the smooth-chain inclusion on `Circle`
without the homotopy `j ∘ r ~ id`
(`TauCeti.isEmpty_homotopy_pointTransferCandidate_hom_inv_circle`,
`TauCeti.isEmpty_homotopy_pointTransferCandidate_inv_hom_circle`).

## Main results

* `TauCeti.isEmpty_homotopy_pointTransferCandidate_hom_inv_circle`,
  `TauCeti.isEmpty_homotopy_pointTransferCandidate_inv_hom_circle`: for integral singular chains
  (`ModuleCat.of ℤ ℤ`), no chain map on `PUnit` makes `pointTransferCandidate` a left or right
  homotopy inverse of the smooth-chain inclusion on `Circle`.
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold

namespace TauCeti

/-- **Failure of `r_* ≫ s ≫ j_*` without `j ∘ r ~ id_M` on `Circle` with `ℤ` coefficients (left
inverse).** For integral singular chains (`ModuleCat.of ℤ ℤ`), on `Circle`, for any point `c` and
any chain map `s` on `PUnit`, the point-retract candidate `r_* ≫ s ≫ j_*` is not a left chain
homotopy inverse of the smooth-chain inclusion. -/
theorem isEmpty_homotopy_pointTransferCandidate_hom_inv_circle (c : Circle)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).chainComplex (ModuleCat.of ℤ ℤ)) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{1}) PUnit.{1} : SSet).chainComplex
        (ModuleCat.of ℤ ℤ))) :
    IsEmpty (Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ) ≫
        pointTransferCandidate (I := 𝓡 1) c (ModuleCat.of ℤ ℤ) s) (𝟙 _)) :=
  isEmpty_homotopy_pointTransferCandidate_hom_inv c (ModuleCat.of ℤ ℤ) s one_ne_zero fun hZ ↦
    homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero (hZ.eq_of_src _ _)

/-- **Failure of `r_* ≫ s ≫ j_*` without `j ∘ r ~ id_M` on `Circle` with `ℤ` coefficients (right
inverse).** For integral singular chains (`ModuleCat.of ℤ ℤ`), on `Circle`, for any point `c` and
any chain map `s` on `PUnit`, the point-retract candidate `r_* ≫ s ≫ j_*` is not a right chain
homotopy inverse of the smooth-chain inclusion. -/
theorem isEmpty_homotopy_pointTransferCandidate_inv_hom_circle (c : Circle)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).chainComplex (ModuleCat.of ℤ ℤ)) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{1}) PUnit.{1} : SSet).chainComplex
        (ModuleCat.of ℤ ℤ))) :
    IsEmpty (Homotopy
      (pointTransferCandidate (I := 𝓡 1) c (ModuleCat.of ℤ ℤ) s ≫
        SSet.chainComplexMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ))
      (𝟙 _)) :=
  isEmpty_homotopy_pointTransferCandidate_inv_hom c (ModuleCat.of ℤ ℤ) s one_ne_zero fun hZ ↦
    homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero (hZ.eq_of_tgt _ _)

end TauCeti
