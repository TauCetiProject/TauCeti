/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism.RootOfUnity

/-!
# Check: the cat map is ergodic

The toral endomorphism of the cat map `!![2, 1; 1, 1]` is ergodic for Haar measure on
`UnitAddTorus (Fin 2)` (`TauCeti.ergodic_toralEndomorphism_catMap`): its determinant is `1`, and
`det (1 - catMap ^ n) < 0` for every `n ≠ 0` (`TauCeti.det_one_sub_catMap_pow_neg`), so no
eigenvalue is a root of unity (`TauCeti.ergodic_toralEndomorphism_iff_det_one_sub_pow_ne_zero`).
-/

public section

open MeasureTheory

namespace TauCeti

/-- **The cat map is ergodic.** The toral endomorphism of `!![2, 1; 1, 1]` is ergodic for Haar
measure on `UnitAddTorus (Fin 2)`. -/
theorem ergodic_toralEndomorphism_catMap : Ergodic (toralEndomorphism catMap) volume :=
  ergodic_toralEndomorphism_iff_det_one_sub_pow_ne_zero.2
    ⟨by simp [det_catMap], fun _ hp ↦ (det_one_sub_catMap_pow_neg hp.ne').ne⟩

end TauCeti
