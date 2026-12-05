/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.SelfDual.Basic

/-!
# Self-duality of level-one Eisenstein series

Their rational Fourier expansions descend to real power series.

## Provenance

Ramin Takloo-Bighash and Xiangmiao Yin applied their real Fourier expansion criterion
to the normalized level-one Eisenstein series in [Tau Ceti #53242](https://github.com/TauCetiProject/TauCeti/pull/53242).
-/

public section

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups

namespace TauCeti.ModularForm

/-- The normalized level-one Eisenstein series, in particular E₄ and E₆, is self-dual. -/
theorem isSelfDual_E {k : ℕ} (hk : 3 ≤ k) : ModularFormClass.IsSelfDual (E hk) :=
  (ModularFormClass.isSelfDual_iff_qExpansion_mem_range _ one_pos one_mem_strictPeriods_SL).2
    (qExpansion_E_mem_range_map Complex.ofRealHom hk)

end TauCeti.ModularForm
